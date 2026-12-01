import SparseOverlap87

open Finset SimpleGraph Erdos23AdjacentNine Erdos23SparseOverlap
open scoped Classical
namespace Erdos23PairedRows

private def everySuffix {α : Type*} (f : α → List α → Bool) : List α → Bool
  | [] => true
  | h::t => f h (h::t) && everySuffix f t

/-- Check a predicate on every bag of n elements drawn with repetition
from a finite list. Restricting subsequent draws to the unused suffix
removes permutations of the same bag. -/
private def everyBag {α : Type*} : ℕ → List α → (Multiset α → Bool) → Bool
  | 0, _, test => test 0
  | n+1, pool, test =>
    everySuffix (fun h suffix => everyBag n suffix (fun s => test (h ::ₘ s))) pool

private theorem everyBag_sound {α : Type*} [DecidableEq α] (n : ℕ)
    (pool : List α) (test : Multiset α → Bool) (verified : everyBag n pool test=true)
    (s : Multiset α) (size : s.card=n) (inPool : ∀ x∈s, x∈pool) : test s=true := by
  induction n generalizing pool test s with
  | zero =>
    have empty : s=0 := Multiset.card_eq_zero.mp size
    subst s; exact verified
  | succ n ih =>
    induction pool generalizing s with
    | nil =>
      obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0<s.card by omega)
      exact False.elim (List.not_mem_nil (inPool x hx))
    | cons h t tail =>
      change (everyBag n (h::t) (fun s => test (h ::ₘ s)) && everyBag (n+1) t test)=true at verified
      obtain ⟨take,skip⟩ := Bool.and_eq_true_iff.mp verified
      by_cases mem : h∈s
      · have r := ih (h::t) (fun s => test (h ::ₘ s)) take (s.erase h)
          (by simp [Multiset.card_erase_of_mem mem,size])
          (fun x hx => inPool x (Multiset.mem_of_mem_erase hx))
        simpa only [Multiset.cons_erase mem] using r
      · apply tail skip s size
        intro x hx
        exact (List.mem_cons.mp (inPool x hx)).resolve_left (fun eq => mem (eq ▸ hx))

private def weight : Nat → Nat
  | 1 | 2 | 4 | 8 => 1
  | 3 | 5 | 6 | 9 | 10 | 12 => 2
  | 7 | 11 | 13 | 14 => 3
  | _ => 0

private def crossDegree (r : Nat) := 7-2*weight r

/-- Rows are bit masks on the four outside pairs. An admissible row
cannot contain both endpoints of a quotient edge. -/
private def poolFor (edges : List Nat) : List Nat :=
  (List.range 16).filter fun r => decide (0<weight r) && edges.all (fun e => decide (r &&& e ≠ e))

private def possibleOpposite (pool : List Nat) (p : Multiset Nat) : List Nat :=
  pool.filter (fun r => decide (p.countP (fun k => k &&& r=0)=crossDegree r))

private def oneSideCheck (pool : List Nat) (total : Nat) (p : Multiset Nat) : Bool :=
  if (p.map crossDegree).sum=total then
    decide (p.toFinset.card + min 6 (possibleOpposite pool p).length < 8)
  else true

private def ends : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

private def encode (s : Finset (Fin 4)) : Nat := ∑ i∈s, 2^i.val

private def edgeMasks (g : Finset (Fin 6)) : List Nat :=
  ((List.finRange 6).filter (fun k => decide (k∈g))).map
    (fun k => encode {(ends k).1,(ends k).2})

private def isStar (g : Finset (Fin 6)) : Prop :=
  ∃ i : Fin 4, ∀ k : Fin 6, k∈g ↔ (ends k).1=i ∨ (ends k).2=i

private instance (g : Finset (Fin 6)) : Decidable (isStar g) :=
  inferInstanceAs (Decidable (∃ i : Fin 4, ∀ k : Fin 6, k∈g ↔ (ends k).1=i ∨ (ends k).2=i))

private def shapesPass (g : Finset (Fin 6)) : Bool :=
  if 1≤g.card ∧ g.card≤3 ∧ ¬ isStar g then
    let pool := poolFor (edgeMasks g)
    everyBag 6 pool (oneSideCheck pool (10+4*g.card))
  else true

private def edgeFlags (a b c d e f : Bool) : Finset (Fin 6) :=
  univ.filter fun k => (![a,b,c,d,e,f] : Fin 6 → Bool) k

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem flag_checks (a b c d e f : Bool) : shapesPass (edgeFlags a b c d e f)=true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

private theorem excluded_shapes (g : Finset (Fin 6)) : shapesPass g=true := by
  let v (k : Fin 6) := decide (k∈g)
  have eq : edgeFlags (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)=g := by
    ext i; fin_cases i <;> simp [edgeFlags,v]
  rw [← eq]; apply flag_checks

private def quotientEdges (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj] :=
  univ.filter fun k : Fin 6 => H.Adj (ends k).1 (ends k).2

private theorem quotient_size (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj] :
    (quotientEdges H).card=H.edgeFinset.card := by
  let e (k : Fin 6) : Sym2 (Fin 4) := s((ends k).1,(ends k).2)
  have inj : ∀ i j, e i=e j → i=j := by decide
  have all : ∀ i j : Fin 4, i≠j → ∃ k, e k=s(i,j) := by decide
  have eq : (quotientEdges H).image e=H.edgeFinset := by
    ext s
    refine Sym2.inductionOn s (fun i j => ?_)
    constructor
    · intro h
      obtain ⟨k,hk,eq⟩ := mem_image.mp h
      rw [← eq]; exact H.mem_edgeFinset.mpr (mem_filter.mp hk).2
    · intro h
      have adj : H.Adj i j := H.mem_edgeFinset.mp h
      obtain ⟨k,eq⟩ := all i j adj.ne
      refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
      exact H.mem_edgeFinset.mp (eq ▸ h)
  rw [← eq,card_image_of_injOn (fun i _ j _ => inj i j)]

private theorem encode_injective : ∀ s t : Finset (Fin 4), encode s=encode t → s=t := by decide
private theorem encode_degree : ∀ s : Finset (Fin 4), 1≤s.card → s.card≤3 →
    2*s.card + crossDegree (encode s)=7 := by decide
private theorem encode_apart : ∀ s t : Finset (Fin 4),
    Disjoint s t ↔ encode s &&& encode t=0 := by decide
set_option maxHeartbeats 1000000 in
private theorem encode_in_pool : ∀ g : Finset (Fin 6), ∀ s : Finset (Fin 4),
    1≤s.card → s.card≤3 → (∀ k∈g, ¬((ends k).1∈s ∧ (ends k).2∈s)) →
    encode s∈poolFor (edgeMasks g) := by decide

/-- Necessary conditions on the two bags of six rows. Their entries are
the four-bit encodings of the outside neighborhoods. -/
private structure RowData (g : Finset (Fin 6)) (p q : Multiset Nat) : Prop where
  leftSize : p.card=6
  rightSize : q.card=6
  leftValid : ∀ r∈p, r∈poolFor (edgeMasks g)
  rightValid : ∀ r∈q, r∈poolFor (edgeMasks g)
  total : (p.map crossDegree).sum=10+4*g.card
  leftDegrees : ∀ r∈p, q.countP (fun t => r &&& t=0)=crossDegree r
  rightDegrees : ∀ t∈q, p.countP (fun r => r &&& t=0)=crossDegree t
  types : 8≤p.toFinset.card+q.toFinset.card

private theorem opposite_mem {g : Finset (Fin 6)} {p q : Multiset Nat} (data : RowData g p q)
    (r : Nat) (hr : r∈q) : r∈possibleOpposite (poolFor (edgeMasks g)) p := by
  simp only [possibleOpposite,List.mem_filter,decide_eq_true_eq]
  exact ⟨data.rightValid r hr,data.rightDegrees r hr⟩

private theorem enough_opposite {g : Finset (Fin 6)} {p q : Multiset Nat} (data : RowData g p q) :
    8≤p.toFinset.card+min 6 (possibleOpposite (poolFor (edgeMasks g)) p).length := by
  let rows := possibleOpposite (poolFor (edgeMasks g)) p
  have sub : q.toFinset ⊆ rows.toFinset := fun r hr =>
    List.mem_toFinset.mpr (opposite_mem data r (Multiset.mem_toFinset.mp hr))
  have upper := (card_le_card sub).trans (List.toFinset_card_le rows)
  have six := Multiset.toFinset_card_le q
  have h := data.types
  rw [data.rightSize] at six
  change 8≤p.toFinset.card+min 6 rows.length
  omega

private theorem forced_star {g : Finset (Fin 6)} {p q : Multiset Nat} (h : RowData g p q)
    (low : 1≤g.card) (high : g.card≤3) : isStar g := by
  by_contra no
  have yes := excluded_shapes g
  simp only [shapesPass,if_pos (show 1≤g.card ∧ g.card≤3 ∧ ¬isStar g from ⟨low,high,no⟩)] at yes
  have pass := everyBag_sound 6 _ _ yes p h.leftSize h.leftValid
  simp only [oneSideCheck,if_pos h.total,decide_eq_true_eq] at pass
  have le := enough_opposite h
  omega

private theorem graph_row_data {V : Type*} [Fintype V] (G : SimpleGraph V)
    (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj] (P Q : Finset V) (R : V → Finset (Fin 4))
    (ps : P.card=6) (qs : Q.card=6)
    (ind : ∀ x, ∀ i∈R x, ∀ j∈R x, ¬H.Adj i j)
    (cross : ∀ x∈P, ∀ y∈Q, G.Adj x y ↔ Disjoint (R x) (R y))
    (left : ∀ x∈P, 1≤(R x).card ∧ (R x).card≤3 ∧ 2*(R x).card+
      (Q.filter (fun y => Disjoint (R x) (R y))).card=7)
    (right : ∀ y∈Q, 1≤(R y).card ∧ (R y).card≤3 ∧ 2*(R y).card+
      (P.filter (fun x => Disjoint (R x) (R y))).card=7)
    (types : 8≤(P.image R).card+(Q.image R).card)
    (sum : (∑ x∈P, (G.neighborFinset x ∩ Q).card)=10+4*H.edgeFinset.card) :
    let code (x : V) := encode (R x)
    RowData (quotientEdges H) (P.val.map code) (Q.val.map code) := by
  classical
  let code (x : V) := encode (R x)
  let g := quotientEdges H
  have valid (x) (lo : 1≤(R x).card) (hi : (R x).card≤3) :
      code x∈poolFor (edgeMasks g) := by
    apply encode_in_pool g (R x) lo hi
    intro k hk both
    exact ind x _ both.1 _ both.2 (mem_filter.mp hk).2
  have size (T : Finset V) : (T.val.map code).toFinset.card=(T.image R).card := by
    have eq : (T.val.map code).toFinset=(T.image R).image encode := by
      ext r; simp [code,Finset.mem_image,Multiset.mem_map]
    rw [eq,card_image_of_injOn (fun i _ j _ => encode_injective i j)]
  have count (T : Finset V) (r : Finset (Fin 4)) :
      (T.val.map code).countP (fun t => t &&& encode r=0)=
      (T.filter (fun y => Disjoint (R y) r)).card := by
    rw [Multiset.countP_map]
    change (T.filter (fun x => code x &&& encode r=0)).card=_
    congr 1; ext x
    simp only [mem_filter,code,encode_apart]
  have l (x) (hx : x∈P) : (Q.filter (fun y => Disjoint (R x) (R y))).card=crossDegree (code x) := by
    obtain ⟨lo,hi,eq⟩ := left x hx
    have e := encode_degree (R x) lo hi
    change _=crossDegree (encode (R x))
    omega
  have r (y) (hy : y∈Q) : (P.filter (fun x => Disjoint (R x) (R y))).card=crossDegree (code y) := by
    obtain ⟨lo,hi,eq⟩ := right y hy
    have e := encode_degree (R y) lo hi
    change _=crossDegree (encode (R y))
    omega
  refine ⟨by simpa using ps,by simpa using qs,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact valid x (left x hx).1 (left x hx).2.1
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact valid x (right x hx).1 (right x hx).2.1
  · change ((P.val.map code).map crossDegree).sum=_
    rw [Multiset.map_map,quotient_size H,← sum]
    change ∑ x∈P, crossDegree (code x)=_
    apply sum_congr rfl
    intro x hx
    rw [← l x hx]
    congr 1
    ext y
    simp only [mem_filter,mem_inter,G.mem_neighborFinset]
    exact ⟨fun ⟨hy,h⟩ => ⟨(cross x hx y hy).mpr h,hy⟩,fun ⟨h,hy⟩ => ⟨hy,(cross x hx y hy).mp h⟩⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    have eq := count Q (R x)
    change (Q.val.map code).countP (fun t => encode (R x) &&& t=0)=crossDegree (code x)
    simpa only [Nat.and_comm,disjoint_comm] using eq.trans (by simpa only [disjoint_comm] using l x hx)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    exact (count P (R y)).trans (r y hy)
  · change 8≤(P.val.map code).toFinset.card+(Q.val.map code).toFinset.card
    rw [size,size]; exact types

private theorem star_card : ∀ g : Finset (Fin 6), isStar g → g.card=3 := by decide

private theorem quotient_bounds (m h g : ℕ) (edges : m=4*h) (cases : m=4 ∨ m=6 ∨ m=8 ∨ m=9 ∨ m=12)
    (size : g=h) : 1≤g ∧ g≤3 := by omega


/-- The four labels in their roles as center, left singleton leaf, shared leaf,
and right singleton leaf. -/
structure StarOrder where
  c : Fin 4
  i : Fin 4
  j : Fin 4
  k : Fin 4
  deriving DecidableEq

def StarOrder.label (o : StarOrder) : Fin 4 → Fin 4 := ![o.c,o.i,o.j,o.k]

/-- The six outside-neighborhood rows on the first side, counted with multiplicity. -/
def StarOrder.leftRows (o : StarOrder) : Multiset (Finset (Fin 4)) :=
  (↑([ {o.c}, {o.i}, {o.i}, {o.i,o.j}, {o.i,o.j}, {o.i,o.j,o.k} ] : List (Finset (Fin 4))))

/-- The six outside-neighborhood rows on the second side, counted with multiplicity. -/
def StarOrder.rightRows (o : StarOrder) : Multiset (Finset (Fin 4)) :=
  (↑([ {o.c}, {o.k}, {o.k}, {o.j,o.k}, {o.j,o.k}, {o.i,o.j,o.k} ] : List (Finset (Fin 4))))

private def spokes (c : Fin 4) := univ.filter (fun k : Fin 6 => (ends k).1=c ∨ (ends k).2=c)

private def matchRows (c : Fin 4) (p q : Multiset ℕ) : Bool :=
  decide (∃ i j k : Fin 4,
    let o := StarOrder.mk c i j k
    Function.Injective o.label ∧ p=o.leftRows.map encode ∧ q=o.rightRows.map encode)

private def checkOther (c : Fin 4) (p q : Multiset ℕ) : Bool :=
  if 8 ≤ p.toFinset.card+q.toFinset.card ∧
      (∀ r∈p, q.countP (fun t => r &&& t=0)=crossDegree r) then matchRows c p q else true

private def checkFirst (c : Fin 4) (pool : List ℕ) (p : Multiset ℕ) : Bool :=
  let opp := possibleOpposite pool p
  if (p.map crossDegree).sum=22 ∧ 8≤p.toFinset.card+min 6 opp.length then
    everyBag 6 opp (checkOther c p)
  else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem spoke_checks (c : Fin 4) :
    let pool := poolFor (edgeMasks (spokes c))
    everyBag 6 pool (checkFirst c pool)=true := by
  fin_cases c <;> decide +kernel

private theorem classify_rows {g : Finset (Fin 6)} {p q : Multiset ℕ}
    (star : isStar g) (d : RowData g p q) :
    ∃ o : StarOrder, Function.Injective o.label ∧ g=spokes o.c ∧
      p=o.leftRows.map encode ∧ q=o.rightRows.map encode := by
  obtain ⟨c,hc⟩ := star
  have eq : g=spokes c := by ext k; simpa [spokes] using hc k
  subst g
  have three : (spokes c).card=3 := star_card _ ⟨c,by simp [spokes]⟩
  have total : (p.map crossDegree).sum=22 := by rw [d.total,three]
  have first := everyBag_sound 6 _ _ (spoke_checks c) p d.leftSize d.leftValid
  have le := enough_opposite d
  simp only [checkFirst,if_pos (And.intro total le)] at first
  have other := everyBag_sound 6 _ _ first q d.rightSize (opposite_mem d)
  simp only [checkOther,if_pos (And.intro d.types d.leftDegrees),matchRows,decide_eq_true_eq] at other
  obtain ⟨i,j,k,inj,left,right⟩ := other
  exact ⟨⟨c,i,j,k⟩,inj,rfl,left,right⟩

set_option maxHeartbeats 400000 in
/-- In a cut obstruction in the 87-edge layer, the outside star and both
six-vertex sides have unique row multisets up to labeling the four pairs. -/
theorem cap_eight_star_rows {V : Type*} [Fintype V] (G : SimpleGraph V)
    (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤8)
    (types : 14≤(univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f≤34) ∨
      ∃ a b : V, G.Adj a b ∧ G.degree a=7 ∧ G.degree b=7 ∧
        (∀ x, x≠a → x≠b → G.degree x=8) ∧
        let N (x : V) := G.neighborFinset x
        let Z := (N a ∪ N b)ᶜ
        let P := (N a).erase b
        let Q := (N b).erase a
        (G.induce (Z:Set V)).edgeFinset.card=12 ∧
        ∃ (rep : Fin 4 → V) (tag : V → Fin 4) (o : StarOrder),
          let R (x : V) := (N x ∩ Z).image tag
          Function.Injective o.label ∧
          (∀ i, rep i∈Z ∧ tag (rep i)=i ∧ (Z.filter (fun z => tag z=i)).card=2) ∧
          (∀ z∈Z, N z=N (rep (tag z))) ∧
          (P.val.map R=o.leftRows) ∧ (Q.val.map R=o.rightRows) ∧
          (∀ p∈P, ∀ q∈Q, G.Adj p q ↔ Disjoint (R p) (R q)) ∧
          (∀ i j, i≠j → (G.Adj (rep i) (rep j) ↔ i=o.c ∨ j=o.c)) := by
  classical
  by_cases ok : ∃ f : V → Bool, lossOn G univ f≤34
  · exact Or.inl ok
  obtain ⟨a,b,edge,da,db,other,counts,e⟩ := (cap_eight_five_edge_counts G sat order mass cap types).resolve_left ok
  obtain ⟨rep,tag,labels,same,mult,ind,cross,left,right,types'⟩ := adjacent_four_row_model G sat order mass a b edge da db other types ok
  obtain ⟨ps,qs,_⟩ := adjacent_exclusive_profile G sat order mass a b edge da db other ok
  let H := G.comap rep
  let N (x : V) := G.neighborFinset x
  let Z := (N a ∪ N b)ᶜ
  let P := (N a).erase b
  let Q := (N b).erase a
  let R (x) := (N x ∩ Z).image tag
  let m := (G.induce (Z:Set V)).edgeFinset.card
  change m=4*H.edgeFinset.card at mult
  change m=4 ∨ m=6 ∨ m=8 ∨ m=9 ∨ m=12 at counts
  change (∑ x∈P, (N x ∩ Q).card)=m+10 at e
  have data := graph_row_data G H P Q R ps qs ind cross left right types' (e.trans (by rw [mult,Nat.add_comm]))
  have sz := quotient_size H
  have bnd := quotient_bounds m H.edgeFinset.card (quotientEdges H).card mult counts sz
  have star := forced_star data bnd.1 bnd.2
  have num := star_card _ star
  obtain ⟨o,inj,gEq,lp,rq⟩ := classify_rows star data
  have unmap {T : Finset V} {rows : Multiset (Finset (Fin 4))}
      (h : T.val.map (fun x => encode (R x))=rows.map encode) : T.val.map R=rows := by
    apply Multiset.map_injective (fun ⦃i⦄ ⦃j⦄ => encode_injective i j)
    rw [Multiset.map_map]; exact h
  have hc (k : Fin 6) : k∈quotientEdges H ↔ (ends k).1=o.c ∨ (ends k).2=o.c := by
    rw [gEq]; simp [spokes]
  refine Or.inr ⟨a,b,edge,da,db,other,show m=12 by rw [mult,← sz,num],rep,tag,o,inj,labels,same,unmap lp,unmap rq,cross,?_⟩
  intro i j ne
  have cover : ∀ i j : Fin 4, i≠j → ∃ k, ((ends k).1=i ∧ (ends k).2=j) ∨ ((ends k).1=j ∧ (ends k).2=i) := by decide
  obtain ⟨k,ij|ji⟩ := cover i j ne
  · have h := hc k
    simp only [quotientEdges,mem_filter,mem_univ,true_and,ij.1,ij.2] at h
    exact h
  · have h := hc k
    simp only [quotientEdges,mem_filter,mem_univ,true_and,ji.1,ji.2] at h
    exact (G.adj_comm _ _).trans (h.trans or_comm)


#print axioms cap_eight_star_rows

/-- With 87 edges and maximum degree eight, any cut obstruction has
twelve outside edges. On contracting the four twin pairs, the three
remaining edges share one center. -/
theorem cap_eight_star {V : Type*} [Fintype V] (G : SimpleGraph V)
    (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤8)
    (types : 14≤(univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f≤34) ∨
      ∃ a b : V, G.Adj a b ∧ G.degree a=7 ∧ G.degree b=7 ∧
        (∀ x, x≠a → x≠b → G.degree x=8) ∧
        let N (x : V) := G.neighborFinset x
        let Z := (N a ∪ N b)ᶜ
        (G.induce (Z:Set V)).edgeFinset.card=12 ∧
        ∃ (rep : Fin 4 → V) (tag : V → Fin 4),
          (∀ i, rep i∈Z ∧ tag (rep i)=i ∧ (Z.filter (fun z => tag z=i)).card=2) ∧
          (∀ z∈Z, N z=N (rep (tag z))) ∧
          ∃ c : Fin 4, ∀ i j, i≠j → (G.Adj (rep i) (rep j) ↔ i=c ∨ j=c) := by
  obtain done|⟨a,b,ab,da,db,degrees,edges,rep,tag,o,_,labels,same,_,_,_,star⟩ :=
    cap_eight_star_rows G sat order mass cap types
  · exact Or.inl done
  · exact Or.inr ⟨a,b,ab,da,db,degrees,edges,rep,tag,labels,same,o.c,star⟩

#print axioms cap_eight_star

private inductive Place where
  | a | b | p (r : Finset (Fin 4)) | q (r : Finset (Fin 4)) | z (i : Fin 4)
  deriving DecidableEq

private def allowed (c : Fin 4) : Place → Place → Bool
  | .a,.b | .b,.a | .a,.p _ | .p _,.a | .b,.q _ | .q _,.b => true
  | .p u,.q v | .q v,.p u => decide (Disjoint u v)
  | .p r,.z i | .z i,.p r | .q r,.z i | .z i,.q r => decide (i∈r)
  | .z i,.z j => decide (i≠j ∧ (i=c ∨ j=c))
  | _,_ => false

private def paint (o : StarOrder) : Place → Bool
  | .a => false
  | .b => true
  | .p r => decide (r≠{o.c})
  | .q r => decide (r={o.j,o.k} ∨ r={o.i,o.j,o.k})
  | .z i => decide (i=o.c)

private def cost (o : StarOrder) (r s : Place) : ℕ :=
  if allowed o.c r s && (paint o r == paint o s) then 1 else 0

private def places (o : StarOrder) : Multiset Place :=
  {Place.a} + {Place.b} + o.leftRows.map Place.p + o.rightRows.map Place.q +
    ((univ : Finset (Fin 4)).val.map Place.z + (univ : Finset (Fin 4)).val.map Place.z)

private def score (o : StarOrder) (bag : Multiset Place) : ℕ :=
  (bag.map fun x => (bag.map (cost o x)).sum).sum

set_option maxHeartbeats 1000000 in
private theorem star_score (o : StarOrder) (h : Function.Injective o.label) :
    score o (places o)=28 := by
  obtain ⟨c,i,j,k⟩ := o
  have compute : ∀ c i j k : Fin 4,
      let s := StarOrder.mk c i j k
      Function.Injective s.label → score s (places s)=28 := by decide +kernel
  exact compute c i j k h

private theorem cut_of_places {V : Type*} [Fintype V] (G : SimpleGraph V) (o : StarOrder)
    (inj : Function.Injective o.label) (place : V → Place)
    (bag : (univ : Finset V).val.map place=places o)
    (ok : ∀ x y, G.Adj x y → allowed o.c (place x) (place y)=true) :
    ∃ f : V → Bool, lossOn G univ f≤28 := by
  classical
  refine ⟨fun x => paint o (place x),?_⟩
  change (∑ x, ∑ y, if G.Adj x y ∧ paint o (place x)=paint o (place y) then 1 else 0)≤28
  calc
    _ ≤ ∑ x, ∑ y, cost o (place x) (place y) := by
      apply sum_le_sum; intro x _
      apply sum_le_sum; intro y _
      by_cases h : G.Adj x y ∧ paint o (place x)=paint o (place y)
      · simp [cost,h,ok x y h.1]
      · simp [h]
    _ = score o ((univ : Finset V).val.map place) := by
      simp only [score,Multiset.map_map,Function.comp_def]
      rfl
    _ = 28 := bag ▸ star_score o inj

/-- Every maximal triangle-free graph on 22 vertices with 87 edges, maximum
degree at most eight and at least fourteen distinct open neighborhoods can be
made bipartite by deleting at most seventeen edges. -/
theorem cap_eight_87_cut {V : Type*} [Fintype V] (G : SimpleGraph V)
    (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤8)
    (types : 14≤(univ.image (fun x => G.neighborFinset x)).card) :
    ∃ f : V → Bool, lossOn G univ f≤34 := by
  classical
  obtain done|⟨a,b,ab,_,_,_,_,rep,tag,o,inj,labels,same,left,right,cross,star⟩ :=
    cap_eight_star_rows G sat order mass cap types
  · exact done
  let N (x : V) := G.neighborFinset x
  let P := (N a).erase b
  let Q := (N b).erase a
  let Z := (N a ∪ N b)ᶜ
  let R (x : V) := (N x ∩ Z).image tag
  change P.val.map R=o.leftRows at left
  change Q.val.map R=o.rightRows at right
  have ba : b∈N a := (G.mem_neighborFinset _ _).mpr ab
  have aa : a∈N b := (G.mem_neighborFinset _ _).mpr ab.symm
  have indep (v x y : V) (hx : x∈N v) (hy : y∈N v) : ¬G.Adj x y := fun xy =>
    sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp hy,xy⟩)
  have sep : Disjoint (N a) (N b) := disjoint_left.mpr fun x ha hb =>
    indep a b x ba ha ((G.mem_neighborFinset _ _).mp hb)
  have pN {x : V} (hx : x∈P) : x∈N a := (mem_erase.mp hx).2
  have qN {x : V} (hx : x∈Q) : x∈N b := (mem_erase.mp hx).2
  have zN {x : V} (hx : x∈Z) : x∉N a ∧ x∉N b := by simpa [Z] using hx
  let place (x : V) : Place := if x=a then .a else if x=b then .b else
    if x∈P then .p (R x) else if x∈Q then .q (R x) else .z (tag x)
  have pa : place a=.a := by simp [place]
  have pb : place b=.b := by simp [place,ab.ne.symm]
  have pp (x) (hx : x∈P) : place x=.p (R x) := by
    simp [place,hx,((G.mem_neighborFinset _ _).mp (pN hx)).ne.symm,(mem_erase.mp hx).1]
  have pq (x) (hx : x∈Q) : place x=.q (R x) := by
    have np : x∉P := fun h => disjoint_left.mp sep (pN h) (qN hx)
    simp [place,np,hx,((G.mem_neighborFinset _ _).mp (qN hx)).ne.symm,(mem_erase.mp hx).1]
  have pz (x) (hx : x∈Z) : place x=.z (tag x) := by
    obtain ⟨ha,hb⟩ := zN hx
    have xa : x≠a := fun e => hb (e ▸ aa)
    have xb : x≠b := fun e => ha (e ▸ ba)
    have np : x∉P := fun h => ha (pN h)
    have nq : x∉Q := fun h => hb (qN h)
    simp [place,xa,xb,np,nq]
  have pieces : (univ : Finset V).val={a}+{b}+P.val+Q.val+Z.val := by
    have sum_union (S T : Finset V) (h : Disjoint S T) : (S∪T).val=S.val+T.val := by
      rw [← disjUnion_eq_union S T h]; rfl
    have base : ((N a ∪ N b) ∪ Z)=univ := by
      ext x; simp only [Z,mem_union,mem_compl,mem_univ,iff_true]; tauto
    have peel (S : Finset V) (x) (hx : x∈S) : S.val={x}+(S.erase x).val := by
      rw [Multiset.singleton_add]; exact (Multiset.cons_erase hx).symm
    rw [← base,sum_union _ _ (by exact disjoint_compl_right),sum_union _ _ sep,
      peel (N a) b ba,peel (N b) a aa]
    dsimp only [P,Q]; ac_rfl
  have outside : Z.val.map tag=(univ : Finset (Fin 4)).val+univ.val := by
    ext i
    rw [Multiset.count_map, Multiset.count_add, Multiset.count_eq_one_of_mem univ.nodup (mem_univ i)]
    change (Z.filter (fun x => i=tag x)).card=2
    simpa only [eq_comm] using (labels i).2.2
  have allplaces : (univ : Finset V).val.map place=places o := by
    have mp := Multiset.map_congr rfl (show ∀ x∈P.val, place x=(Place.p ∘ R) x from pp)
    have mq := Multiset.map_congr rfl (show ∀ x∈Q.val, place x=(Place.q ∘ R) x from pq)
    have mz := Multiset.map_congr rfl (show ∀ x∈Z.val, place x=(Place.z ∘ tag) x from pz)
    rw [pieces]
    simp only [Multiset.map_add,Multiset.map_singleton,pa,pb,mp,mq,mz,← Multiset.map_map,
      left,right,outside,places]
  have partition (x : V) : x=a ∨ x=b ∨ x∈P ∨ x∈Q ∨ x∈Z := by
    by_cases ha : x=a
    · exact Or.inl ha
    by_cases hb : x=b
    · exact Or.inr (Or.inl hb)
    simp [P,Q,Z,ha,hb]; tauto
  have reaches {x y : V} (hy : y∈Z) (h : G.Adj x y) : tag y∈R x :=
    mem_image_of_mem _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,hy⟩)
  have adj_rep {x y : V} (hx : x∈Z) (h : G.Adj x y) : G.Adj (rep (tag x)) y := by
    apply (G.mem_neighborFinset _ _).mp
    have eq : G.neighborFinset x=G.neighborFinset (rep (tag x)) := same x hx
    rw [← eq]
    exact (G.mem_neighborFinset _ _).mpr h
  have between {x y : V} (hx : x∈Z) (hy : y∈Z) (h : G.Adj x y) :
      tag x≠tag y ∧ (tag x=o.c ∨ tag y=o.c) := by
    have both := (adj_rep hy (adj_rep hx h).symm).symm
    have ne : tag x ≠ tag y := fun e => both.ne (congrArg rep e)
    exact ⟨ne,(star _ _ ne).mp both⟩
  have ok (x y : V) (h : G.Adj x y) : allowed o.c (place x) (place y)=true := by
    rcases partition x with rfl|rfl|xp|xq|xz <;> rcases partition y with rfl|rfl|yp|yq|yz
    all_goals simp (disch := assumption) only [pa,pb,pp,pq,pz,allowed,decide_eq_true_eq,
      Bool.false_eq_true]
    all_goals first
      | exact h.ne rfl
      | exact indep a _ _ (pN xp) (pN yp) h
      | exact indep b _ _ (qN xq) (qN yq) h
      | exact indep a _ _ ba (pN yp) h
      | exact indep a _ _ (pN xp) ba h
      | exact indep b _ _ aa (qN yq) h
      | exact indep b _ _ (qN xq) aa h
      | exact (zN yz).1 ((G.mem_neighborFinset _ _).mpr h)
      | exact (zN yz).2 ((G.mem_neighborFinset _ _).mpr h)
      | exact (zN xz).1 ((G.mem_neighborFinset _ _).mpr h.symm)
      | exact (zN xz).2 ((G.mem_neighborFinset _ _).mpr h.symm)
      | exact (cross _ xp _ yq).mp h
      | exact (cross _ yp _ xq).mp h.symm
      | exact reaches yz h
      | exact reaches xz h.symm
      | exact between xz yz h
  obtain ⟨f,hf⟩ := cut_of_places G o inj place allplaces ok
  exact ⟨f,le_trans hf (by decide)⟩

#print axioms cap_eight_87_cut

/-- At 87 edges a remaining obstruction of maximum degree at most nine
has one to seven independent vertices of degree nine. Their neighborhoods
each contain at least three units of the total degree deficit below eight. -/
theorem nine_frontier_87 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (types : 14≤(univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let δ (x : V) := 8-G.degree x
    1≤A.card ∧ A.card≤7 ∧ (∀ x∈A, ∀ y∈A, ¬G.Adj x y) ∧
      (∑ x, δ x)=A.card+2 ∧ (∀ a∈A, 3≤∑ x∈G.neighborFinset a, δ x) ∧
      ∀ I : Finset V, (∀ x∈I, ∀ y∈I, ¬G.Adj x y) → I.card≤9 := by
  classical
  intro A δ
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have da (x) (hx : x∈A) : G.degree x=9 := (mem_filter.mp hx).2
  have nonempty : A.Nonempty := by
    by_contra h
    apply bad (cap_eight_87_cut G sat order mass _ types)
    intro x
    have ne : G.degree x≠9 := fun e => h ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    have upper := cap x; omega
  have limit (I : Finset V) (hi : ∀ x∈I, ∀ y∈I, ¬G.Adj x y) : (∑ x∈I, G.degree x)≤69 := by
    have e := independent_identity G I hi
    have fail : 34<lossOn G univ (fun x => decide (x∈I)) := by by_contra! h; exact bad ⟨_,h⟩
    omega
  have seven := limit A ia
  rw [sum_congr rfl da,sum_const,Nat.nsmul_eq_mul] at seven
  have each (x : V) : G.degree x+δ x=8+(if G.degree x=9 then 1 else 0) := by
    have le := cap x; dsimp [δ]; split_ifs <;> omega
  have ds := sum_congr (s₁:=univ) rfl (fun x _ => each x)
  simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,
    card_univ,order,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id] at ds
  change 2*87+(∑ x, δ x)=22*8+A.card at ds
  have tot : (∑ x, δ x)=A.card+2 := by omega
  have bound (I : Finset V) : 8*I.card≤(∑ x∈I, G.degree x)+∑ x∈I, δ x := by
    have e := sum_le_sum (s:=I) (fun (x : V) _ => show 8≤G.degree x+δ x by dsimp [δ]; omega)
    simpa only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,Nat.mul_comm 8] using e
  refine ⟨card_pos.mpr nonempty,by omega,ia,tot,?_,?_⟩
  · intro a ha
    have lower := bound (G.neighborFinset a)
    have upper := limit (G.neighborFinset a) (fun x hx y hy xy => sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp hy,xy⟩))
    rw [G.card_neighborFinset_eq_degree,da a ha] at lower
    omega
  · intro I hi
    have upper := limit I hi
    have lower := bound I
    have sub := sum_le_univ_sum_of_nonneg (s:=I) (f:=δ) (fun _ => Nat.zero_le _)
    omega

#print axioms nine_frontier_87

end Erdos23PairedRows
