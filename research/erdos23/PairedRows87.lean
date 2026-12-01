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

set_option maxHeartbeats 400000 in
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
  obtain ⟨c,hc⟩ := star
  refine Or.inr ⟨a,b,edge,da,db,other,show m=12 by rw [mult,← sz,num],rep,tag,labels,same,c,?_⟩
  intro i j ne
  have cover : ∀ i j : Fin 4, i≠j → ∃ k, ((ends k).1=i ∧ (ends k).2=j) ∨ ((ends k).1=j ∧ (ends k).2=i) := by decide
  obtain ⟨k,ij|ji⟩ := cover i j ne
  · have h := hc k
    simp only [quotientEdges,mem_filter,mem_univ,true_and,ij.1,ij.2] at h
    exact h
  · have h := hc k
    simp only [quotientEdges,mem_filter,mem_univ,true_and,ji.1,ji.2] at h
    exact (G.adj_comm _ _).trans (h.trans or_comm)

#print axioms cap_eight_star

end Erdos23PairedRows
