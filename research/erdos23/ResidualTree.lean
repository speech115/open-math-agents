import IsolateBoxes
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The disconnected bipartite graphs with six vertices and five edges
are a square and a separate edge, or a square with a pendant edge and
an isolate. Use the checked cuts for these models to reduce the whole
five-edge case to trees. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ResidualTree
open private mask volume_union independent_zero internal_sum Independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def vol (S : Finset V) := ∑ x∈S,(mask G S x).card
private noncomputable def edgesAcross (P Q : Finset V) :=
  (P ×ˢ Q).filter fun t => G.Adj t.1 t.2

private theorem across_count (P Q : Finset V) :
    (edgesAcross G P Q).card=∑ x∈P,(mask G Q x).card := by
  unfold edgesAcross
  rw [card_filter,sum_product]
  apply sum_congr rfl
  intro x _
  rw [sum_boole,Nat.cast_id]
  congr 1
  ext y
  simp [mask,and_comm]

private theorem parts (S : Finset V) (c : V → Bool)
    (ok : ∀ x∈S,∀ y∈S,G.Adj x y → c x≠c y) :
    ∃ P Q : Finset V, P∪Q=S ∧ Disjoint P Q ∧ Independent G P ∧ Independent G Q ∧
      vol G S=2*(edgesAcross G P Q).card := by
  classical
  let P := S.filter fun x => c x=true
  let Q := S\P
  have ps : P⊆S := filter_subset ..
  have join : P∪Q=S := union_sdiff_of_subset ps
  have sep : Disjoint P Q := disjoint_sdiff
  have falseQ (x) (xm : x∈Q) : c x=false := by
    have n := (mem_sdiff.mp xm).2
    simpa [P,(mem_sdiff.mp xm).1] using n
  have ip : Independent G P := fun x xm y ym h => ok x (ps xm) y (ps ym) h
    ((mem_filter.mp xm).2.trans (mem_filter.mp ym).2.symm)
  have iq : Independent G Q := fun x xm y ym h => ok x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1 h
    ((falseQ x xm).trans (falseQ y ym).symm)
  refine ⟨P,Q,join,sep,ip,iq,?_⟩
  have size := across_count G P Q
  have eq := volume_union G P Q sep
  rw [join,independent_zero G P ip,independent_zero G Q iq,internal_sum G Q P,←size] at eq
  simpa only [vol,zero_add] using eq

private theorem cut_volume (X Y : Finset V) (dis : Disjoint X Y)
    (no : ∀ x∈X,∀ y∈Y,¬G.Adj x y) : vol G (X∪Y)=vol G X+vol G Y := by
  have z (y) (ym : y∈Y) : mask G X y=∅ := eq_empty_iff_forall_notMem.mpr fun x h =>
    no x (mem_inter.mp h).2 y ym ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
  have eq := volume_union G X Y dis
  have zero := sum_eq_zero (s:=Y) (f:=fun y => (mask G X y).card) fun y ym => by rw [z y ym,card_empty]
  simpa only [zero,Nat.mul_zero,add_zero,vol] using eq

private theorem three_vertices (S : Finset V) (size : S.card=3) (c : V → Bool)
    (ok : ∀ x∈S,∀ y∈S,G.Adj x y → c x≠c y) : vol G S≤4 := by
  obtain ⟨P,Q,join,sep,_,_,e⟩ := parts G S c ok
  have four := card_le_card (filter_subset .. : edgesAcross G P Q⊆P ×ˢ Q)
  change (edgesAcross G P Q).card≤(P ×ˢ Q).card at four
  rw [card_product] at four
  have pc := card_union_of_disjoint sep
  rw [join,size] at pc
  have small {a b : ℕ} (s : a+b=3) : a*b≤2 := by
    have ha : a≤3 := by omega
    interval_cases a <;> omega
  have := small pc.symm
  omega

-- Label K₂,₃ minus the missing pair (r,l), together with its isolate.
omit [Fintype V] in
private theorem label_missing_pair (R P Q : Finset V) (z : V) (six : R.card=6)
    (zr : z∈R) (iso : ∀ w∈R,¬G.Adj z w) (join : P∪Q=R.erase z)
    (ip : Independent G P) (iq : Independent G Q) (pc : P.card=2) (qc : Q.card=3)
    (five : (edgesAcross G P Q).card=5) :
    ∃ f : Fin 6 → V, Function.Injective f ∧ R=univ.image f ∧
      ∀ i j,G.Adj (f i) (f j) ↔ j∈IsolateBoxes.squareLeafNeighbors i := by
  classical
  let H := (P ×ˢ Q)\edgesAcross G P Q
  have hc : H.card=1 := by dsimp only [H]; rw [card_sdiff_of_subset (show edgesAcross G P Q⊆P ×ˢ Q from filter_subset ..),card_product,pc,qc,five]
  obtain ⟨⟨r,l⟩,hole⟩ := card_eq_one.mp hc
  have hl : (r,l)∈H := hole ▸ mem_singleton_self _
  obtain ⟨rm,lm⟩ := mem_product.mp (mem_sdiff.mp hl).1
  have absent : ¬G.Adj r l := fun edge => (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨(mem_sdiff.mp hl).1,edge⟩)
  have cross (a b : V) (am : a∈P) (bm : b∈Q) (ne : (a,b)≠(r,l)) : G.Adj a b := by
    by_contra no
    have m : (a,b)∈H := mem_sdiff.mpr ⟨mem_product.mpr ⟨am,bm⟩,fun h => no (mem_filter.mp h).2⟩
    exact ne (mem_singleton.mp (hole ▸ m))
  have p1 : (P.erase r).card=1 := by rw [card_erase_of_mem rm,pc]
  have q2 : (Q.erase l).card=2 := by rw [card_erase_of_mem lm,qc]
  obtain ⟨p,peq⟩ := card_eq_one.mp p1
  obtain ⟨q,s,qs,qeq⟩ := card_eq_two.mp q2
  have hp := mem_erase.mp (show p∈P.erase r from peq ▸ mem_singleton_self _)
  have hq := mem_erase.mp (show q∈Q.erase l from qeq ▸ mem_insert_self _ _)
  have hs := mem_erase.mp (show s∈Q.erase l from qeq ▸ mem_insert_of_mem (mem_singleton_self _))
  have pList : P={r,p} := by rw [←peq,insert_erase rm]
  have qList : Q={l,q,s} := by rw [←qeq,insert_erase lm]
  let f : Fin 6 → V := ![z,p,q,r,s,l]
  have labels : univ.image f={z,p,q,r,s,l} := by
    ext x
    simp only [mem_image,mem_univ,true_and,Fin.exists_fin_succ,Finset.mem_insert,Finset.mem_singleton]
    change (z=x ∨ p=x ∨ q=x ∨ r=x ∨ s=x ∨ l=x ∨ _) ↔ _
    simp [eq_comm]
  have cover : R=univ.image f := by
    rw [labels,←insert_erase zr,←join,pList,qList]
    ext; simp only [mem_insert,mem_union,mem_singleton]; tauto
  have inj : Function.Injective f := by
    have sz : (univ.image f).card=(univ : Finset (Fin 6)).card := by rw [←cover,six,card_univ,Fintype.card_fin]
    exact fun _ _ eq => (card_image_iff.mp sz) (mem_univ _) (mem_univ _) eq
  have zno (i : Fin 6) : ¬G.Adj z (f i) := iso _ (cover ▸ mem_image_of_mem f (mem_univ i))
  have pq := cross p q hp.2 hq.2 (fun e => hp.1 (congrArg Prod.fst e))
  have ps := cross p s hp.2 hs.2 (fun e => hp.1 (congrArg Prod.fst e))
  have pl := cross p l hp.2 lm (fun e => hp.1 (congrArg Prod.fst e))
  have rq := cross r q rm hq.2 (fun e => hq.1 (congrArg Prod.snd e))
  have rs := cross r s rm hs.2 (fun e => hs.1 (congrArg Prod.snd e))
  have qp := pq.symm
  have sp := ps.symm
  have lp := pl.symm
  have qr := rq.symm
  have sr := rs.symm
  have pr := ip p hp.2 r rm
  have nqs := iq q hq.2 s hs.2
  have nql := iq q hq.2 l lm
  have nsl := iq s hs.2 l lm
  refine ⟨f,inj,cover,?_⟩
  intro i j
  have rev {a b : V} (h : ¬G.Adj a b) : ¬G.Adj b a := fun e => h e.symm
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (iff_true_right (by decide)).mpr (by assumption)
    | apply (iff_false_right (by decide)).mpr
  all_goals first
    | assumption
    | exact G.loopless.irrefl _
    | exact zno _
    | exact rev (zno _)
    | apply rev; assumption

private theorem isolate_model (R : Finset V) (six : R.card=6) (ten : vol G R=10)
    (c : V → Bool) (ok : ∀ x∈R,∀ y∈R,G.Adj x y → c x≠c y)
    (z : V) (zr : z∈R) (iso : ∀ w∈R,¬G.Adj z w) :
    ∃ f : Fin 6 → V, Function.Injective f ∧ R=univ.image f ∧
      ∀ i j,G.Adj (f i) (f j) ↔ j∈IsolateBoxes.squareLeafNeighbors i := by
  classical
  let S := R.erase z
  have sep : Disjoint S ({z} : Finset V) := Finset.disjoint_left.mpr fun w m h => (mem_erase.mp m).1 (mem_singleton.mp h)
  have combined : S∪{z}=R := by simpa only [union_singleton,S] using insert_erase zr
  have sum := cut_volume G S {z} sep (fun x xm y ym e =>
    iso x (mem_erase.mp xm).2 ((mem_singleton.mp ym) ▸ e.symm))
  have vz : vol G {z}=0 := independent_zero G {z} (by
    intro x xm y ym; rw [mem_singleton.mp xm,mem_singleton.mp ym]; exact G.loopless.irrefl _)
  rw [combined,vz,add_zero,ten] at sum
  obtain ⟨P,Q,j,d,ip,iq,eq⟩ := parts G S c (fun x xm y ym => ok x (mem_erase.mp xm).2 y (mem_erase.mp ym).2)
  have dim := card_union_of_disjoint d
  rw [j,show S.card=5 by dsimp only [S]; rw [card_erase_of_mem zr,six]] at dim
  have ef : (edgesAcross G P Q).card=5 := by omega
  have large := card_le_card (filter_subset .. : edgesAcross G P Q ⊆P ×ˢ Q)
  change (edgesAcross G P Q).card≤(P ×ˢ Q).card at large
  rw [ef,card_product] at large
  have dims {a b : ℕ} (s : 5=a+b) (mul : 5≤a*b) : (a=2 ∧ b=3) ∨ (b=2 ∧ a=3) := by
    have le : a≤5 := by omega
    interval_cases a <;> omega
  rcases dims dim large with h|h
  · exact label_missing_pair G R P Q z six zr iso j ip iq h.1 h.2 ef
  · have rev : (edgesAcross G Q P).card=(edgesAcross G P Q).card := by rw [across_count,across_count,internal_sum G Q P]
    exact label_missing_pair G R Q P z six zr iso ((union_comm ..).trans j) iq ip h.1 h.2 (rev.trans ef)

-- Separate one reachable class from the rest, choosing the smaller
-- side. Its size is one, two, or three.
omit [Fintype V] in
private theorem small_separation (R : Finset V) (non : R.Nonempty)
    (disc : ¬(G.induce (R:Set V)).Connected) :
    ∃ X Y : Finset V, X∪Y=R ∧ Disjoint X Y ∧ X.Nonempty ∧ X.card≤Y.card ∧
      ∀ x∈X,∀ y∈Y,¬G.Adj x y := by
  classical
  let K := G.induce (R:Set V)
  obtain ⟨r,rr⟩ := non
  let root : (R:Set V) := ⟨r,rr⟩
  let X := R.filter fun x => ∃ h : x∈R,K.Reachable root ⟨x,h⟩
  let Y := R\X
  have sub : X⊆R := filter_subset ..
  have join : X∪Y=R := union_sdiff_of_subset sub
  have sep : Disjoint X Y := disjoint_sdiff
  have xn : X.Nonempty := ⟨r,mem_filter.mpr ⟨rr,rr,SimpleGraph.Reachable.rfl⟩⟩
  have yn : Y.Nonempty := by
    by_contra! empty
    apply disc
    apply K.connected_iff_exists_forall_reachable.mpr
    refine ⟨root,?_⟩
    intro w
    have m : w.val∈X := by
      by_contra h
      exact (notMem_empty w.val) (empty ▸ (mem_sdiff.mpr ⟨w.prop,h⟩ : w.val∈Y))
    obtain ⟨_,reach⟩ := (mem_filter.mp m).2
    exact reach
  have no (x) (xm : x∈X) (y) (ym : y∈Y) (edge : G.Adj x y) : False := by
    obtain ⟨xr,reach⟩ := (mem_filter.mp xm).2
    obtain ⟨yr,out⟩ := mem_sdiff.mp ym
    have e : K.Adj ⟨x,xr⟩ ⟨y,yr⟩ := edge
    exact out (mem_filter.mpr ⟨yr,yr,reach.trans e.reachable⟩)
  by_cases le : X.card≤Y.card
  · exact ⟨X,Y,join,sep,xn,le,no⟩
  · exact ⟨Y,X,(union_comm ..).trans join,sep.symm,yn,by omega,fun y ym x xm e => no x xm y ym e.symm⟩

/-- Every disconnected six-vertex, five-edge residual at adjacent roots
admits a cut of the whole graph deleting at most seventeen edges. -/
theorem disconnected_five_edge_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=5 → ¬(G.induce (R:Set V)).Connected →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six five disc
  by_contra bad
  obtain ⟨c,ok⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
  have volR : vol G R=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
  rw [five] at volR
  obtain ⟨X,Y,join,sep,xn,le,no⟩ := small_separation G R (card_pos.mp (by omega)) disc
  have xs : X⊆R := join ▸ subset_union_left
  have ys : Y⊆R := join ▸ subset_union_right
  have cnt := card_union_of_disjoint sep
  rw [join,six] at cnt
  have positive := card_pos.mpr xn
  have isolate (z) (zr : z∈R) (free : ∀ y∈R,¬G.Adj z y) : False := by
    obtain ⟨f,inj,whole,spec⟩ := isolate_model G R six volR c ok z zr free
    exact bad (IsolateBoxes.square_leaf_isolate_cut G sat mass cap uv f inj whole spec)
  rcases (show X.card=1 ∨ X.card=2 ∨ X.card=3 by omega) with one|two|three
  · obtain ⟨z,eq⟩ := card_eq_one.mp one
    have zz : z∈X := eq ▸ mem_singleton_self _
    apply isolate z (xs zz)
    intro y yr
    rcases mem_union.mp (join ▸ yr : y∈X∪Y) with m|m
    · have yy : y=z := mem_singleton.mp (eq ▸ m)
      rw [yy]; exact G.loopless.irrefl z
    · exact no z zz y m
  · obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp two
    have pm : p∈X := eq ▸ mem_insert_self _ _
    have qm : q∈X := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have conf (x y : V) (xm : x∈X) (ym : y∈R) (xy : G.Adj x y) : y∈X :=
      (mem_union.mp (join ▸ ym : y∈X∪Y)).resolve_right (fun h => no x xm y h xy)
    by_cases edge : G.Adj p q
    · have get (x y : V) (xm : x∈X) (ym : y∈X) (e : G.Adj x y) (pair : X={x,y}) :
          (G.neighborFinset x∩R).card=1 := by
        have one : G.neighborFinset x∩R={y} := by
          ext w
          constructor
          · intro m
            have xw := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
            have wX := conf x w xm (mem_inter.mp m).2 xw
            exact ((mem_insert.mp (pair ▸ wX)).resolve_left (fun h => G.loopless.irrefl _ (h ▸ xw)))
          · intro wm
            obtain rfl := mem_singleton.mp wm
            exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xs ym⟩
        rw [one,card_singleton]
      exact bad (ComponentCut.isolated_edge_cut G sat order mass cap uv six five p (xs pm) q (xs qm) edge
        (get p q pm qm edge eq) (get q p qm pm edge.symm (eq.trans (Finset.pair_comm ..))))
    · apply isolate p (xs pm)
      intro y yr py
      rcases mem_insert.mp (eq ▸ conf p y pm yr py) with h|h
      · exact G.loopless.irrefl _ (h ▸ py)
      · exact edge ((mem_singleton.mp h) ▸ py)
  · have y3 : Y.card=3 := by omega
    have xlim := three_vertices G X three c (fun x xm y ym => ok x (xs xm) y (xs ym))
    have ylim := three_vertices G Y y3 c (fun x xm y ym => ok x (ys xm) y (ys ym))
    have eq := cut_volume G X Y sep no
    rw [join] at eq
    omega

#print axioms disconnected_five_edge_cut

/-- In an obstruction, every adjacent pair leaving six vertices leaves
at most four induced edges, or exactly five edges forming a tree. -/
theorem four_edges_or_tree (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let H := G.induce (R:Set V)
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    H.edgeFinset.card≤4 ∨ (H.edgeFinset.card=5 ∧ H.IsTree) := by
  classical
  intro R H six bad
  have upper := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).1
  change H.edgeFinset.card≤5 at upper
  by_cases low : H.edgeFinset.card≤4
  · exact Or.inl low
  · have five : H.edgeFinset.card=5 := by omega
    have con : H.Connected := by
      by_contra disc
      exact bad (disconnected_five_edge_cut G sat order mass cap uv six five disc)
    refine Or.inr ⟨five,H.isTree_iff_connected_and_card.mpr ⟨con,?_⟩⟩
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,H.card_edgeSet,five]
    exact ((Fintype.card_coe R).trans six).symm

#print axioms four_edges_or_tree

open private mask_add mask_disjoint mono loss_on_union neighbor_independent from AdjacentNine
open private NineCover.proper from NineReroot

-- Reverse each residual vertex whose external savings exceed its
-- residual degree. Charge newly monochromatic edges to reversed endpoints.
private theorem switch_lower (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (g : V → Bool) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    let cost (b : Bool) (x : V) := if b then (mask G A x).card else (mask G B x).card
    (∀ x∈R,∀ y∈R,G.Adj x y → g x≠g y) →
    18≤∑ x∈R,min (cost (g x) x) (cost (!(g x)) x+(mask G R x).card) := by
  classical
  intro A B W R cost ok
  let F := R.filter fun x => cost (!(g x)) x+(mask G R x).card < cost (g x) x
  let S := R\F
  let t (x : V) := if x∈F then !(g x) else g x
  have fr : F⊆R := filter_subset ..
  let c (x : V) := if x∈R then t x else decide (x∈A)
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have ca (x) (xm : x∈A) : c x=true := by
    have h : x∈W := mem_union_left _ xm
    simp [c,R,h,xm]
  have cb (x) (xm : x∈B) : c x=false := by
    have h : x∈W := mem_union_right _ xm
    have na : x∉A := fun a => Finset.disjoint_left.mp ab a xm
    simp [c,R,h,na]
  have cr (x) (xm : x∈R) : c x=t x := if_pos xm
  have root := NineCover.proper G A B (fun x xm y ym => neighbor_independent G ht u x y xm ym)
    (fun x xm y ym => neighbor_independent G ht v x y xm ym)
  have cw (x) (xm : x∈W) : c x=decide (x∈A) := if_neg (fun h => (mem_compl.mp h) xm)
  have zero (S : Finset V) (proper : ∀ x∈S,∀ y∈S,G.Adj x y → c x≠c y) : lossOn G S c=0 := by
    exact sum_eq_zero fun x xm => sum_eq_zero fun y ym => if_neg (fun h => proper x xm y ym h.1 h.2)
  have zw := zero W (fun x xm y ym h => by rw [cw x xm,cw y ym]; exact root x xm y ym h)
  have row (x) (xm : x∈R) : (∑ y∈W,mono G c x y)=if t x then (mask G A x).card else (mask G B x).card := by
    unfold mono
    rw [sum_boole,Nat.cast_id]
    cases gx : t x
    · change (W.filter _).card=(mask G B x).card
      congr 1; ext y
      by_cases a : y∈A
      · have b : y∉B := Finset.disjoint_left.mp ab a
        simp [mask,b,cr x xm,gx,ca y a]
      · by_cases b : y∈B
        · simp [mask,W,a,b,cr x xm,gx,cb y b]
        · simp [mask,W,a,b]
    · change (W.filter _).card=(mask G A x).card
      congr 1; ext y
      by_cases b : y∈B
      · have a : y∉A := fun h => Finset.disjoint_left.mp ab h b
        simp [mask,a,cr x xm,gx,cb y b]
      · by_cases a : y∈A
        · simp [mask,W,a,b,cr x xm,gx,ca y a]
        · simp [mask,W,a,b]

  have zs := zero S (fun x xm y ym e => by
    obtain ⟨xr,xf⟩ := mem_sdiff.mp xm
    obtain ⟨yr,yf⟩ := mem_sdiff.mp ym
    simpa only [cr x xr,cr y yr,t,if_neg xf,if_neg yf] using ok x xr y yr e)
  have zf := zero F (fun x xm y ym e => by
    rw [cr x (fr xm),cr y (fr ym)]
    simp only [t,if_pos xm,if_pos ym]
    exact fun h => ok x (fr xm) y (fr ym) e (by simpa using congrArg Bool.not h))
  have link (x : V) : (∑ y∈S,mono G c x y)≤(mask G R x).card := by
    unfold mono
    rw [sum_boole,Nat.cast_id]
    apply card_le_card
    intro y ym
    obtain ⟨ys,xy,_⟩ := mem_filter.mp ym
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,(mem_sdiff.mp ys).1⟩
  have cutR := loss_on_union G S F (show Disjoint S F from disjoint_sdiff.symm) c
  rw [show S∪F=R from sdiff_union_of_subset fr,zs,zf] at cutR
  have inside := sum_le_sum (s:=F) fun x _ => link x
  have cut := loss_on_union G W R disjoint_compl_right c
  rw [show W∪R=univ from union_compl _,zw,sum_congr rfl row] at cut
  have piece (x) (xm : x∈R) :
      min (cost (g x) x) (cost (!(g x)) x+(mask G R x).card) =
        cost (t x) x + (if x∈F then (mask G R x).card else 0) := by
    by_cases xf : x∈F
    · have lt := (mem_filter.mp xf).2
      rw [min_eq_right (le_of_lt lt)]
      simp [t,xf]
    · have le : cost (g x) x ≤ cost (!(g x)) x+(mask G R x).card :=
        le_of_not_gt (fun h => xf (mem_filter.mpr ⟨xm,h⟩))
      rw [min_eq_left le]
      simp [t,xf]
  have best := sum_congr (s₁:=R) rfl piece
  rw [sum_add_distrib,←sum_filter] at best
  have sub : R.filter (fun x => x∈F)=F := by ext x; simp [and_iff_right_of_imp (fun xf => fr xf)]
  rw [sub] at best
  change lossOn G univ c = 0 + lossOn G R c + 2*(∑ x∈R,cost (t x) x) at cut
  have lb : ¬lossOn G univ c≤34 := fun h => bad ⟨c,h⟩
  omega

/-- A necessary degree and attachment constraint for any six-vertex
bipartite residual of adjacent roots in an obstruction. The positive
part at each vertex charges its external imbalance beyond its internal degree. -/
theorem switch_budget (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let a (x : V) := (G.neighborFinset x∩A).card
    let b (x : V) := (G.neighborFinset x∩B).card
    let k (x : V) := (G.neighborFinset x∩R).card
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) → ∀ g : V → Bool,
    (∀ x∈R,∀ y∈R,G.Adj x y → g x≠g y) →
    2*(G.induce (R:Set V)).edgeFinset.card+(∑ x∈R,(8-G.degree x))+
      (∑ x∈R,(Nat.dist (a x) (b x)-k x)) ≤ 12 := by
  classical
  intro A B R a b k six bad g ok
  let cost (t : Bool) (x : V) := if t then a x else b x
  let price (t : Bool) (x : V) := min (cost t x) (cost (!t) x+k x)
  have lo : 18≤∑ x∈R,price (g x) x := switch_lower G ht uv bad g ok
  have flip := switch_lower G ht uv bad (fun x => !(g x)) (fun x xm y ym e => by
    exact fun h => ok x xm y ym e (by simpa using congrArg Bool.not h))
  change 18≤∑ x∈R,min (cost (!(g x)) x) (cost (!(!(g x))) x+k x) at flip
  have pair (t : Bool) (x) : price t x+price (!t) x+(Nat.dist (a x) (b x)-k x)=a x+b x := by
    cases t <;> simp only [price,cost,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,Nat.dist] <;> omega
  have sum := sum_congr (s₁:=R) rfl fun x _ => pair (g x) x
  simp only [sum_add_distrib] at sum
  change 18≤∑ x∈R,price (!(g x)) x at flip
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have vrow (x) : a x+b x+(mask G R x).card+(8-G.degree x)=8 := by
    have h := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B sep] at h
    change (G.neighborFinset x∩univ).card=a x+b x+(mask G R x).card at h
    rw [inter_univ,G.card_neighborFinset_eq_degree] at h
    have := cap x
    omega
  have vol := sum_congr (s₁:=R) rfl fun x _ => vrow x
  have internal : (∑ x∈R,(mask G R x).card)=_ := FiveHighParts.induced_volume G R
  simp only [sum_add_distrib,internal,sum_const,six,Nat.nsmul_eq_mul] at vol
  omega

#print axioms switch_budget

/-- If five residual edges occur in an obstruction, every residual leaf
has attachment imbalance at most three and at most one leaf attains three. -/
theorem five_edge_leaf_splits (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let k (x : V) := (G.neighborFinset x∩R).card
    let imbalance (x : V) := Nat.dist (G.neighborFinset x∩A).card (G.neighborFinset x∩B).card
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=5 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (∀ x∈R,k x=1 → imbalance x≤3) ∧ (R.filter fun x => k x=1 ∧ 3 ≤ imbalance x).card≤1 := by
  classical
  intro A B R k imbalance six five bad
  obtain ⟨g,ok⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
  let excess (x : V) := imbalance x-k x
  have bound := switch_budget G sat.prop cap uv six bad g ok
  change 2*(G.induce (R:Set V)).edgeFinset.card+(∑ x∈R,(8-G.degree x))+(∑ x∈R,excess x) ≤ 12 at bound
  rw [five] at bound
  have total : (∑ x∈R,excess x)≤2 := by omega
  constructor
  · intro x xr leaf
    have le := single_le_sum (f:=excess) (fun _ _ => Nat.zero_le _) xr
    change imbalance x-k x≤_ at le
    omega
  · by_contra! many
    obtain ⟨x,xm,y,ym,ne⟩ := one_lt_card.mp many
    obtain ⟨xr,xl,xi⟩ := mem_filter.mp xm
    obtain ⟨yr,yl,yi⟩ := mem_filter.mp ym
    have sub : ({x,y} : Finset V)⊆R := insert_subset xr (singleton_subset_iff.mpr yr)
    have le := sum_le_sum_of_subset_of_nonneg (f:=excess) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using ne),sum_singleton] at le
    change imbalance x-k x+(imbalance y-k y)≤_ at le
    omega

#print axioms five_edge_leaf_splits
end Erdos23AdjacentNine.ResidualTree
