import TwentyThreeShores85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MixedFull23
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open ExteriorRowMove85 (fiber)
open TwentyThreeShores85 (Shores budget thin_column swap)
open private mask mask_add Independent neighbor_independent from AdjacentNine
open private holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- When z has at most three neighbours in the exterior, a hypothetical
obstruction must have a five-vertex row avoiding z and meeting both shores. -/
theorem mixed (tri : G.CliqueFree 3) {A B X Y : Finset V} {z}
    (F : Frame G A B) (L : Shores G B X Y z) (ia : Independent G A)
    (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=23)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (few : (mask G X z).card+(mask G Y z).card≤3) :
    ∃ S : Finset V,S⊆X∪Y ∧ Independent G S ∧ S.card=5 ∧
      (S∩X).Nonempty ∧ (S∩Y).Nonempty := by
  classical
  let H := A.filter fun x => G.degree x=8
  have hc : 6≤H.card := MinFourExterior23.six_full G F cap mass
  have bx := (budget G F L ia cap mass bad).2
  have by' := (budget G F (swap G L) ia cap mass bad).2
  have zb : z∈B := L.cover ▸ mem_union_right _ (mem_singleton_self z)
  have total := F.sumB
  rw [mass,←L.cover,sum_union (disjoint_singleton_right.mpr L.out),sum_singleton,sum_union L.sep] at total
  have single : mask G {z} z=∅ := eq_empty_iff_forall_notMem.mpr fun x h => by
    obtain ⟨m,k⟩ := mem_inter.mp h
    obtain rfl := mem_singleton.mp k
    exact G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp m)
  have split := mask_add G z (X∪Y) {z} (disjoint_singleton_right.mpr L.out)
  rw [L.cover,mask_add G z X Y L.sep,single,card_empty] at split
  have dz := F.degreeB z zb
  let J := (fiber G A B X∪fiber G A B Y)∪mask G A z
  have escape : ¬H⊆J := by
    intro sub
    have h := (card_le_card sub).trans (card_union_le _ _)
    have j := card_union_le (fiber G A B X) (fiber G A B Y)
    omega
  obtain ⟨w,wh,wj⟩ := Finset.not_subset.mp escape
  have wa := (mem_filter.mp wh).1
  have high := (mem_filter.mp wh).2
  have dw := F.degreeA w wa
  let S := mask G B w
  have sc : S.card=5 := by change (mask G B w).card=5; omega
  have sub : S⊆X∪Y := by
    intro x h
    have xb : x∈B := (mem_inter.mp h).2
    rw [←L.cover] at xb
    apply (mem_union.mp xb).resolve_right
    intro k
    obtain rfl := mem_singleton.mp k
    exact wj (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm,wa⟩))
  have nx : S≠X := fun e => wj (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨wa,e⟩)))
  have ny : S≠Y := fun e => wj (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨wa,e⟩)))
  refine ⟨S,sub,fun x h y j => neighbor_independent G tri w x y (mem_inter.mp h).1 (mem_inter.mp j).1,sc,?_,?_⟩
  · by_contra no
    apply ny (eq_of_subset_of_card_le (fun x h => (mem_union.mp (sub h)).resolve_left
      (fun k => no ⟨x,mem_inter.mpr ⟨h,k⟩⟩)) (by rw [L.ys,sc]))
  · by_contra no
    apply nx (eq_of_subset_of_card_le (fun x h => (mem_union.mp (sub h)).resolve_right
      (fun k => no ⟨x,mem_inter.mpr ⟨h,k⟩⟩)) (by rw [L.xs,sc]))

private theorem four {r s : ℕ} (a : 0<r) (b : 0<s) (total : r+s=5) (h : r*s≤5) :
    r=4 ∨ s=4 := by
  have hr : r≤5 := by omega
  interval_cases r <;> omega

/-- Every balanced layout with at most three contacts from z has a cut
with at most seventeen undirected errors. -/
theorem cut (tri : G.CliqueFree 3) {A B X Y : Finset V} {z}
    (F : Frame G A B) (L : Shores G B X Y z) (ia : Independent G A)
    (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=23)
    (few : (mask G X z).card+(mask G Y z).card≤3) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨S,sub,ind,sc,px,qy⟩ := mixed G tri F L ia cap mass bad few
  let P := S∩X
  let Q := S∩Y
  have cov : P∪Q=S := (inter_union_distrib_left ..).symm.trans (inter_eq_left.mpr sub)
  have size := card_union_of_disjoint (show Disjoint P Q from L.sep.mono inter_subset_right inter_subset_right)
  rw [cov,sc] at size
  have cross : P ×ˢ Q⊆holes G X Y := by
    rintro ⟨x,y⟩ m
    obtain ⟨p,q⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp p).2,(mem_inter.mp q).2⟩,
      ind x (mem_inter.mp p).1 y (mem_inter.mp q).1⟩
  have bound := card_le_card cross
  rw [card_product,TwentyThreeShores85.missing_count G L mass] at bound
  have posX := (budget G F (swap G L) ia cap mass bad).1
  have posY := (budget G F L ia cap mass bad).1
  have thin {I : Finset V} (i5 : I.card=5) (n : (S∩I).card=4) {w} (ws : w∈S) :
      (mask G I w).card≤1 := by
    have sub' : mask G I w⊆I\(S∩I) := fun x h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,
      fun k => ind w ws x (mem_inter.mp k).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
    have a := card_le_card sub'
    rw [card_sdiff_of_subset inter_subset_right,i5,n] at a; exact a
  rcases four (r:=P.card) (s:=Q.card) (card_pos.mpr px) (card_pos.mpr qy) size.symm (by omega) with p|q
  · obtain ⟨y,h⟩ := qy
    exact bad (thin_column G F L cap mass (by omega) (mem_inter.mp h).2 (thin L.xs p (mem_inter.mp h).1))
  · obtain ⟨x,h⟩ := px
    exact bad (thin_column G F (swap G L) cap mass (by omega) (mem_inter.mp h).2 (thin L.ys q (mem_inter.mp h).1))

#print axioms mixed
#print axioms cut
end Erdos23AdjacentNine.MixedFull23
