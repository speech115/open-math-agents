import MatchedExterior85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.WingStar85
open FiveTotals16 (edgesOn)
open private mask Independent neighbor_independent internal_sum from AdjacentNine
open private crosses from SixBipartition16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Eight independent wing neighbours and two leftover wing vertices
account for all six internal wing edges. Each leftover vertex meets
three full vertices having no other wing neighbour. -/
theorem three_leaves (W Y : Finset V) (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    (wc : W.card=10) (yc : Y.card=2) (we : edgesOn G W=6)
    (row : ∀ w∈W,G.degree w=5+(mask G W w).card+(mask G Y w).card)
    (delta : (∑ w∈W,(8-G.degree w))≤2) {x : V} (eight : (mask G W x).card=8) :
    ∃ z∈W,(mask G W z).card=3 ∧ ∀ y∈mask G W z,
      G.degree y=8 ∧ mask G W y={z} ∧ mask G Y y=Y := by
  classical
  let I := mask G W x
  let J := W\I
  let k := fun w => (mask G W w).card
  let d := fun w => 8-G.degree w
  have iw : I⊆W := inter_subset_right
  have jw : J⊆W := sdiff_subset
  have ic : I.card=8 := eight
  have jc : J.card=2 := by rw [show J=W\I from rfl,card_sdiff_of_subset iw,wc,ic]
  have cov : I∪J=W := union_sdiff_of_subset iw
  have dis : Disjoint I J := disjoint_sdiff_self_right
  have ind : Independent G I := fun i hi j hj => neighbor_independent G tri x i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have qmax (w) : (mask G Y w).card≤2 := (card_le_card inter_subset_right).trans_eq yc
  have kmax (w) (wm : w∈W) : k w≤3 := by
    have := row w wm; have := cap w
    change (mask G W w).card≤3; omega
  have cost (w) (wm : w∈W) : 1≤k w+d w := by
    have h := row w wm; have a := qmax w; have b := cap w
    dsimp [k,d]; omega
  have inner := sum_congr (s₁:=I) rfl (fun w wm => congrArg card (crosses G I J ind w wm))
  rw [cov] at inner
  change (∑ w∈I,k w)=(∑ w∈I,(mask G J w).card) at inner
  have eff := PairTransversal15.edge_union G J I dis.symm
  rw [(union_comm _ _).trans cov,we,←inner] at eff
  have paid := sum_le_sum_of_subset_of_nonneg (f:=d) iw (fun _ _ _ => Nat.zero_le _)
  change (∑ w∈W,d w)≤2 at delta
  have floor := sum_le_sum (s:=I) (fun w wm => cost w (iw wm))
  have ones : (∑ _w∈I,(1:ℕ))=8 := by simp [ic]
  rw [ones,sum_add_distrib] at floor
  have ik : (∑ w∈I,k w)=6 := by omega
  have tight := (sum_eq_sum_iff_of_le (s:=I) (fun w wm => cost w (iw wm))).mp (by rw [ones,sum_add_distrib]; omega)
  rw [internal_sum G I J,ik] at inner
  have through (w) (wm : w∈J) : (mask G I w).card≤3 :=
    (card_le_card (show mask G I w⊆mask G W w from inter_subset_inter_left iw)).trans (kmax w (jw wm))
  have threes : (∑ _w∈J,(3:ℕ))=6 := by simp [jc]
  have each := (sum_eq_sum_iff_of_le (s:=J) through).mp (inner.symm.trans threes.symm)
  obtain ⟨z,zm⟩ := card_pos.mp (show 0<J.card by omega)
  have zi := each z zm
  have zw := kmax z (jw zm)
  have hit : mask G I z=mask G W z := eq_of_subset_of_card_le (inter_subset_inter_left iw) (by change k z≤_; omega)
  refine ⟨z,jw zm,hit ▸ zi,?_⟩
  intro y ym
  have yi : y∈I := (mem_inter.mp (show y∈mask G I z from hit.symm ▸ ym)).2
  have zy : z∈mask G W y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).symm,jw zm⟩
  have kp : 0<k y := card_pos.mpr ⟨z,zy⟩
  have t := tight y yi
  have capy := cap y
  have rowy := row y (iw yi)
  change G.degree y=5+k y+(mask G Y y).card at rowy
  change 1=k y+(8-G.degree y) at t
  have ky : k y=1 := by omega
  exact ⟨by omega,(eq_of_subset_of_card_le (singleton_subset_iff.mpr zy) (by rw [card_singleton]; exact ky.le)).symm,
    eq_of_subset_of_card_le inter_subset_right (by rw [yc]; omega)⟩

#print axioms three_leaves
end Erdos23AdjacentNine.WingStar85
