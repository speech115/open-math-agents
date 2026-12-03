import EightPairsCut14

/-! A cut of a residual set together with independent vertices whose
neighbours there lie entirely on one side of the cut. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ResidualSplit14
open FiveTotals16 (edgesOn)
open private mask mask_add Independent independent_zero FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Extending a cut of D catches every edge from X into D when each
vertex of X has a monochromatic neighbourhood in D. -/
theorem extend_cut (D X T : Finset V) (dx : Disjoint D X) (sub : T⊆D) (ind : Independent G X)
    (rows : ∀ x∈X,mask G D x⊆T ∨ Disjoint (mask G D x) T) :
    ∃ P⊆D∪X,(∑ x∈P,(mask G ((D∪X)\P) x).card)=
      (∑ x∈T,(mask G (D\T) x).card)+∑ x∈X,(mask G D x).card := by
  classical
  let F := X.filter fun x => Disjoint (mask G D x) T
  let P := T∪F
  let Q := D\T∪(X\F)
  have fx : F⊆X := filter_subset ..
  have pq : (D∪X)\P=Q := by
    ext x
    have sep : x∈D → x∈X → False := fun d a => Finset.disjoint_left.mp dx d a
    have h := @sub x
    have j := @fx x
    simp only [Q,P,mem_sdiff,mem_union]; tauto
  have sepT := dx.mono sub fx
  have sepQ := dx.mono (show D\T⊆D from sdiff_subset) (show X\F⊆X from sdiff_subset)
  have same (A B : Finset V) (ab : Disjoint A B) (bx : B⊆X) (no : ∀ x∈B,Disjoint (mask G D x) A)
      (ad : A⊆D) : edgesOn G (A∪B)=edgesOn G A := by
    have z := independent_zero G B (fun i hi j hj => ind i (bx hi) j (bx hj))
    have u := FiveHighParts.induced_volume G B
    change (∑ x∈B,(mask G B x).card)=2*edgesOn G B at u
    have emp (x) (xb : x∈B) : mask G A x=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro y h
      exact Finset.disjoint_left.mp (no x xb) (mem_inter.mpr ⟨(mem_inter.mp h).1,ad (mem_inter.mp h).2⟩) (mem_inter.mp h).2)
    have edge := PairTransversal15.edge_union G A B ab
    rw [sum_congr rfl (fun x h => (congrArg card (emp x h)).trans card_empty),sum_const_zero] at edge
    omega
  have ep : edgesOn G P=edgesOn G T := same T F sepT fx (fun _ m => (mem_filter.mp m).2) sub
  have eq' : edgesOn G Q=edgesOn G (D\T) := same _ _ sepQ (fun _ h => (mem_sdiff.mp h).1) (by
    intro x hx
    obtain ⟨xm,off⟩ := mem_sdiff.mp hx
    have yes := (rows x xm).resolve_right (fun dis => off (mem_filter.mpr ⟨xm,dis⟩))
    exact Finset.disjoint_left.mpr fun y ym h => (mem_sdiff.mp h).2 (yes ym)) sdiff_subset
  have allv := PairTransversal15.edge_union G D X dx
  have xx := independent_zero G X ind
  have vol := FiveHighParts.induced_volume G X
  change (∑ x∈X,(mask G X x).card)=2*edgesOn G X at vol
  have ps : P⊆D∪X := union_subset_union sub fx
  have h := PairTransversal15.edge_union G ((D∪X)\P) P sdiff_disjoint
  rw [sdiff_union_of_subset ps,pq,eq',ep] at h
  have g := PairTransversal15.edge_union G (D\T) T sdiff_disjoint
  rw [sdiff_union_of_subset sub] at g
  exact ⟨P,ps,by rw [pq]; omega⟩

#print axioms extend_cut
end Erdos23AdjacentNine.ResidualSplit14
