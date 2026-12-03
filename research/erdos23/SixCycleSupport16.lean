import SixOriginalCut16

/-! In the four-edge case the full singleton graph consists of a four-cycle
and two isolated vertices. Count the active support before assigning labels. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixCycleSupport16
open SixteenExchange (lows uniques fullRows)
open FiveTotals16 (edgesOn)
open private mask FiveHighParts.induced_volume from AdjacentNine
open private full_budget from SixEdgeCounts16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem support_four (U : Finset V) (tri : G.CliqueFree 3) (four : edgesOn G U=4)
    (even : ∀ x∈U,2 ∣ (mask G U x).card) :
    let A := U.filter fun x => 0<(mask G U x).card
    A.card=4 ∧ ∀ x∈A,(mask G U x).card=2 := by
  classical
  intro A
  have au : A⊆U := filter_subset _ _
  have eq (x) (xm : x∈U) : mask G A x=mask G U x := by
    apply Subset.antisymm (fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,au (mem_inter.mp m).2⟩)
    intro y m
    obtain ⟨xy,yu⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨xy,mem_filter.mpr ⟨yu,card_pos.mpr
      ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xy).symm,xm⟩⟩⟩⟩
  have total : (∑ x∈U,(mask G U x).card)=2*edgesOn G U := FiveHighParts.induced_volume G U
  have support : (∑ x∈A,(mask G U x).card)=(∑ x∈U,(mask G U x).card) := by
    apply sum_subset au; intro x xm off
    by_contra nz; exact off (mem_filter.mpr ⟨xm,Nat.pos_of_ne_zero nz⟩)
  have vol : (∑ x∈A,(mask G A x).card)=2*edgesOn G A := FiveHighParts.induced_volume G A
  rw [sum_congr rfl (fun x xm => congrArg card (eq x (au xm))),support,total,four] at vol
  have lower (x) (xm : x∈A) : 2≤(mask G U x).card := by
    have d := even x (au xm); have h := (mem_filter.mp xm).2; omega
  have bound := sum_le_sum lower
  have sum : (∑ x∈A,(mask G U x).card)=8 := by rw [support,total,four]
  rw [sum_const,Nat.nsmul_eq_mul,sum] at bound
  have atLeast : 4≤A.card := by
    by_contra! small
    have h := ((G.cliqueFree_induce_iff (A : Set V) 3).mpr tri.cliqueFreeOn).card_edgeFinset_le (r:=2)
    rw [show Fintype.card (A : Set V)=A.card from Fintype.card_coe A] at h
    change edgesOn G A≤_ at h
    have cases : A.card=0 ∨ A.card=1 ∨ A.card=2 ∨ A.card=3 := by omega
    rcases cases with c|c|c|c <;> rw [c] at h <;>
      first | (change edgesOn G A≤0 at h; omega) | (change edgesOn G A≤1 at h; omega) | (change edgesOn G A≤2 at h; omega)
  have ac : A.card=4 := by omega
  have same : (∑ _x∈A,(2:ℕ))=∑ x∈A,(mask G U x).card := by rw [sum_const,Nat.nsmul_eq_mul,ac,sum]
  exact ⟨ac,fun x xm => ((sum_eq_sum_iff_of_le lower).mp same x xm).symm⟩

/-- Four full rows see two full vertices and four repeated vertices each.
The remaining two see no full vertices and six repeated vertices each. -/
theorem four_active_rows_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (four : edgesOn G (fullRows G)=4) :
    let U := fullRows G
    let P := (uniques G)ᶜ
    let A := U.filter fun x => 0<(G.neighborFinset x∩U).card
    A.card=4 ∧ (U\A).card=2 ∧
      (∀ x∈A,(G.neighborFinset x∩U).card=2 ∧ (G.neighborFinset x∩P).card=4) ∧
      (∀ x∈U\A,(G.neighborFinset x∩U).card=0 ∧ (G.neighborFinset x∩P).card=6) := by
  classical
  intro U P A
  obtain ⟨_,_,uc,classes,_⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  obtain ⟨D,_,_,double⟩ := OneTriple85.pair_representatives G P classes
  obtain ⟨_,two,_⟩ := SixOriginalCut16.remaining_double_contacts_85 G sat order mass cap types p dp bad
  obtain ⟨_,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun v => G.neighborFinset v)).card by omega) p dp bad
  have row (x) (xu : x∈U) :
      (G.neighborFinset x∩U).card+2*(G.neighborFinset x∩D).card=6 := by
    have h := full_budget G cap sub D double x xu
    change (G.neighborFinset x∩lows G).card+(G.neighborFinset x∩U).card+2*(G.neighborFinset x∩D).card=8 at h
    rw [two x xu] at h; omega
  have even (x) (xu : x∈U) : 2 ∣ (mask G U x).card := by
    change 2 ∣ (G.neighborFinset x∩U).card; have h := row x xu; omega
  obtain ⟨ac,deg⟩ := support_four G U sat.prop four even
  change A.card=4 at ac
  have au : A⊆U := filter_subset _ _
  refine ⟨ac,by rw [card_sdiff_of_subset au,uc,ac],?_,?_⟩
  · intro x xm
    have h := row x (au xm)
    have d : (G.neighborFinset x∩U).card=2 := deg x xm
    rw [double x]; exact ⟨d,by omega⟩
  · intro x xm
    obtain ⟨xu,off⟩ := mem_sdiff.mp xm
    have z : (G.neighborFinset x∩U).card=0 := by
      by_contra nz; exact off (mem_filter.mpr ⟨xu,Nat.pos_of_ne_zero nz⟩)
    have h := row x xu; rw [double x]; exact ⟨z,by omega⟩

#print axioms four_active_rows_85
end Erdos23AdjacentNine.SixCycleSupport16
