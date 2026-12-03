import FifteenStar85
import SmallerProfiles85

/-! Degree constraints in the graph on four repeated neighbourhood classes. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourRepeatGraph15
open private N S symN from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For fifteen distinct rows and four repeated types, a repeated vertex
adjacent to three repeated types gives a colouring with the target loss. -/
theorem three_neighbours_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5) :
    let P := (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ
    (P.image (fun x => G.neighborFinset x)).card=4 → ∀ c∈P,
    3≤((G.neighborFinset c∩P).image fun x => G.neighborFinset x).card →
      ∃ col : V → Bool,lossOn G univ col≤34 := by
  classical
  intro P four c cp three
  by_contra bad
  let W := N G c
  let J := P.image (N G)
  let K := (W∩P).image (N G)
  let D := P.filter fun x => N G x=W
  change 3≤K.card at three
  change J.card=4 at four
  have ht := types.ge.trans' (by decide : 14≤15)
  obtain ⟨_,h⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap ht p dp bad
  change ((_ = 15 ∧ _ ∧ _ ∧ P.card=J.card+7 ∧ _) ∨ (_ = 14 ∧ _)) at h
  have pc : P.card=11 := by
    rcases h with h|h
    · omega
    · have contra := h.1; omega
  have wj : W∈J := mem_image_of_mem _ cp
  have sub : K⊆J.erase W := by
    intro j jm
    obtain ⟨v,vm,rfl⟩ := mem_image.mp jm
    obtain ⟨vw,vp⟩ := mem_inter.mp vm
    refine mem_erase.mpr ⟨?_,mem_image_of_mem _ vp⟩
    intro e
    have self : v∈N G v := e.symm ▸ vw
    exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp self)
  have eq : K=J.erase W := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem wj,four]; omega)
  have covered : P\D⊆W := by
    intro x xm
    obtain ⟨xp,xd⟩ := mem_sdiff.mp xm
    have ne : N G x≠W := fun e => xd (mem_filter.mpr ⟨xp,e⟩)
    have jm : N G x∈K := eq.symm ▸ mem_erase.mpr ⟨ne,mem_image_of_mem _ xp⟩
    obtain ⟨y,ym,yx⟩ := mem_image.mp jm
    exact symN G (yx ▸ symN G (mem_inter.mp ym).1 : c∈N G x)
  have size := RowBound85.twin_cap_85 G sat.prop order mass cap bad c D (fun x xm => (mem_filter.mp xm).2)
  have count : (P\D).card=P.card-D.card := card_sdiff_of_subset (filter_subset _ _)
  have deg : W.card=G.degree c := G.card_neighborFinset_eq_degree c
  have lim := cap c
  have large := card_le_card covered
  have d : G.degree c=8 := by omega
  have whole : P\D=W := eq_of_subset_of_card_le covered (by omega)
  have idx : W∩P=W := inter_eq_left.mpr (whole ▸ (sdiff_subset : P\D⊆P))
  have few : (W.image (N G)).card≤3 := by
    change ((W∩P).image (N G))=J.erase W at eq
    rw [idx] at eq
    rw [eq,card_erase_of_mem wj,four]
  have family : D⊆univ.filter fun x => N G x=W := fun x xm => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp xm).2⟩
  apply bad (FifteenStar85.three_leaf_types_cut_85 G sat order mass cap ht p dp c d _ few)
  have f := card_le_card family
  change 3≤(univ.filter fun x => N G x=W).card
  omega

#print axioms three_neighbours_cut_85
end Erdos23AdjacentNine.FourRepeatGraph15
