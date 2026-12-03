import PathResidual15

/-! A full singleton next to an endpoint has the degree-five vertex as its
only deficient neighbour. Its replacement would give a repeated row meeting
exactly one of the three common endpoint neighbours. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourTypeCut15
open RepeatedLayout15 (Layout repeated fibre)
open PathResidual15 (ends neighbours common rest)
open private N S symN from Deficit85
open private mask from AdjacentNine
open private exchange from TriplePairs18
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At fifteen open neighbourhoods, every graph with four repeated classes has a
colouring with at most seventeen monochromatic edges. -/
theorem four_type_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5)
    (four : ((repeated G).image (fun x => G.neighborFinset x)).card=4) :
    ∃ col : V → Bool,lossOn G univ col≤34 := by
  classical
  by_contra bad
  obtain ⟨M⟩ := FourForkExcluded15.path_only_85 G sat order mass cap types p dp bad four
  let E := ends G M
  let U := neighbours G M
  let X := common G M
  let D := rest G M
  let P := repeated G
  let L := univ.filter fun x => G.degree x<8
  have ht : 14≤(univ.image (fun x => G.neighborFinset x)).card := by omega
  obtain ⟨xc,ec,seven⟩ := PathResidual15.three_sevens G sat order mass cap bad M
  change X.card=3 at xc
  change E.card=5 at ec
  obtain ⟨_,eu,cov,uc,_,no,row⟩ := PathResidual15.parts G sat.prop M
  change U.card+X.card=16 at uc
  have lc : L.card=4 := (ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad).1
  have pl : p∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have px : p∉X := fun m => by have := seven p m; omega
  have xl : X⊆L := fun x m => mem_filter.mpr ⟨mem_univ _,by have := seven x m; omega⟩
  have all : insert p X=L := eq_of_subset_of_card_le (insert_subset pl xl)
    (by rw [card_insert_of_notMem px,xc,lc])
  have ep : E⊆P := union_subset (filter_subset _ _) (filter_subset _ _)
  have pc : P.card=11 := by
    have h := card_compl_add_card P
    have sc : Pᶜ.card=11 := M.singles
    omega
  have six : (P\E).card=6 := by rw [card_sdiff_of_subset ep,pc,ec]
  have pick : ¬U⊆(P\E)∪L := by
    intro sub
    have h := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨x,xu,off⟩ := not_subset.mp pick
  have full : G.degree x=8 := by
    have high := cap x
    by_contra ne
    exact off (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  have sx : x∈S G := by
    by_contra ns
    have xp : x∈P := mem_compl.mpr ns
    exact off (mem_union_left _ (mem_sdiff.mpr ⟨xp,fun xe => Finset.disjoint_left.mp eu xe xu⟩))
  have single := (mem_filter.mp sx).2
  have only (v) (vm : v∈mask G L x) : v=p := by
    rcases mem_insert.mp (all.symm ▸ (mem_inter.mp vm).2 : v∈insert p X) with eq|vx
    · exact eq
    · exact (no v vx x xu (((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1).symm)).elim
  have hit := (TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp x full single bad).1
  have filt : (N G x).filter (fun i => G.degree i<8)=mask G L x := by ext i; simp [L,mask]
  rw [filt] at hit
  have singleton : mask G L x={p} := eq_of_subset_of_card_le (fun v vm => mem_singleton.mpr (only v vm))
    (by rw [card_singleton]; exact hit)
  have one := (congrArg card singleton).trans (card_singleton p)
  obtain ⟨i,_,z,zl,iz,sole,T,tc,tp,exchangeRow⟩ := exchange G sat order mass cap
    (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1 bad L rfl x full single one
  have ip : i=p := singleton_inj.mp (sole.symm.trans singleton)
  have zx : z∈X := (mem_insert.mp (all.symm ▸ zl : z∈insert p X)).resolve_left
    (fun zp => iz.ne (ip.trans zp.symm))
  obtain ⟨v,vm⟩ := card_pos.mp (show 0<T.card by omega)
  have vl := (exchangeRow v vm).1
  have zv := (mem_inter.mp (vl.symm ▸ mem_singleton_self z : z∈mask G L v)).1
  have ve : v∈E := (mem_union.mp (row z zx ▸ symN G zv : v∈E∪mask G D z)).resolve_right
    (fun dm => mem_compl.mp (mem_inter.mp dm).2 (cov (tp vm)))
  have sub : X⊆{z} := by
    intro t tx
    have vt : v∈N G t := (row t tx).symm ▸ (mem_union_left (mask G D t) ve)
    exact vl ▸ (mem_inter.mpr ⟨symN G vt,xl tx⟩ : t∈mask G L v)
  have oneX := (card_le_card sub).trans_eq (card_singleton z)
  omega

/-- Any remaining fifteen-type obstruction has five to seven repeated types. -/
theorem remaining_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) :
    let J := (repeated G).image (fun x => G.neighborFinset x)
    5≤J.card ∧ J.card≤7 := by
  intro J
  obtain ⟨_,h|h⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap
    (show 14≤(univ.image (fun x => G.neighborFinset x)).card by omega) p dp bad
  · have lo : 4≤J.card := h.2.1
    have ne : J.card≠4 := fun eq => bad (four_type_cut_85 G sat order mass cap types p dp eq)
    exact ⟨by omega,h.2.2.1⟩
  · have n := h.1
    change (univ.image (fun x => G.neighborFinset x)).card=14 at n
    omega

#print axioms four_type_cut_85
#print axioms remaining_85
end Erdos23AdjacentNine.FourTypeCut15
