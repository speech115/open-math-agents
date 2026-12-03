import FourTypeCut15

/-! Neighbourhoods of two nonadjacent twin classes split the graph into
their union, the two classes, and the vertices adjacent to neither. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.TwinRegion85
open FiveTotals16 (edgesOn)
open private N S symN totalDeficit from Deficit85
open private same_adj from FourCycleExcluded15
open private mask neighbor_independent general_cut FiveHighParts.induced_volume from AdjacentNine
open private common_of_nonedge from ThreeSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev twins (a : V) := univ.filter fun x => N G x=N G a
noncomputable abbrev ends (a b : V) := twins G a∪twins G b
noncomputable abbrev around (a b : V) := N G a∪N G b
noncomputable abbrev shared (a b : V) := N G a∩N G b
noncomputable abbrev rest (a b : V) := (ends G a b∪around G a b)ᶜ

structure Region (a b : V) : Prop where
  classes : (ends G a b).card=(twins G a).card+(twins G b).card
  separated : Disjoint (ends G a b) (around G a b)
  clean : ∀ v∈ends G a b,N G v⊆around G a b
  no_cross : ∀ x∈shared G a b,∀ u∈around G a b,¬G.Adj x u
  row : ∀ x∈shared G a b,N G x=ends G a b∪mask G (rest G a b) x
  maximal : ∀ x∈shared G a b,∀ y∈rest G a b\mask G (rest G a b) x,∃ z∈mask G (rest G a b) x,G.Adj y z

theorem region (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (a b : V) (different : N G a≠N G b) (non : ¬G.Adj a b) : Region G a b := by
  classical
  let E := ends G a b
  let U := around G a b
  let X := shared G a b
  let D := rest G a b
  have label {v} (vm : v∈E) : N G v=N G a ∨ N G v=N G b := by
    rcases mem_union.mp vm with h|h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (mem_filter.mp h).2
  have ds : Disjoint (twins G a) (twins G b) := Finset.disjoint_left.mpr fun _ h j =>
    different ((mem_filter.mp h).2.symm.trans (mem_filter.mp j).2)
  have eu : Disjoint E U := Finset.disjoint_left.mpr (by
    intro v ve vu
    rcases label ve with va|vb <;> rcases mem_union.mp vu with h|h
    · exact ((same_adj G rfl va).mp ((G.mem_neighborFinset _ _).mp h)).ne rfl
    · exact non (((same_adj G rfl va).mp ((G.mem_neighborFinset _ _).mp h)).symm)
    · exact non ((same_adj G rfl vb).mp ((G.mem_neighborFinset _ _).mp h))
    · exact ((same_adj G rfl vb).mp ((G.mem_neighborFinset _ _).mp h)).ne rfl)
  have clean (v) (vm : v∈E) : N G v⊆U := by
    rcases label vm with h|h <;> rw [h]
    · exact subset_union_left
    · exact subset_union_right
  have no (x) (xm : x∈X) (u) (um : u∈U) : ¬G.Adj x u := by
    rcases mem_union.mp um with m|m
    · exact neighbor_independent G sat.prop a x u (mem_inter.mp xm).1 m
    · exact neighbor_independent G sat.prop b x u (mem_inter.mp xm).2 m
  have row (x) (xm : x∈X) : N G x=E∪mask G D x := by
    ext v; constructor
    · intro m
      by_cases ve : v∈E
      · exact mem_union_left _ ve
      · exact mem_union_right _ (mem_inter.mpr ⟨m,mem_compl.mpr fun h =>
          no x xm v ((mem_union.mp h).resolve_left ve) ((G.mem_neighborFinset _ _).mp m)⟩)
    · intro m
      rcases mem_union.mp m with em|dm
      · apply symN G
        rcases label em with eq|eq <;> rw [eq]
        · exact (mem_inter.mp xm).1
        · exact (mem_inter.mp xm).2
      · exact (mem_inter.mp dm).1
  refine ⟨card_union_of_disjoint ds,eu,clean,no,row,?_⟩
  intro x xm y ym
  have yd := (mem_sdiff.mp ym).1
  have off : ¬G.Adj x y := fun h => (mem_sdiff.mp ym).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,yd⟩)
  obtain ⟨z,xz,yz⟩ := common_of_nonedge G sat (p:=x) (q:=y)
    (fun eq => mem_compl.mp yd (mem_union_right _ (mem_union_left _ (mem_inter.mp (eq ▸ xm : y∈X)).1))) off
  have zm : z∈N G x := (G.mem_neighborFinset _ _).mpr xz
  rw [row x xm] at zm
  exact ⟨z,(mem_union.mp zm).resolve_left (fun em =>
    mem_compl.mp yd (mem_union_right _ (clean z em ((G.mem_neighborFinset _ _).mpr yz.symm)))),yz⟩

/-- The cut with the two classes and the residual vertices on one side
counts only residual internal edges on that side. -/
theorem cut_volume (a b : V) (H : Region G a b) :
    let D := rest G a b
    let W := ends G a b∪D
    lossOn G univ (fun x => decide (x∈W))+2*(∑ x∈W,G.degree x)=
      2*G.edgeFinset.card+4*edgesOn G D := by
  classical
  intro D W
  let E := ends G a b
  let U := around G a b
  have ed : Disjoint E D := Finset.disjoint_left.mpr fun _ em dm => mem_compl.mp dm (mem_union_left _ em)
  have wu : Disjoint W U := Finset.disjoint_left.mpr fun _ vm u =>
    (mem_union.mp vm).elim (fun em => Finset.disjoint_left.mp H.separated em u) (fun dm => mem_compl.mp dm (mem_union_right _ u))
  have cut := general_cut G W
  have volume : (∑ x∈W,(mask G W x).card)=2*edgesOn G D := by
    have none (v) (em : v∈E) : (mask G W v).card=0 :=
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y h => Finset.disjoint_left.mp wu (mem_inter.mp h).2 (H.clean v em (mem_inter.mp h).1))
    have drop (x) (dm : x∈D) : mask G W x=mask G D x := by
      ext y; constructor
      · intro h
        exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_union.mp (mem_inter.mp h).2).resolve_left fun em =>
          mem_compl.mp dm (mem_union_right _ (H.clean y em (symN G (mem_inter.mp h).1)))⟩
      · intro h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,mem_union_right _ (mem_inter.mp h).2⟩
    change (∑ x∈E∪D,(mask G W x).card)=_
    rw [sum_union ed,sum_congr rfl none,sum_const_zero,zero_add,sum_congr rfl (fun x m => congrArg card (drop x m))]
    exact FiveHighParts.induced_volume G D
  have account := sum_congr (s₁:=W) rfl (fun x _ => (card_sdiff_add_card_inter (G.neighborFinset x) W).trans (G.card_neighborFinset_eq_degree x))
  change (∑ x∈W,(((G.neighborFinset x)\W).card+(mask G W x).card))=_ at account
  rw [sum_add_distrib,volume] at account
  omega

#print axioms region
#print axioms cut_volume
end Erdos23AdjacentNine.TwinRegion85
