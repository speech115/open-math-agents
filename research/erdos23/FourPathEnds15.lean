import FourForkExcluded15

/-! The two middle neighbourhoods leave six singletons. Only three to
five of them can see both ends, and the value five forces the double
class to be an endpoint. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FourPathEnds15
open RepeatedLayout15 (Layout repeated fibre)
open FourShapeTable15 (Label shape)
open private N symN from Deficit85
open private same_adj from FourCycleExcluded15
open private neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private abbrev link := FourShapeTable15.edge (shape 2)

private theorem middle : ∀ i : Label,link i 1=true ∨ link i 2=true := by decide +kernel

/-- For the labelled path, the two middle neighbourhoods leave precisely
six singletons. Between three and five see both ends. If the end classes
are both triples, at most four see both ends. -/
theorem end_bounds_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ x,G.degree x≤8) (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) (M : Layout G 2) :
    let A := fun i => G.neighborFinset (M.r i)
    let R := (A 1∪A 2)ᶜ
    let X := A 0∩A 3
    R.card=6 ∧ R⊆(repeated G)ᶜ ∧ X⊆R ∧ 3≤X.card ∧ X.card≤5 ∧
      ((fibre G M.r 0).card=3 → (fibre G M.r 3).card=3 → X.card≤4) := by
  classical
  intro A R X
  let F := fibre G M.r
  have member {x i} (xm : x∈F i) (j) : x∈A j ↔ link i j=true := by
    have row := (mem_filter.mp xm).2
    exact ⟨fun h => (M.adj _ _).mp ((same_adj G row rfl).mp ((G.mem_neighborFinset _ _).mp h).symm),
      fun h => (G.mem_neighborFinset _ _).mpr (((same_adj G row rfl).mpr ((M.adj _ _).mpr h)).symm)⟩
  have count (i) : (A i).card=8 := (G.card_neighborFinset_eq_degree _).trans (M.degree i)
  have noPair {i j} (ij : link i j=true) : Disjoint (A i) (A j) := Finset.disjoint_left.mpr
    fun _ xi xj => neighbor_independent G tri _ _ _ (symN G xi) (symN G xj) ((M.adj _ _).mpr ij)
  have rc : R.card=6 := by
    change (A 1∪A 2)ᶜ.card=6
    rw [card_compl,card_union_of_disjoint (noPair (i:=1) (j:=2) rfl),count,count,order]
  have outside : R⊆(repeated G)ᶜ := by
    intro x xm; apply mem_compl.mpr
    intro xp
    obtain ⟨i,ix⟩ := M.cover x xp
    have f : x∈F i := mem_filter.mpr ⟨xp,ix⟩
    exact mem_compl.mp xm (mem_union.mpr ((middle i).imp (member f 1).mpr (member f 2).mpr))
  have sub : X⊆R := by
    intro x xm; apply mem_compl.mpr
    intro hit
    rcases mem_union.mp hit with h|h
    · exact Finset.disjoint_left.mp (noPair (i:=0) (j:=1) rfl) (mem_inter.mp xm).1 h
    · exact Finset.disjoint_left.mp (noPair (i:=3) (j:=2) rfl) (mem_inter.mp xm).2 h
  have side {i j} (ij : link i j=true) : X.card+(F i).card≤(X∪F i).card := by
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x xm xf => mem_compl.mp (outside (sub xm)) (mem_filter.mp xf).1)]
  have capacity (i j : Label) (ij : link i j=true) (all : X⊆A j) : X.card+(F i).card≤8 := by
    have inc : X∪F i⊆A j := union_subset all (fun _ xm => (member xm j).mpr ij)
    exact (side ij).trans ((card_le_card inc).trans_eq (count j))
  obtain ⟨d,_,rest⟩ := M.pair
  have mx : X.card≤5 := by
    by_cases eq : (1:Label)=d
    · have lim := capacity 2 3 rfl inter_subset_right
      have three : (F 2).card=3 := rest 2 (by subst d; decide)
      omega
    · have lim := capacity 1 0 rfl inter_subset_left
      have three : (F 1).card=3 := rest 1 eq
      omega
  refine ⟨rc,outside,sub,M.three_common G tri (Nine85.independence_in_obstruction_85 G tri order mass cap bad).le
    (by decide : (0:Label)≠3) (fun h => Bool.noConfusion (show false=true from (M.adj 0 3).mp h)),mx,?_⟩
  intro f0 f3
  change (F 0).card=3 at f0
  change (F 3).card=3 at f3
  let D := F 0∪F 3
  have dis : Disjoint (F 0) (F 3) := Finset.disjoint_left.mpr fun x a b =>
    (show (0:Label)≠3 by decide) (M.injective ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  have six : D.card=6 := by rw [show D=F 0∪F 3 from rfl,card_union_of_disjoint dis,f0,f3]
  have label {x} (dx : x∈D) : ∃ i,(i=0 ∨ i=3) ∧ x∈F i := by
    rcases mem_union.mp dx with h|h
    · exact ⟨0,Or.inl rfl,h⟩
    · exact ⟨3,Or.inr rfl,h⟩
  have ind (x) (xm : x∈D) (y) (ym : y∈D) (xy : G.Adj x y) : False := by
    obtain ⟨i,hi,ix⟩ := label xm
    obtain ⟨j,hj,jy⟩ := label ym
    have h := (M.adj i j).mp ((same_adj G (mem_filter.mp ix).2 (mem_filter.mp jy).2).mp xy)
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> contradiction
  have inc : D.biUnion (N G)⊆A 0∪A 3 := by
    intro y h
    obtain ⟨x,xm,yx⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,ix⟩ := label xm
    have m : y∈N G (M.r i) := (mem_filter.mp ix).2 ▸ yx
    rcases hi with rfl|rfl
    · exact mem_union_left _ m
    · exact mem_union_right _ m
  have many := (SixNeighbourUnion85.twelve_neighbours_85 G tri order mass cap bad D six ind).trans (card_le_card inc)
  have sum := card_union_add_card_inter (A 0) (A 3)
  change _+X.card=_ at sum
  rw [count,count] at sum
  omega

#print axioms end_bounds_85
end Erdos23AdjacentNine.FourPathEnds15
