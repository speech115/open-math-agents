import FifteenEvenRows85
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FifteenFourRows85
open ThreeSixTraces85
open TwinRegion85 (twins)
open RepeatedLayout15 (repeated)
open TripleProfileFrontier85 (tripleTypes)
open private N S from Deficit85
open private same_adj from FourCycleExcluded15
open private neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Case G)
include K

/-- For eight high singletons and unique low rows, two distinct triple
classes must be adjacent: otherwise they and the lows give nine independent vertices. -/
theorem triples_adjacent (eight : (roots G).card=8) (lowSingle : lows G⊆S G)
    {a b : V} (diff : N G a≠N G b) (ac : (twins G a).card=3) (bc : (twins G b).card=3) : G.Adj a b := by
  classical
  by_contra non
  let L := lows G
  let A := twins G a
  let B := twins G b
  have ls := (SixPairCut85.independent_parts K (EightUnique85.no_one_hit K eight) (by omega)).2
  have sep (v : V) (three : (twins G v).card=3) : Disjoint L (twins G v) := by
    apply Finset.disjoint_left.mpr; intro x xl xt
    have s := lowSingle xl
    have sub : twins G v⊆{x} := fun w wm => mem_singleton.mpr ((mem_filter.mp s).2 w
      ((mem_filter.mp wm).2.trans (mem_filter.mp xt).2.symm))
    have h := card_le_card sub; rw [card_singleton,three] at h; omega
  have dab : Disjoint A B := disjoint_left.mpr fun _ h m => diff ((mem_filter.mp h).2.symm.trans (mem_filter.mp m).2)
  have dl : Disjoint L (A∪B) := disjoint_union_right.mpr ⟨sep a ac,sep b bc⟩
  have noLow {v x y} (size : (twins G v).card=3) (xm : x∈twins G v) (yl : y∈L) : ¬G.Adj x y := fun e =>
    EightUnique85.triple_avoids_lows K eight size y yl ((same_adj G (mem_filter.mp xm).2 rfl).mp e)
  have ii : G.IsIndepSet ((L∪(A∪B) : Finset V) : Set V) := by
    intro x xm y ym ne e
    rcases mem_union.mp xm with xl|xr
    · rcases mem_union.mp ym with yl|yr
      · exact ls xl yl ne e
      · rcases mem_union.mp yr with ya|yb
        · exact noLow ac ya xl e.symm
        · exact noLow bc yb xl e.symm
    · rcases mem_union.mp ym with yl|yr
      · rcases mem_union.mp xr with xa|xb
        · exact noLow ac xa yl e
        · exact noLow bc xb yl e
      · rcases mem_union.mp xr with xa|xb <;> rcases mem_union.mp yr with ya|yb
        · exact ((same_adj G (mem_filter.mp xa).2 (mem_filter.mp ya).2).mp e).ne rfl
        · exact non ((same_adj G (mem_filter.mp xa).2 (mem_filter.mp yb).2).mp e)
        · exact non ((same_adj G (mem_filter.mp xb).2 (mem_filter.mp ya).2).mp e).symm
        · exact ((same_adj G (mem_filter.mp xb).2 (mem_filter.mp yb).2).mp e).ne rfl
  have bound := ii.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass (cap K) K.bad).le
  change (L∪(A∪B)).card≤8 at bound
  rw [card_union_of_disjoint dl,card_union_of_disjoint dab,show L.card=3 from low_count K,ac,bc] at bound
  omega

theorem exclude (fifteen : (univ.image (N G)).card=15) (four : ((repeated G).image (N G)).card=4) : False := by
  classical
  obtain ⟨sub,_,_,tt,uu⟩ := FifteenEvenRows85.fifteen_layout K fifteen
  have eight : (roots G).card=8 := by omega
  obtain ⟨A,B,C,ab,ac,bc,all⟩ := card_eq_three.mp (show (tripleTypes G).card=3 by omega)
  have rep {Y} (ym : Y∈tripleTypes G) : ∃ v,N G v=Y ∧ (twins G v).card=3 := by
    obtain ⟨jm,sz⟩ := mem_filter.mp ym
    obtain ⟨x,xp,rfl⟩ := mem_image.mp jm
    exact ⟨x,rfl,(congrArg card (FiveTripleClasses15.repeated_fibre G xp)).trans sz⟩
  obtain ⟨a,ra,ta⟩ := rep (show A∈tripleTypes G by rw [all]; simp)
  obtain ⟨b,rb,tb⟩ := rep (show B∈tripleTypes G by rw [all]; simp)
  obtain ⟨c,rc,tc⟩ := rep (show C∈tripleTypes G by rw [all]; simp)
  have x := triples_adjacent K eight sub (show N G a≠N G b by rwa [ra,rb]) ta tb
  have y := triples_adjacent K eight sub (show N G a≠N G c by rwa [ra,rc]) ta tc
  have z := triples_adjacent K eight sub (show N G b≠N G c by rwa [rb,rc]) tb tc
  exact neighbor_independent G K.sat.prop a b c ((G.mem_neighborFinset _ _).mpr x) ((G.mem_neighborFinset _ _).mpr y) z

#print axioms triples_adjacent
#print axioms exclude
end Erdos23AdjacentNine.FifteenFourRows85
