import FullRowsCuts15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourteenTripleRows85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open TripleProfileFrontier85 (tripleTypes)
open private N S from Deficit85
open private mask neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Case G)
include K

/-- Among four or more triple rows, at least two would have to meet the
lows. A seven-root profile has room for only one such row. -/
theorem at_most_three (seven : (roots G).card=7) (low : lows G⊆S G) : (tripleTypes G).card≤3 := by
  classical
  let J := tripleTypes G
  let L := lows G
  let A := J.filter fun Y => (Y∩L).Nonempty
  let T := J\A
  have budget := SixPairCut85.low_volume K
  rw [SevenUnique85.no_one_hit K seven,card_empty,seven] at budget
  have small : (copies G).card≤4 := by omega
  have rep {Y} (ym : Y∈J) : ∃ a∈repeated G,N G a=Y ∧ (twins G a).card=3 := by
    obtain ⟨jm,n⟩ := mem_filter.mp ym
    obtain ⟨a,ap,rfl⟩ := mem_image.mp jm
    exact ⟨a,ap,rfl,(congrArg card (FiveTripleClasses15.repeated_fibre G ap)).trans n⟩
  let F := fun (Y : Finset V) => (repeated G).filter fun x => N G x=Y
  have witness {Y} (ym : Y∈A) : F Y⊆copies G := by
    intro v vm
    obtain ⟨vp,row⟩ := mem_filter.mp vm
    refine mem_filter.mpr ⟨mem_compl.mpr (fun m => (mem_union.mp m).elim (mem_compl.mp vp)
      (fun vl => mem_compl.mp vp (low vl))),?_⟩
    change (N G v∩L).Nonempty
    rw [row]; exact (mem_filter.mp ym).2
  have active : A.card≤1 := by
    apply Finset.card_le_one.mpr
    intro X hx Y hy
    by_contra ne
    have dis : Disjoint (F X) (F Y) := disjoint_left.mpr fun _ m n =>
      ne ((mem_filter.mp m).2.symm.trans (mem_filter.mp n).2)
    have sum := card_le_card (union_subset (witness hx) (witness hy))
    change (F X∪F Y).card≤(copies G).card at sum
    rw [card_union_of_disjoint dis,show (F X).card=3 from (mem_filter.mp (mem_filter.mp hx).1).2,
      show (F Y).card=3 from (mem_filter.mp (mem_filter.mp hy).1).2] at sum
    omega
  have quiet {Y} (yt : Y∈T) : ¬(Y∩L).Nonempty :=
    fun h => (mem_sdiff.mp yt).2 (mem_filter.mpr ⟨(mem_sdiff.mp yt).1,h⟩)
  have ls := (SevenUnique85.independent_parts K seven).2
  have edge {a b} (am : N G a∈T) (bm : N G b∈T) (ne : N G a≠N G b)
      (ta : (twins G a).card=3) (tb : (twins G b).card=3) : G.Adj a b := by
    by_contra off
    rcases FifteenTwoTriples85.nonadjacent_triples_touch K low ls ne ta tb off with ha|hb
    · exact quiet am (card_pos.mp ha)
    · exact quiet bm (card_pos.mp hb)
  have few : T.card≤2 := by
    by_contra! many
    obtain ⟨D,sub,n⟩ := exists_subset_card_eq (show 3≤T.card by omega)
    obtain ⟨X,Y,Z,xy,xz,yz,eq⟩ := card_eq_three.mp n
    have xt := sub (show X∈D by rw [eq]; simp)
    have yt := sub (show Y∈D by rw [eq]; simp)
    have zt := sub (show Z∈D by rw [eq]; simp)
    obtain ⟨a,_,ra,ta⟩ := rep (mem_sdiff.mp xt).1
    obtain ⟨b,_,rb,tb⟩ := rep (mem_sdiff.mp yt).1
    obtain ⟨c,_,rc,tc⟩ := rep (mem_sdiff.mp zt).1
    have ab := edge (ra ▸ xt) (rb ▸ yt) (show N G a≠N G b by rwa [ra,rb]) ta tb
    have ac := edge (ra ▸ xt) (rc ▸ zt) (show N G a≠N G c by rwa [ra,rc]) ta tc
    have bc := edge (rb ▸ yt) (rc ▸ zt) (show N G b≠N G c by rwa [rb,rc]) tb tc
    exact neighbor_independent G K.sat.prop a b c ((G.mem_neighborFinset _ _).mpr ab) ((G.mem_neighborFinset _ _).mpr ac) bc
  have sub : A⊆J := filter_subset _ _
  have count : T.card=J.card-A.card := card_sdiff_of_subset sub
  change J.card≤3
  omega

theorem counts (fourteen : (univ.image (N G)).card=14) :
    let k := ((repeated G).image (N G)).card
    let t := (tripleTypes G).card
    (S G).card+k=14 ∧ k+t=8 ∧ 5≤k ∧ k≤8 := by
  intro k t
  obtain ⟨_,types,weight⟩ := FifteenEvenRows85.multiplicities K
  change (S G).card+k=_ at types
  rw [fourteen] at types
  have p := card_compl_add_card (S G)
  change (repeated G).card+(S G).card=Fintype.card V at p
  rw [K.order] at p
  change (repeated G).card=2*k+t at weight
  have le : t≤k := card_le_card (filter_subset _ _)
  have off : k≠4 := by
    intro h
    have sub := FifteenEvenRows85.lows_single_of_eight K (by omega)
    have n := card_sdiff_of_subset sub
    change (roots G).card=(S G).card-(lows G).card at n
    rw [low_count K] at n
    have x : t≤3 := at_most_three K (by omega) sub
    omega
  exact ⟨types,by omega,by omega,by omega⟩

#print axioms at_most_three
#print axioms counts
end Erdos23AdjacentNine.FourteenTripleRows85
