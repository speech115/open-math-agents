import WingsTogether15
import SoleEdge15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoOrThree15
open TripleWing15 TwinRegion85 OuterRows15
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open private N from Deficit85
open private mask from AdjacentNine
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In the five-repeated-type obstruction the degree-five vertex has
two or three neighbours outside the two triple neighbourhoods, and
the residual six-set spans at least three edges. -/
theorem two_or_three_85 (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (five : ((repeated G).image (N G)).card=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ a b,(twins G a).card=3 ∧ (twins G b).card=3 ∧ G.Adj a b ∧ p∈outer G a b ∧
      3≤edgesOn G (outer G a b) ∧
      ((mask G (outer G a b) p).card=2 ∨ (mask G (outer G a b) p).card=3) := by
  classical
  obtain ⟨a,b,ta,tb,adj,pd,cases⟩ := SoleOuter15.residual_frontier_85 G sat order mass cap types p dp five bad
  have ht : 14≤(univ.image (N G)).card := by omega
  have full (v) (c : (twins G v).card=3) : G.degree v=8 := by
    apply full_repeat G sat order mass cap ht p dp bad
    apply mem_compl.mpr; intro single
    have sub : twins G v⊆{v} := fun y m => mem_singleton.mpr ((mem_filter.mp single).2 y (mem_filter.mp m).2)
    have := (card_le_card sub).trans_eq (card_singleton v); omega
  let K : Config G a b p := ⟨sat,cap,bad,order,mass,ht,dp,adj,full _ ta,full _ tb,ta,tb⟩
  have lo := WingsTogether15.three_edges G K
  refine ⟨a,b,ta,tb,adj,pd,lo,cases.resolve_left ?_⟩
  rintro ⟨s,_,one⟩
  have eq := SoleEdge15.single_edge G K one
  omega

#print axioms two_or_three_85
end Erdos23AdjacentNine.TwoOrThree15
