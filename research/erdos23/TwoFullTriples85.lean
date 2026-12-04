import FullWingObstruction85
import FourteenCut85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoFullTriples85
open TwinRegion85 (twins)
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Two distinct full triple neighbourhood classes force a seventeen-loss
cut throughout the 85-edge H3 stratum, for every degree profile. -/
theorem cut {a b : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (diff : N G a≠N G b)
    (da : G.degree a=8) (db : G.degree b=8) (ta : (twins G a).card=3) (tb : (twins G b).card=3) :
    ∃ f : V → Bool,lossOn G univ f≤34 := by
  by_cases adj : G.Adj a b
  · by_contra bad
    obtain ⟨_,_,p,_,dp⟩ := FullWingObstruction85.obstruction G sat order mass cap adj da db ta tb bad
    exact bad (FourteenCut85.degree_five_cut_85 G sat order mass cap many dp)
  · exact TwoTripleCut14.nonadjacent_cut_85 G sat order mass cap diff adj da db ta tb

#print axioms cut
end Erdos23AdjacentNine.TwoFullTriples85
