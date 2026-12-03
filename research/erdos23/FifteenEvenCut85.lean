import FifteenFourRows85
import FifteenSevenPairs85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FifteenEvenCut85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open TripleProfileFrontier85 (tripleTypes)
open private N S from Deficit85
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Exactly two multiplicity profiles remain at fifteen distinct neighbourhoods.
All low vertices have unique neighbourhoods in both profiles. -/
theorem remaining_profiles (K : Case G) (fifteen : (univ.image (N G)).card=15) :
    let J := (repeated G).image (N G)
    lows G⊆S G ∧ (∀ Y∈J,((repeated G).filter fun x => N G x=Y).card=2 ∨
      ((repeated G).filter fun x => N G x=Y).card=3) ∧
      ((J.card=5 ∧ (tripleTypes G).card=2 ∧ (roots G).card=7) ∨
       (J.card=6 ∧ (tripleTypes G).card=1 ∧ (roots G).card=6)) := by
  intro J
  obtain ⟨sub,lo,hi,balance,roots⟩ := FifteenEvenRows85.fifteen_layout K fifteen
  have no4 : J.card≠4 := FifteenFourRows85.exclude K fifteen
  have no7 : J.card≠7 := FifteenSevenPairs85.exclude K fifteen
  change 4≤J.card at lo
  change J.card≤7 at hi
  change J.card+(tripleTypes G).card=7 at balance
  change (ThreeSixTraces85.roots G).card+J.card=12 at roots
  exact ⟨sub,(FifteenEvenRows85.multiplicities K).1,by omega⟩

theorem cut_outside_profiles (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (degrees : ∀ x,G.degree x=6 ∨ G.degree x=8)
    (fifteen : (univ.image (N G)).card=15)
    (outside : ¬(lows G⊆S G ∧ (((repeated G).image (N G)).card=5 ∨ ((repeated G).image (N G)).card=6))) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨sub,_,h|h⟩ := remaining_profiles ⟨sat,order,mass,degrees,bad⟩ fifteen
  · exact outside ⟨sub,Or.inl h.1⟩
  · exact outside ⟨sub,Or.inr h.1⟩

#print axioms remaining_profiles
#print axioms cut_outside_profiles
end Erdos23AdjacentNine.FifteenEvenCut85
