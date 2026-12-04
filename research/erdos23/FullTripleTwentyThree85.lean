import DefectFive23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullTripleTwentyThree85
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame exterior)
open TwinRegion85 (twins)
open BalancedHoles85 (extra)
open TwentyThreeShores85 (Shores swap)
open private mask Independent neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The 23-edge exterior of a full degree-eight triple admits a cut
losing at most seventeen edges under the fourteen-neighbourhood hypothesis. -/
theorem cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (ex : edgesOn G (exterior G a)=23) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨_,s,_,t,_,_,z,L,u,v,e⟩ := BalancedResidual23.remaining G sat order mass cap a deg three ex bad
  let A := N G a
  let B := exterior G a
  let X := mask G B s
  let Y := mask G B t
  have F : Frame G A B := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have ia : Independent G A := fun i hi j hj => neighbor_independent G sat.prop a i j hi hj
  rcases v with v|v
  · rcases RowDefect23.oriented G sat.prop F L ia cap ex u v bad with ⟨p,K,D⟩|⟨p,K,D⟩
    · have := DefectFive23.at_most_thirteen G sat a F cap ex L D u v
      omega
    · have := DefectFive23.at_most_thirteen G sat a F cap ex (swap G L) D v u
      omega
  · have := TwoThreeTypes23.at_most_thirteen G sat a F cap ex L u v (by omega)
    omega

/-- In the full-triple branch, only 21 and 22 exterior edges remain. -/
theorem remaining (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    edgesOn G (exterior G a)=21 ∨ edgesOn G (exterior G a)=22 := by
  obtain ⟨lo,hi⟩ := FullTripleTwentyFour85.remaining G sat order mass cap many a deg three bad
  have ne : edgesOn G (exterior G a)≠23 := fun h => bad (cut G sat order mass cap many a deg three h)
  omega

#print axioms cut
#print axioms remaining
end Erdos23AdjacentNine.FullTripleTwentyThree85
