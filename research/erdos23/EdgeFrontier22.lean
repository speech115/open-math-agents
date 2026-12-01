import AdjacentNine
import DenseNeighborhoodCut
import Residual18Bound
import PairedRows87
import FiveOverlap87
import SixHigh87

open Finset SimpleGraph TriangleFreeNeighborhoodCut
open scoped Classical

namespace Erdos23EdgeFrontier

/-- A degree of ten or more suffices for the seventeen-edge bound at any density. -/
theorem degree_at_least_ten {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22)
    (v : V) (high : 10 ≤ G.degree v) : ∃ c : V → Bool, loss G c ≤ 34 := by
  classical
  by_cases large : 11 ≤ G.degree v
  · exact DenseNeighborhoodCut.high_degree_eleven_22 G tri order v large
  have ten : G.degree v = 10 := by omega
  let R := (G.neighborFinset v)ᶜ.erase v
  let H := G.comap (Subtype.val : R → V)
  by_cases small : H.edgeFinset.card ≤ 17
  · exact DenseNeighborhoodCut.degree_ten_outside_middle G tri order v ten (Or.inl small)
  by_cases big : 23 ≤ H.edgeFinset.card
  · exact DenseNeighborhoodCut.degree_ten_residual_ge_twentythree G tri order v ten big
  exact Erdos23Restore18.degree_ten_middle G tri order v ten
    (show 18 ≤ H.edgeFinset.card by omega) (show H.edgeFinset.card ≤ 22 by omega)

/-- A maximal triangle-free graph on 22 vertices with at least 88 edges and
at least fourteen distinct open neighborhoods can be made bipartite by
deleting at most seventeen edges. The sum counts each edge twice. -/
theorem maximal_from_88 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : 88 ≤ G.edgeFinset.card)
    (types : 14 ≤ (univ.image (fun v => G.neighborFinset v)).card) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  by_cases cap : ∀ x, G.degree x ≤ 9
  · exact Erdos23AdjacentNine.maximal_types_from_88 G sat order cap mass types
  push Not at cap
  obtain ⟨v,high⟩ := cap
  exact degree_at_least_ten G sat.prop order v (by omega)

#print axioms degree_at_least_ten
#print axioms maximal_from_88
/-- For the neighborhood hypothesis of H3, 87 edges already suffice.
The upper-density result covers 88 edges and above. At exactly 87, the
remaining high-vertex counts are exhausted by the seven degree-nine cases. -/
theorem maximal_from_87 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 87≤G.edgeFinset.card)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) :
    ∃ c : V → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤34 := by
  classical
  by_cases above : 88≤G.edgeFinset.card
  · exact maximal_from_88 G sat order above types
  have e : G.edgeFinset.card=87 := by omega
  by_cases cap : ∀ x, G.degree x≤9
  · change ∃ c, Erdos23AdjacentNine.lossOn G univ c≤34
    by_contra bad
    obtain ⟨pos,le,rest⟩ := Erdos23PairedRows.nine_frontier_87 G sat order e cap types bad
    let n := (univ.filter fun x => G.degree x=9).card
    change 1≤n at pos; change n≤7 at le
    rcases (show n≤2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 by omega) with h|h|h|h|h|h
    · exact bad (Erdos23AdjacentNine.one_two_nines_87 G sat order e cap pos h)
    · exact bad (Erdos23AdjacentNine.three_nines_87 G sat order e cap h)
    · exact bad (Erdos23AdjacentNine.four_nines_87 G sat order e cap h)
    · exact bad (Erdos23FiveOverlap.five_nines_cut_87 G sat.prop order e cap h)
    · exact bad (Erdos23SixHigh.six_nines_cut_87 G sat.prop order e cap h)
    · exact bad (Erdos23AdjacentNine.seven_nines_cut_87 G sat.prop order e cap h)
  · push Not at cap
    obtain ⟨x,dx⟩ := cap
    exact degree_at_least_ten G sat.prop order x (by omega)

#print axioms maximal_from_87

end Erdos23EdgeFrontier
