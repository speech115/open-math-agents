import AdjacentNine
import DenseNeighborhoodCut
import Residual18Bound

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
end Erdos23EdgeFrontier
