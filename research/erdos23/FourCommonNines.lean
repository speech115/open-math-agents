import AdjacentNine
import DenseNeighborhoodCut
import Residual18Bound

open Finset SimpleGraph
open scoped Classical

namespace Erdos23FourCommonNines

/-- A triangle-free graph on 22 vertices can be made bipartite by deleting
at most seventeen edges if four vertices share the same nine neighbors. -/
theorem cut {V : Type*} [Fintype V] (G : SimpleGraph V)
    (order : Fintype.card V=22) (ht : G.CliqueFree 3) (a : V) (da : G.degree a=9)
    (four : 4≤(univ.filter (fun b => G.neighborFinset b=G.neighborFinset a)).card) :
    ∃ c : V → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤34 := by
  classical
  by_cases sparse : G.edgeFinset.card≤89
  · exact Erdos23AdjacentNine.four_common_nines_cut G ht order sparse a da four
  by_cases cap : ∀ x, G.degree x≤9
  · exact Erdos23AdjacentNine.degree_nine_from_90 G ht order cap (by omega)
  push Not at cap
  obtain ⟨v,hv⟩ := cap
  by_cases large : 11≤G.degree v
  · exact DenseNeighborhoodCut.high_degree_eleven_22 G ht order v large
  have ten : G.degree v=10 := by omega
  let R := (G.neighborFinset v)ᶜ.erase v
  let H := G.comap (Subtype.val : R → V)
  by_cases small : H.edgeFinset.card≤17
  · exact DenseNeighborhoodCut.degree_ten_outer_ranges G ht order v ten (Or.inl small)
  by_cases big : 23≤H.edgeFinset.card
  · exact DenseNeighborhoodCut.degree_ten_residual_ge_twentythree G ht order v ten big
  exact Erdos23Restore18.degree_ten_middle G ht order v ten
    (show 18≤H.edgeFinset.card by omega) (show H.edgeFinset.card≤22 by omega)

#print axioms cut

end Erdos23FourCommonNines
