import Residual18PairBound
import Residual18ThreeBound
import Residual19Bound
import Residual20Bound
import Residual21Bound
import Residual22Bound

namespace Erdos23Restore18
open Finset SimpleGraph TriangleFreeNeighborhoodCut
open scoped Classical

/-- All triangle-free graphs of order 22 with a degree-ten root and exactly
18 edges outside its closed neighborhood have a cut losing at most 17 edges. -/
theorem degree_ten_eighteen {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 18 → ∃ c : V → Bool, loss G c ≤ 34 := by
  classical
  intro R H mass
  by_contra bad
  obtain ⟨low,two⟩ := remaining_eighteen G tri order v degree mass bad
  exact bad (Erdos23Spoke18.degree_ten_eighteen_pair G tri order v degree mass low two)

/-- The entire middle interval for a degree-ten root. -/
theorem degree_ten_middle {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    18 ≤ H.edgeFinset.card → H.edgeFinset.card ≤ 22 → ∃ c : V → Bool, loss G c ≤ 34 := by
  classical
  intro R H lo hi
  rcases (show H.edgeFinset.card = 18 ∨ H.edgeFinset.card = 19 ∨ H.edgeFinset.card = 20 ∨
      H.edgeFinset.card = 21 ∨ H.edgeFinset.card = 22 by omega) with h|h|h|h|h
  · exact degree_ten_eighteen G tri order v degree h
  · exact Erdos23Min19.degree_ten_nineteen G tri order v degree h
  · exact Erdos23Triple20.degree_ten_twenty G tri order v degree h
  · exact Erdos23Reinsert21.degree_ten_twenty_one G tri order v degree h
  · exact Erdos23Residual22Census.degree_ten_twenty_two G tri order v degree h

#print axioms degree_ten_eighteen
#print axioms degree_ten_middle
end Erdos23Restore18
