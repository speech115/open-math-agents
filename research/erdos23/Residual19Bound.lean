import Residual19MinClassification
import Residual19MinCuts
import Residual19LeafBound

namespace Erdos23Min19
open Finset SimpleGraph TriangleFreeNeighborhoodCut
open scoped Classical

/-- A triangle-free graph on 22 vertices admits a cut losing at most 17
undirected edges when the eleven vertices outside the closed neighborhood
of a degree-ten vertex span 19 edges. -/
theorem degree_ten_nineteen {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 19 →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro R H mass
  by_contra bad
  have minimum := Erdos23Leaf19.remaining_nineteen G tri order v degree mass bad
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have ht : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
    exact tri _ (is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨k,e,model⟩ := classify_eleven H sz ht mass minimum
  exact bad (cut_of_certificate G tri v (terminalAdj k) (cuts k) (charge k) 10 17 degree (terminal_cuts k) e model)

#print axioms degree_ten_nineteen
end Erdos23Min19
