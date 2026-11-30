import Residual21Classification
import Residual21CutAudit

/-!
For a degree-ten root, an eleven-vertex residual with exactly 21 edges
always admits an extension to a cut losing at most 17 undirected edges.
The cut cost in the public statement counts the two orientations separately.
-/
namespace Erdos23Reinsert21
open TriangleFreeNeighborhoodCut Finset
open scoped Classical

theorem degree_ten_twenty_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 21 →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro R H edges
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have ht : H.CliqueFree 3 := by
    intro t h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp h
    exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨k,f,model⟩ := classify_residual H sz ht edges
  exact cut_of_certificate G tri v (childAdj k) (cuts k) (charge k) 10 17 degree (all_cuts k) f model

#print axioms degree_ten_twenty_one
end Erdos23Reinsert21
