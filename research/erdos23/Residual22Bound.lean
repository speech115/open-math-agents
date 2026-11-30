import Residual22Census
import Residual22CutAudit
import RegularResidual22Bound

/-!
For a degree-ten root, an eleven-vertex residual with exactly 22 edges
always admits an extension to a cut losing at most 17 undirected edges.
The cut cost in the public statement counts the two orientations separately.
-/
namespace Erdos23Residual22Census
open TriangleFreeNeighborhoodCut Finset
open scoped Classical

theorem degree_ten_twenty_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 22 →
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
  by_cases small : ∃ x, H.degree x ≤ 3
  · obtain ⟨k,f,model⟩ := classify_small_degree H sz ht edges small
    exact cut_of_certificate G tri v (childAdj k) (cuts k) (charge k) 10 17 degree (all_cuts22 k) f model
  · have lower (x : R) : 4 ≤ H.degree x := by
      have excluded : ¬ H.degree x ≤ 3 := fun h => small ⟨x,h⟩
      omega
    obtain ⟨c,good⟩ := Erdos23Regular22.degree_ten_regular G tri order v degree edges lower
    exact ⟨c,good.trans (by decide : 30 ≤ 34)⟩

#print axioms degree_ten_twenty_two
end Erdos23Residual22Census
