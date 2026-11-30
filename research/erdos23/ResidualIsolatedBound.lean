import ResidualIsolatedClassification
import ResidualIsolatedCuts

/-! If the residual contains an isolated vertex and has 18 to 22 edges, the
host has a cut losing at most 16 undirected edges (32 ordered pairs). -/
namespace Erdos23Isolated
open TriangleFreeNeighborhoodCut Finset
open scoped Classical

theorem degree_ten_isolated {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    18 ≤ H.edgeFinset.card → H.edgeFinset.card ≤ 22 → (∃ z, H.degree z = 0) →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 32 := by
  classical
  intro R H lo hi isolated
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have ht : H.CliqueFree 3 := by
    intro t h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp h
    exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨z,dz⟩ := isolated
  obtain ⟨t,f,model⟩ := classify_isolated H sz ht lo hi z dz
  obtain ⟨ok,le⟩ := certified t
  obtain ⟨c,good⟩ := cut_of_certificate G tri v (isoAdj t) (cuts t) (charge t) 10 (budget t)
    degree ok f model
  exact ⟨c,good.trans (Nat.mul_le_mul_left 2 le)⟩

#print axioms degree_ten_isolated
end Erdos23Isolated
