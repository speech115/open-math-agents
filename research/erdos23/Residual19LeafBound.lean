import Residual19LeafReinsertion
import Residual19SpokeBound

namespace Erdos23Leaf19
open Finset SimpleGraph TriangleFreeNeighborhoodCut
open scoped Classical

/-- At 19 edges, any residual vertex of degree at most two suffices for the
full graph to have a cut losing at most 17 undirected edges. -/
theorem degree_ten_nineteen_low {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 19 → (∃ z, H.degree z ≤ 2) →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro R H mass small
  by_contra bad
  obtain ⟨low,adjacent⟩ := Erdos23Pair19.remaining_nineteen G tri order v degree mass bad
  obtain ⟨z,dz⟩ := small
  have two : H.degree z = 2 := le_antisymm dz (low z)
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have triangle : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
    exact tri _ (is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨t,y,e,ok,model⟩ := adjacent_model H sz triangle mass low z two (adjacent z two)
  exact bad (cut_of_certificate G tri v (pair t y) (cuts t y) (charge t y) 10 17 degree
    (pair_certificate t y ok) e model)

theorem remaining_nineteen {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 19 → (¬ ∃ c, loss G c ≤ 34) → ∀ z, 3 ≤ H.degree z := by
  classical
  intro R H mass bad z
  by_contra! small
  have le : H.degree z ≤ 2 := by omega
  exact bad (degree_ten_nineteen_low G tri order v degree mass ⟨z,le⟩)

#print axioms degree_ten_nineteen_low
#print axioms remaining_nineteen
end Erdos23Leaf19
