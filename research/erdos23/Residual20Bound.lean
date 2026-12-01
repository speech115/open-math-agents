import ResidualTripleParents
import ResidualTripleReinsertion
import ResidualTripleCuts
import ResidualPairBound

namespace Erdos23Triple20
open Finset TriangleFreeNeighborhoodCut SimpleGraph
open scoped Classical

/-- All eleven-vertex triangle-free graphs with 20 edges and minimum degree
at least three occur in the terminal table. -/
theorem classify_three {W : Type*} [Fintype W] (K : SimpleGraph W) (sz : Fintype.card W = 11)
    (tri : K.CliqueFree 3) (edges : K.edgeFinset.card = 20) (minimum : ∀ w, 3 ≤ K.degree w) :
    ∃ (k : Fin 533) (e : Fin 11 ≃ W), ∀ i j, childAdj k i j = true ↔ K.Adj (e i) (e j) := by
  classical
  have four := (Erdos23DegreeTwo.degree_profile K tri sz edges minimum).2
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 4) four)
  have dz := (mem_filter.mp hz).2
  let S := ({z} : Set W)ᶜ
  let H := K.induce S
  obtain ⟨orderH,massH,low⟩ := Erdos23DegreeTwo.puncture_three K sz edges minimum z dz
  have ht : H.CliqueFree 3 := by
    intro t h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      (show K.Adj a.val b.val ∧ K.Adj a.val c.val ∧ K.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨t,f,model⟩ := classify_core H orderH ht massH (fun x => (low x).1)
  exact restore_triple K sz tri edges minimum z dz t f model

/-- Removing at most 17 undirected edges suffices if the eleven vertices
outside the closed neighborhood of a degree-ten vertex span exactly 20 edges. -/
theorem degree_ten_twenty {V : Type*} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 20 →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro R H edges
  by_contra bad
  have low := (Erdos23DegreeTwo.twenty_counterexample G tri order v degree edges bad).1
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have ht : H.CliqueFree 3 := by
    intro t h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp h
    exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨k,e,model⟩ := classify_three H sz ht edges low
  exact bad (cut_of_certificate G tri v (childAdj k) (cuts k) (charge k) 10 17 degree (all_cuts k) e model)

#print axioms classify_three
#print axioms degree_ten_twenty
end Erdos23Triple20
