import Residual18TenCensus
import Residual18ThreeAudit
import Residual18ThreeCuts
import Residual18LeafBound

namespace Erdos23Restore18
open Finset SimpleGraph TriangleFreeNeighborhoodCut Erdos23Residual22
open scoped Classical

/-- Deleting a degree-three vertex leaves a classified 15-edge core.
The audited independent triples give all minimum-three extensions. -/
theorem classify_three {W : Type*} [Fintype W] (K : SimpleGraph W)
    (order : Fintype.card W = 11) (tri : K.CliqueFree 3) (mass : K.edgeFinset.card = 18)
    (minimum : ∀ w, 3 ≤ K.degree w) :
    ∃ (k : Fin 176) (e : Fin 11 ≃ W), ∀ i j : Fin 11, threeAdj k i j = true ↔ K.Adj (e i) (e j) := by
  classical
  have ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,small⟩ := K.exists_minimal_degree_vertex
  have least (w : W) : K.degree z ≤ K.degree w := small ▸ K.minDegree_le_degree w
  have avg := sum_le_sum (s := (univ : Finset W)) (fun w _ => least w)
  simp only [sum_const,card_univ,order,Nat.nsmul_eq_mul,K.sum_degrees_eq_twice_card_edges,mass] at avg
  have low := minimum z
  have dz : K.degree z = 3 := by omega
  let S := ({z} : Set W)ᶜ
  let H := K.induce S
  have ten : Fintype.card S = 10 := by
    dsimp only [S]; rw [Fintype.card_compl_set,order,Fintype.card_unique]
  have edges : H.edgeFinset.card = K.edgeFinset.card - K.degree z :=
    (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
  have m : H.edgeFinset.card = 15 := by rw [edges,mass,dz]
  have viable : ∀ x : S, 2 ≤ H.degree x := punctured_lower K z 2 minimum
  obtain ⟨t,f,model⟩ := classify_ten .fifteen H ten (triangle_after K tri S) m viable
  exact Erdos23Min19.restore_minimum threeStep K order tri mass z least t f model (three_checked t)

/-- A degree-ten root has a cut losing at most 17 undirected edges if its
eleven-vertex residual has 18 edges and minimum degree at least three. -/
theorem degree_ten_eighteen_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 18 → (∀ z, 3 ≤ H.degree z) → ∃ c : V → Bool, loss G c ≤ 34 := by
  classical
  intro R H mass minimum
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have ht : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
    exact tri _ (is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨k,e,model⟩ := classify_three H sz ht mass minimum
  exact cut_of_certificate G tri v (threeAdj k) (cuts k) (charge k) 10 17 degree (three_cuts k) e model

theorem remaining_eighteen {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 18 → (¬ ∃ c, loss G c ≤ 34) →
      (∀ z, 2 ≤ H.degree z) ∧ ∃ z, H.degree z = 2 := by
  classical
  intro R H mass bad
  have low := Erdos23Leaf18.remaining_eighteen G tri order v degree mass bad
  refine ⟨low,?_⟩
  by_contra! none
  have three (z : R) : 3 ≤ H.degree z := by
    have ge : 2 ≤ H.degree z := low z
    have ne : H.degree z ≠ 2 := none z
    omega
  exact bad (degree_ten_eighteen_three G tri order v degree mass three)

#print axioms classify_three
#print axioms degree_ten_eighteen_three
#print axioms remaining_eighteen
end Erdos23Restore18
