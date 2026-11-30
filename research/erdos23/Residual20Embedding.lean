import Residual21Classification
import ResidualEdgeCompletion

/-! Delete a minimum-degree vertex from a 20-edge residual. The ten remaining
vertices occur as an induced subgraph in the complete 21-edge classification. -/
namespace Erdos23Residual20
open Finset SimpleGraph
open scoped Classical

noncomputable local instance (priority := 2000) {W : Type*} (K : SimpleGraph W) :
    DecidableRel K.Adj := fun _ _ => Classical.propDecidable _
variable {V : Type*} [Fintype V]

theorem parent_embedding (G : SimpleGraph V) (order : Fintype.card V = 10)
    (tri : G.CliqueFree 3) (lo : 17 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 20) :
    ∃ (k : Fin 1571) (f : V ↪ Fin 11), ∀ x y,
      Erdos23Reinsert21.childAdj k (f x) (f y) = true ↔ G.Adj x y := by
  classical
  obtain ⟨K,ht,m,old⟩ := Erdos23ResidualCompletion.extend_ten G order tri 21
    (by omega) (by omega) (by omega)
  have sz : Fintype.card (Option V) = 11 := by simp [order]
  obtain ⟨k,e,rel⟩ := Erdos23Reinsert21.classify_residual K sz ht m
  refine ⟨k,Function.Embedding.some.trans e.symm.toEmbedding,fun x y => ?_⟩
  simpa using (rel (e.symm (some x)) (e.symm (some y))).trans (by simpa using old x y)

/-- All but one label of the 21-edge model are used, and the deleted vertex
has at most three neighbors to put back. -/
theorem twenty_delete_minimum (G : SimpleGraph V) (order : Fintype.card V = 11)
    (tri : G.CliqueFree 3) (count : G.edgeFinset.card = 20) :
    ∃ z : V, (∀ x, G.degree z ≤ G.degree x) ∧ G.degree z ≤ 3 ∧
      ∃ (k : Fin 1571) (f : ↥(({z} : Set V)ᶜ : Set V) ↪ Fin 11) (hole : Fin 11),
        (∀ i, i ≠ hole ↔ ∃ x, f x = i) ∧
        ∀ x y, Erdos23Reinsert21.childAdj k (f x) (f y) = true ↔ G.Adj x.val y.val := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,least⟩ := G.exists_minimal_degree_vertex
  have small (x) : G.degree z ≤ G.degree x := least ▸ G.minDegree_le_degree x
  have avg := sum_le_sum (s := (univ : Finset V)) (fun x _ => small x)
  simp [G.sum_degrees_eq_twice_card_edges,order,count] at avg
  have dz : G.degree z ≤ 3 := by omega
  let S := ({z} : Set V)ᶜ
  let H := G.induce S
  have sz : Fintype.card S = 10 := by
    dsimp only [S]
    rw [Fintype.card_compl_set,order,Fintype.card_unique]
  have ht : H.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact tri _ (is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  have m : H.edgeFinset.card = G.edgeFinset.card - G.degree z :=
    (G.card_edgeFinset_induce_compl_singleton z).trans (G.card_edgeFinset_deleteIncidenceSet z)
  obtain ⟨k,f,model⟩ := parent_embedding H sz ht (by omega) (by omega)
  let used := (univ : Finset S).map f
  have sz' : used.card = 10 := by simp [used,sz]
  have one : (usedᶜ).card = 1 := by rw [card_compl,sz']; decide
  obtain ⟨hole,eq⟩ := card_eq_one.mp one
  refine ⟨z,small,dz,k,f,hole,fun i => ?_,model⟩
  have h := Finset.ext_iff.mp eq i
  simp only [mem_compl,mem_singleton] at h
  have h' : i ∈ used ↔ i ≠ hole := by simpa only [not_not] using not_congr h
  rw [← h']
  simp only [used,mem_map,mem_univ,true_and]
  rfl

#print axioms parent_embedding
#print axioms twenty_delete_minimum
end Erdos23Residual20
