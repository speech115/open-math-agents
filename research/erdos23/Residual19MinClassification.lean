import Residual19MinRestore
import Residual19NineCensus
import Residual19MinStep0
import Residual19MinStep1
namespace Erdos23Min19
open Finset SimpleGraph Erdos23Residual22
open scoped Classical

private theorem punctured_lower {W : Type*} [Fintype W] (K : SimpleGraph W) (z : W)
    (b : ℕ) (minimum : ∀ w, b+1 ≤ K.degree w) :
    let S := ({z} : Set W)ᶜ
    ∀ x : S, b ≤ (K.induce S).degree x := by
  classical
  intro S x
  let H := K.induce S
  have eq : (H.neighborFinset x).map (Function.Embedding.subtype (· ∈ S)) = (K.neighborFinset x.val).erase z := by
    rw [K.map_neighborFinset_induce]
    ext y
    simp [S,and_comm]
  have same := congrArg Finset.card eq
  rw [card_map,H.card_neighborFinset_eq_degree] at same
  have lower := minimum x.val
  change b ≤ H.degree x
  by_cases adj : K.Adj x.val z
  · rw [card_erase_of_mem ((K.mem_neighborFinset _ _).mpr adj),K.card_neighborFinset_eq_degree] at same
    omega
  · rw [erase_eq_of_notMem (by simpa using adj),K.card_neighborFinset_eq_degree] at same
    omega

theorem classify_ten {W : Type*} [Fintype W] (K : SimpleGraph W)
    (order : Fintype.card W = 10) (tri : K.CliqueFree 3) (mass : K.edgeFinset.card = 16) (minimum : ∀ w, 2 ≤ K.degree w) :
    ∃ (k : Fin 659) (e : Fin 10 ≃ W), ∀ i j : Fin 10, bitAdj (tenBits k) i j = true ↔ K.Adj (e i) (e j) := by
  classical
  have nonempty : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,small⟩ := K.exists_minimal_degree_vertex
  have least (w : W) : K.degree z ≤ K.degree w := small ▸ K.minDegree_le_degree w
  have avg := sum_le_sum (s := (univ : Finset W)) (fun w _ => least w)
  simp only [sum_const,card_univ,order,Nat.nsmul_eq_mul,K.sum_degrees_eq_twice_card_edges,mass] at avg
  have upper : K.degree z ≤ 3 := by omega
  have lower := minimum z
  let S := ({z} : Set W)ᶜ
  let H := K.induce S
  have sz : Fintype.card S = 9 := by
    dsimp only [S]
    rw [Fintype.card_compl_set,order,Fintype.card_unique]
  have ht : H.CliqueFree 3 := by
    intro c hc
    obtain ⟨a,b,d,ab,ad,bd,_⟩ := is3Clique_iff.mp hc
    exact tri _ (is3Clique_triple_iff.mpr
      (show K.Adj a.val b.val ∧ K.Adj a.val d.val ∧ K.Adj b.val d.val from ⟨ab,ad,bd⟩))
  have edges : H.edgeFinset.card = K.edgeFinset.card - K.degree z :=
    (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
  have surviving : ∀ x : S, 1 ≤ H.degree x := punctured_lower K z 1 minimum
  have lo : 13 ≤ H.edgeFinset.card := by rw [edges,mass]; omega
  have hi : H.edgeFinset.card ≤ 14 := by rw [edges,mass]; omega
  obtain ⟨t,f,model⟩ := classify_nine H sz ht lo hi surviving
  exact restore_minimum stage0 K order tri mass z least t f model (step0_checked t)

theorem classify_eleven {W : Type*} [Fintype W] (K : SimpleGraph W)
    (order : Fintype.card W = 11) (tri : K.CliqueFree 3) (mass : K.edgeFinset.card = 19) (minimum : ∀ w, 3 ≤ K.degree w) :
    ∃ (k : Fin 429) (e : Fin 11 ≃ W), ∀ i j : Fin 11, bitAdj (elevenBits k) i j = true ↔ K.Adj (e i) (e j) := by
  classical
  have nonempty : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,small⟩ := K.exists_minimal_degree_vertex
  have least (w : W) : K.degree z ≤ K.degree w := small ▸ K.minDegree_le_degree w
  have avg := sum_le_sum (s := (univ : Finset W)) (fun w _ => least w)
  simp only [sum_const,card_univ,order,Nat.nsmul_eq_mul,K.sum_degrees_eq_twice_card_edges,mass] at avg
  have upper : K.degree z ≤ 3 := by omega
  have lower := minimum z
  let S := ({z} : Set W)ᶜ
  let H := K.induce S
  have sz : Fintype.card S = 10 := by
    dsimp only [S]
    rw [Fintype.card_compl_set,order,Fintype.card_unique]
  have ht : H.CliqueFree 3 := by
    intro c hc
    obtain ⟨a,b,d,ab,ad,bd,_⟩ := is3Clique_iff.mp hc
    exact tri _ (is3Clique_triple_iff.mpr
      (show K.Adj a.val b.val ∧ K.Adj a.val d.val ∧ K.Adj b.val d.val from ⟨ab,ad,bd⟩))
  have edges : H.edgeFinset.card = K.edgeFinset.card - K.degree z :=
    (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
  have surviving : ∀ x : S, 2 ≤ H.degree x := punctured_lower K z 2 minimum
  have sixteen : H.edgeFinset.card = 16 := by rw [edges,mass]; omega
  obtain ⟨t,f,model⟩ := classify_ten H sz ht sixteen surviving
  exact restore_minimum stage1 K order tri mass z least t f model (step1_checked t)

#print axioms classify_ten
#print axioms classify_eleven
end Erdos23Min19
