import Residual18FifteenAudit
import Residual18SixteenAudit
import Residual18NineCensus

namespace Erdos23Restore18
open Finset SimpleGraph Erdos23Residual22
open scoped Classical

theorem punctured_lower {W : Type*} [Fintype W] (K : SimpleGraph W) (z : W)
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

theorem triangle_after {W : Type*} (G : SimpleGraph W) (tri : G.CliqueFree 3) (S : Set W) :
    (G.induce S).CliqueFree 3 := by
  intro c hc
  obtain ⟨a,b,d,ab,ad,bd,_⟩ := is3Clique_iff.mp hc
  exact tri _ (is3Clique_triple_iff.mpr
    (show G.Adj a.val b.val ∧ G.Adj a.val d.val ∧ G.Adj b.val d.val from ⟨ab,ad,bd⟩))

/-- A single parametrized step keeps the nine source labels independent of
which of the two edge counts is specified. -/
def tenSource (family : TenFamily) : Erdos23Min19.Step :=
  { tenStep family with n := 9, parentCount := 485, parent := Erdos23Leaf18.nineBits }

theorem classify_ten (family : TenFamily) {W : Type*} [Fintype W] (K : SimpleGraph W)
    (order : Fintype.card W = 10) (tri : K.CliqueFree 3) (mass : K.edgeFinset.card = (tenSource family).target)
    (minimum : ∀ w, lowerDegree family ≤ K.degree w) :
    ∃ (k : Fin (tenSource family).childCount) (e : Fin 10 ≃ W), ∀ i j : Fin 10,
      bitAdj ((tenSource family).child k) i j = true ↔ K.Adj (e i) (e j) := by
  classical
  let C := tenSource family
  have spec : (C.target = 15 ∧ lowerDegree family = 2) ∨ (C.target = 16 ∧ lowerDegree family = 1) := by
    cases family <;> decide
  have size : K.edgeFinset.card = C.target := mass
  have ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,sz⟩ := K.exists_minimal_degree_vertex
  have least (w : W) : K.degree z ≤ K.degree w := sz ▸ K.minDegree_le_degree w
  have avg := sum_le_sum (s := (univ : Finset W)) (fun w _ => least w)
  simp only [sum_const,card_univ,order,Nat.nsmul_eq_mul,K.sum_degrees_eq_twice_card_edges] at avg
  have upper : K.degree z ≤ 3 := by omega
  have lower := minimum z
  let S := ({z} : Set W)ᶜ
  let H := K.induce S
  have orderH : Fintype.card S = 9 := by
    dsimp only [S]; rw [Fintype.card_compl_set,order,Fintype.card_unique]
  have edges : H.edgeFinset.card = K.edgeFinset.card - K.degree z :=
    (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
  have eligible : (H.edgeFinset.card = 12 ∧ ∀ w, 2 ≤ H.degree w) ∨
      (13 ≤ H.edgeFinset.card ∧ H.edgeFinset.card ≤ 15) := by
    by_cases twelve : H.edgeFinset.card = 12
    · have three : K.degree z = 3 := by omega
      have allThree (x : W) : 3 ≤ K.degree x := three ▸ least x
      exact Or.inl ⟨twelve,punctured_lower K z 2 allThree⟩
    · exact Or.inr ⟨by omega,by omega⟩
  obtain ⟨t,f,model⟩ := Erdos23Leaf18.classify_nine H orderH (triangle_after K tri S) eligible
  have ok : checkWindow C (lowerDegree family) 3 t = true := by
    cases family with
    | fifteen => exact fifteen_checked t
    | sixteen => exact sixteen_checked t
  exact restore_in_window C (lowerDegree family) 3 K order tri mass z least lower upper t f model ok

#print axioms classify_ten
end Erdos23Restore18
