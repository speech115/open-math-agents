import Residual18NineCensus
namespace Erdos23Leaf18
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

private theorem triangle_after {W : Type*} (G : SimpleGraph W) (tri : G.CliqueFree 3) (S : Set W) :
    (G.induce S).CliqueFree 3 := by
  intro c hc
  obtain ⟨a,b,d,ab,ad,bd,_⟩ := is3Clique_iff.mp hc
  exact tri _ (is3Clique_triple_iff.mpr
    (show G.Adj a.val b.val ∧ G.Adj a.val d.val ∧ G.Adj b.val d.val from ⟨ab,ad,bd⟩))

/-- Delete two successive minimum-degree vertices from an eleven-vertex
18-edge triangle-free graph of minimum degree at least two. The remaining
induced graph has an explicitly classified nine-vertex adjacency model. -/
theorem two_deletions {W : Type*} [Fintype W] (G : SimpleGraph W) (order : Fintype.card W = 11)
    (tri : G.CliqueFree 3) (mass : G.edgeFinset.card = 18) (minimum : ∀ x, 2 ≤ G.degree x) :
    ∃ z : W, (∀ x, G.degree z ≤ G.degree x) ∧ (2 ≤ G.degree z ∧ G.degree z ≤ 3) ∧
    let S := ({z} : Set W)ᶜ
    let H := G.induce S
    ∃ w : S, (∀ x, H.degree w ≤ H.degree x) ∧ (1 ≤ H.degree w ∧ H.degree w ≤ 3) ∧
    let T := ({w} : Set S)ᶜ
    ∃ (t : Fin 485) (e : Fin 9 ≃ T), ∀ i j : Fin 9,
      bitAdj (nineBits t) i j = true ↔ (H.induce T).Adj (e i) (e j) := by
  classical
  have ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,small⟩ := G.exists_minimal_degree_vertex
  have least (x : W) : G.degree z ≤ G.degree x := small ▸ G.minDegree_le_degree x
  have avg := sum_le_sum (s := (univ : Finset W)) (fun x _ => least x)
  simp only [sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at avg
  have dz := minimum z
  have dz' : G.degree z ≤ 3 := by omega
  refine ⟨z,least,⟨dz,dz'⟩,?_⟩
  let S := ({z} : Set W)ᶜ
  let H := G.induce S
  have ten : Fintype.card S = 10 := by
    dsimp only [S]; rw [Fintype.card_compl_set,order,Fintype.card_unique]
  have edges : H.edgeFinset.card = G.edgeFinset.card - G.degree z :=
    (G.card_edgeFinset_induce_compl_singleton z).trans (G.card_edgeFinset_deleteIncidenceSet z)
  have pos : ∀ x : S, 1 ≤ H.degree x := punctured_lower G z 1 minimum
  have neS : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w,sw⟩ := H.exists_minimal_degree_vertex
  have leastW (x : S) : H.degree w ≤ H.degree x := sw ▸ H.minDegree_le_degree x
  have avgW := sum_le_sum (s := (univ : Finset S)) (fun x _ => leastW x)
  simp only [sum_const,card_univ,ten,Nat.nsmul_eq_mul,H.sum_degrees_eq_twice_card_edges] at avgW
  have dw := pos w
  have dw' : H.degree w ≤ 3 := by omega
  refine ⟨w,leastW,⟨dw,dw'⟩,?_⟩
  let T := ({w} : Set S)ᶜ
  let J := H.induce T
  have nine : Fintype.card T = 9 := by
    dsimp only [T]; rw [Fintype.card_compl_set,ten,Fintype.card_unique]
  have count : J.edgeFinset.card = H.edgeFinset.card - H.degree w :=
    (H.card_edgeFinset_induce_compl_singleton w).trans (H.card_edgeFinset_deleteIncidenceSet w)
  have ht := triangle_after G tri S
  have jt := triangle_after H ht T
  by_cases h : J.edgeFinset.card = 12
  · have three : H.degree w = 3 := by omega
    have allThree (x : S) : 3 ≤ H.degree x := three ▸ leastW x
    have low (x : T) : 2 ≤ J.degree x := by
      convert! punctured_lower H w 2 allThree x using 1
      dsimp only [J,T]
      congr 1
      exact Subsingleton.elim _ _
    exact classify_nine J nine jt (Or.inl ⟨h,low⟩)
  · have lo : 13 ≤ J.edgeFinset.card := by omega
    have hi : J.edgeFinset.card ≤ 15 := by omega
    exact classify_nine J nine jt (Or.inr ⟨lo,hi⟩)

#print axioms two_deletions
end Erdos23Leaf18
