import Residual20DegreeProfile

namespace Erdos23Leaf19
open Finset SimpleGraph
open scoped Classical

def Independent {V : Type*} (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

private theorem from_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (x : V) (k : ℕ) (high : k ≤ G.degree x) :
    ∃ A : Finset V, A.card = k ∧ Independent G A := by
  classical
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (show k ≤ (G.neighborFinset x).card by simpa using high)
  exact ⟨A,sz,fun y hy z hz yz => tri _ (is3Clique_triple_iff.mpr
    ⟨(G.mem_neighborFinset _ _).mp (sub hy),(G.mem_neighborFinset _ _).mp (sub hz),yz⟩)⟩

private theorem independent_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (size : 3 ≤ Fintype.card V) :
    ∃ A : Finset V, A.card = 2 ∧ Independent G A := by
  classical
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (show 3 ≤ (univ : Finset V).card by simpa using size)
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := card_eq_three.mp sz
  have pair (x y : V) (ne : x ≠ y) (missing : ¬ G.Adj x y) :
      ∃ A : Finset V, A.card = 2 ∧ Independent G A := by
    refine ⟨{x,y},by simp [ne],?_⟩
    intro i hi j hj edge
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    all_goals first | exact edge.ne rfl | exact missing edge | exact missing edge.symm
  by_cases e : G.Adj a b
  · by_cases f : G.Adj a c
    · exact pair b c bc (fun h => tri _ (is3Clique_triple_iff.mpr ⟨e,f,h⟩))
    · exact pair a c ac f
  · exact pair a b ab e

private theorem add_outside {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (x : V) {n k : ℕ}
    (room : n + G.degree x + 1 ≤ Fintype.card V)
    (step : ∀ (S : Finset V), n ≤ Fintype.card S → (G.induce (S : Set V)).CliqueFree 3 →
      ∃ A : Finset S, A.card = k ∧ Independent (G.induce (S : Set V)) A) :
    ∃ A : Finset V, A.card = k+1 ∧ Independent G A := by
  classical
  let S := (G.neighborFinset x)ᶜ.erase x
  have enough : n ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    dsimp only [S]
    rw [card_erase_of_mem (by simp),card_compl,G.card_neighborFinset_eq_degree]
    omega
  have ht : (G.induce (S : Set V)).CliqueFree 3 := by
    intro s hs
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
    exact tri _ (is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨A,sz,ind⟩ := step S enough ht
  let B := A.map (Function.Embedding.subtype (· ∈ S))
  have represented {y : V} (h : y ∈ B) : ∃ a ∈ A, (a : V) = y := mem_map.mp h
  have extS {y : V} (h : y ∈ B) : y ∈ S := by
    obtain ⟨a,_,rfl⟩ := represented h
    exact a.property
  have no (y : V) (hy : y ∈ B) : ¬ G.Adj x y :=
    fun e => (mem_compl.mp (mem_erase.mp (extS hy)).2) ((G.mem_neighborFinset _ _).mpr e)
  have absent : x ∉ B := fun h => (mem_erase.mp (extS h)).1 rfl
  refine ⟨insert x B,by simp [absent,B,sz],?_⟩
  intro i hi j hj edge
  rcases mem_insert.mp hi with rfl | hi
  · rcases mem_insert.mp hj with rfl | hj
    · exact edge.ne rfl
    · exact no _ hj edge
  · rcases mem_insert.mp hj with rfl | hj
    · exact no _ hi edge.symm
    · obtain ⟨a,ha,rfl⟩ := represented hi
      obtain ⟨b,hb,rfl⟩ := represented hj
      exact ind a ha b hb edge

private theorem independent_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (size : 6 ≤ Fintype.card V) :
    ∃ A : Finset V, A.card = 3 ∧ Independent G A := by
  classical
  by_cases high : ∃ x, 3 ≤ G.degree x
  · obtain ⟨x,h⟩ := high
    exact from_neighbors G tri x 3 h
  have nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := nonempty
  have low : ¬ 3 ≤ G.degree x := fun h => high ⟨x,h⟩
  exact add_outside G tri x (n := 3) (k := 2) (by omega) (fun S n t => independent_two _ t n)

/-- The upper Ramsey bound needed to embed the nine-vertex cores. -/
theorem independent_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (size : Fintype.card V = 9) :
    ∃ A : Finset V, A.card = 4 ∧ Independent G A := by
  classical
  by_cases high : ∃ x, 4 ≤ G.degree x
  · obtain ⟨x,h⟩ := high
    exact from_neighbors G tri x 4 h
  have low : ∃ x, G.degree x ≤ 2 := by
    by_contra! all
    have cubic (x : V) : G.degree x = 3 := by
      have upper : ¬ 4 ≤ G.degree x := fun h => high ⟨x,h⟩
      have := all x
      omega
    have total := G.sum_degrees_eq_twice_card_edges
    simp only [cubic,sum_const,card_univ,size,Nat.nsmul_eq_mul] at total
    omega
  obtain ⟨x,h⟩ := low
  exact add_outside G tri x (n := 6) (k := 3) (by omega) (fun S n t => independent_three _ t n)

#print axioms independent_four
end Erdos23Leaf19
