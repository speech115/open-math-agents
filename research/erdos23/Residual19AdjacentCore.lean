import Residual20DegreeProfile

namespace Erdos23Pair19
open Finset SimpleGraph
open scoped Classical

private theorem degree_puncture {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) (z : V)
    (x : ↥(({z} : Set V)ᶜ : Set V)) :
    (K.induce ({z} : Set V)ᶜ).degree x =
      if K.Adj x.val z then K.degree x.val - 1 else K.degree x.val := by
  classical
  let S := ({z} : Set V)ᶜ
  have neighbors : ((K.induce S).neighborFinset x).map (Function.Embedding.subtype (· ∈ S)) =
      (K.neighborFinset x.val).erase z := by
    rw [K.map_neighborFinset_induce]
    ext y
    simp [S,and_comm]
  have eq := congrArg Finset.card neighbors
  rw [card_map,card_neighborFinset_eq_degree] at eq
  split_ifs with adj
  · simpa [card_erase_of_mem ((K.mem_neighborFinset _ _).mpr adj)] using eq
  · simpa [erase_eq_of_notMem (show z ∉ K.neighborFinset x.val by simpa using adj)] using eq

/-- After puncturing a degree-two residual vertex, every leaf must be
one of its two neighbors. A neighboring degree-two vertex becomes a leaf. -/
theorem forced_leaf {V : Type*} [Fintype V] (K : SimpleGraph V)
    (order : Fintype.card V = 11) (mass : K.edgeFinset.card = 19)
    (minimum : ∀ x, 2 ≤ K.degree x) (z : V) (dz : K.degree z = 2) :
    let S := ({z} : Set V)ᶜ
    let H := K.induce S
    Fintype.card S = 10 ∧ H.edgeFinset.card = 17 ∧
      (∀ x : S, 1 ≤ H.degree x ∧ (H.degree x = 1 ↔ K.degree x.val = 2 ∧ K.Adj z x.val)) := by
  classical
  intro S H
  refine ⟨?_,?_,?_⟩
  · dsimp only [S]
    rw [Fintype.card_compl_set,order,Fintype.card_unique]
  · have eq := (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
    simpa [H,S,mass,dz] using eq
  · intro x
    have eq := degree_puncture K z x
    change H.degree x = (if K.Adj x.val z then K.degree x.val - 1 else K.degree x.val) at eq
    have lower := minimum x.val
    by_cases adj : K.Adj x.val z
    · simp only [if_pos adj] at eq
      simp only [adj.symm,and_true]
      omega
    · simp only [if_neg adj] at eq
      have no : ¬ K.Adj z x.val := fun h => adj h.symm
      simp only [no,and_false,iff_false]
      omega

/-- Deleting adjacent degree-two vertices leaves nine vertices and sixteen edges.
Every leaf in this core is an endpoint of the deleted path. -/
theorem adjacent_core {V : Type*} [Fintype V] (K : SimpleGraph V)
    (order : Fintype.card V = 11) (tri : K.CliqueFree 3) (mass : K.edgeFinset.card = 19)
    (minimum : ∀ x, 2 ≤ K.degree x) (z w : V) (zw : K.Adj z w)
    (dz : K.degree z = 2) (dw : K.degree w = 2) :
    let S := ({z} : Set V)ᶜ
    let H := K.induce S
    let v : S := ⟨w,by simpa [S] using zw.ne.symm⟩
    let T := ({v} : Set S)ᶜ
    let J := H.induce T
    Fintype.card T = 9 ∧ J.edgeFinset.card = 16 ∧
      ∀ x : T, 1 ≤ J.degree x ∧ (J.degree x = 1 → K.Adj x.val.val z ∨ K.Adj x.val.val w) := by
  classical
  intro S H v T J
  have ten : Fintype.card S = 10 := by
    dsimp only [S]
    rw [Fintype.card_compl_set,order,Fintype.card_unique]
  have seventeen : H.edgeFinset.card = 17 := by
    have eq := (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
    simpa [H,S,mass,dz] using eq
  have leaf : H.degree v = 1 := by simpa [v,H,S,zw.symm,dw] using degree_puncture K z v
  refine ⟨?_,?_,?_⟩
  · dsimp only [T]
    rw [Fintype.card_compl_set,ten,Fintype.card_unique]
  · have eq := (H.card_edgeFinset_induce_compl_singleton v).trans (H.card_edgeFinset_deleteIncidenceSet v)
    simpa [J,T,seventeen,leaf] using eq
  · intro x
    have first := degree_puncture K z x.val
    change H.degree x.val = (if K.Adj x.val.val z then K.degree x.val.val - 1 else K.degree x.val.val) at first
    have second := degree_puncture H v x
    change J.degree x = (if H.Adj x.val v then H.degree x.val - 1 else H.degree x.val) at second
    have ends : H.Adj x.val v ↔ K.Adj x.val.val w := Iff.rfl
    have lower := minimum x.val.val
    by_cases xz : K.Adj x.val.val z <;> by_cases xw : K.Adj x.val.val w
    · exact False.elim (tri _ (is3Clique_triple_iff.mpr ⟨xz,xw,zw⟩))
    · have hw : ¬ H.Adj x.val v := fun h => xw (ends.mp h)
      simp only [if_pos xz] at first
      simp only [if_neg hw] at second
      exact ⟨by omega,fun _ => Or.inl xz⟩
    · have hw : H.Adj x.val v := ends.mpr xw
      simp only [if_neg xz] at first
      simp only [if_pos hw] at second
      exact ⟨by omega,fun _ => Or.inr xw⟩
    · have hw : ¬ H.Adj x.val v := fun h => xw (ends.mp h)
      simp only [if_neg xz] at first
      simp only [if_neg hw] at second
      exact ⟨by omega,by omega⟩

#print axioms forced_leaf
#print axioms adjacent_core
end Erdos23Pair19
