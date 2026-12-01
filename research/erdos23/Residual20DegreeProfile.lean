import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos23DegreeTwo
open Finset SimpleGraph
open scoped Classical

/-- A triangle-free residual with 20 edges and minimum degree at least three
has maximum degree at most six. At least four of its eleven vertices have degree three. -/
theorem degree_profile {W : Type*} [Fintype W] (H : SimpleGraph W) (tri : H.CliqueFree 3)
    (sz : Fintype.card W = 11) (mass : H.edgeFinset.card = 20) (lower : ∀ w, 3 ≤ H.degree w) :
    (∀ w, H.degree w ≤ 6) ∧ 4 ≤ (univ.filter fun w => H.degree w = 3).card := by
  classical
  constructor
  · intro v
    let U := H.neighborFinset v
    let K := H.between (U : Set W) (Uᶜ : Finset W)
    have bip : K.IsBipartiteWith (U : Set W) (Uᶜ : Finset W) :=
      between_isBipartiteWith (Finset.disjoint_coe.mpr disjoint_compl_right)
    have same (x) (hx : x ∈ U) : H.degree x = K.degree x := by
      have eq : H.neighborFinset x = K.neighborFinset x := by
        ext y
        simp only [mem_neighborFinset]
        constructor
        · intro xy
          refine ⟨xy,Or.inl ⟨hx,mem_compl.mpr ?_⟩⟩
          intro hy
          exact tri _ (is3Clique_triple_iff.mpr
            ⟨(H.mem_neighborFinset v x).mp hx,(H.mem_neighborFinset v y).mp hy,xy⟩)
        · exact fun xy => xy.1
      simpa only [card_neighborFinset_eq_degree] using congrArg Finset.card eq
    have subtotal := sum_le_sum (s := U) (fun w hw => (lower w).trans_eq (same w hw))
    have count : (∑ w ∈ U, K.degree w) = K.edgeFinset.card :=
      isBipartiteWith_sum_degrees_eq_card_edges bip
    have cap : K.edgeFinset.card ≤ H.edgeFinset.card :=
      Finset.card_le_card (edgeFinset_mono (show K ≤ H from between_le))
    rw [sum_const,Nat.nsmul_eq_mul,count] at subtotal
    have size : U.card = H.degree v := H.card_neighborFinset_eq_degree v
    omega
  · have pt (x : W) : 4 ≤ H.degree x + (if H.degree x = 3 then 1 else 0) := by
      have := lower x
      split <;> omega
    have bound := sum_le_sum (s := (univ : Finset W)) (fun w _ => pt w)
    simp only [sum_const,card_univ,sz,Nat.nsmul_eq_mul,sum_add_distrib,H.sum_degrees_eq_twice_card_edges,
      mass,sum_boole,Nat.cast_id] at bound
    omega

/-- Deleting a degree-three vertex gives a ten-vertex core with 17 edges.
Every vertex of degree two in that core was adjacent to the deleted vertex. -/
theorem puncture_three {W : Type*} [Fintype W] (H : SimpleGraph W)
    (sz : Fintype.card W = 11) (mass : H.edgeFinset.card = 20)
    (lower : ∀ w, 3 ≤ H.degree w) (z : W) (dz : H.degree z = 3) :
    let S := ({z} : Set W)ᶜ
    let K := H.induce S
    Fintype.card S = 10 ∧ K.edgeFinset.card = 17 ∧
      ∀ x : S, 2 ≤ K.degree x ∧ (K.degree x = 2 → H.Adj z x.val) := by
  classical
  intro S K
  refine ⟨?_,?_,?_⟩
  · dsimp only [S]
    rw [Fintype.card_compl_set,sz,Fintype.card_unique]
  · have eq : K.edgeFinset.card = H.edgeFinset.card - H.degree z :=
      (H.card_edgeFinset_induce_compl_singleton z).trans (H.card_edgeFinset_deleteIncidenceSet z)
    rw [eq,mass,dz]
  · intro x
    have neighbors : (K.neighborFinset x).map (Function.Embedding.subtype (· ∈ S)) =
        (H.neighborFinset x.val).erase z := by
      rw [H.map_neighborFinset_induce]
      ext y
      simp [S,and_comm]
    have eq := congrArg Finset.card neighbors
    rw [card_map,K.card_neighborFinset_eq_degree] at eq
    by_cases adj : H.Adj x.val z
    · rw [card_erase_of_mem ((H.mem_neighborFinset _ _).mpr adj),H.card_neighborFinset_eq_degree] at eq
      exact ⟨by have := lower x.val; omega,fun _ => adj.symm⟩
    · rw [erase_eq_of_notMem (by simpa using adj),H.card_neighborFinset_eq_degree] at eq
      have min := lower x.val
      exact ⟨by omega,by omega⟩

#print axioms puncture_three
#print axioms degree_profile
end Erdos23DegreeTwo
