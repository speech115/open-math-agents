import Residual19LeafHoleAudit
import ResidualTripleHoleAudit
import Residual20Embedding

namespace Erdos23Leaf19
open Finset SimpleGraph Erdos23Residual22 Erdos23Triple20
open scoped Classical

private theorem label_eq (u : Fin 11) (i : Fin 10) :
    (u.succAbove i).val = Erdos23Puncture21.skipLabel u i := by
  by_cases h : i.castSucc < u
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact (if_pos (show i.val < u.val from h)).symm
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    exact (if_neg (show ¬ i.val < u.val from h)).symm

private theorem puncture_sum (A : Fin 11 → Fin 11 → Bool)
    (symm : ∀ i j, A i j = A j i) (zero : ∀ i, A i i = false) (u : Fin 11) :
    (∑ i, ∑ j, (A i j).toNat) = 2*(∑ j, (A u j).toNat) +
      ∑ i : Fin 10, ∑ j : Fin 10, (A (u.succAbove i) (u.succAbove j)).toNat := by
  have row (i : Fin 10) : (∑ j, (A (u.succAbove i) j).toNat) =
      (A u (u.succAbove i)).toNat + ∑ j : Fin 10, (A (u.succAbove i) (u.succAbove j)).toNat := by
    rw [Fin.sum_univ_succAbove (fun j => (A (u.succAbove i) j).toNat) u,symm (u.succAbove i) u]
  have deg := Fin.sum_univ_succAbove (fun j => (A u j).toNat) u
  rw [zero] at deg
  simp only [Bool.toNat_false,zero_add] at deg
  have allRows := Fin.sum_univ_succAbove (fun i => ∑ j, (A i j).toNat) u
  simp_rw [row] at allRows
  rw [sum_add_distrib,← deg] at allRows
  rw [two_mul,Nat.add_assoc]
  exact allRows

/-- Classify every ten-vertex triangle-free graph with 17 edges, no isolated
vertex, and at least one leaf, by its puncture in the 21-edge census. -/
theorem classify_leaf_core {V : Type*} [Fintype V] (G : SimpleGraph V) (order : Fintype.card V = 10)
    (tri : G.CliqueFree 3) (mass : G.edgeFinset.card = 17)
    (positive : ∀ x, 1 ≤ G.degree x) (leaf : ∃ x, G.degree x = 1) :
    ∃ (t : Fin 116) (e : Fin 10 ≃ V), ∀ i j, coreAdj t i j = true ↔ G.Adj (e i) (e j) := by
  classical
  obtain ⟨k,f,adj⟩ := Erdos23Residual20.parent_embedding G order tri mass.ge (by omega)
  let used := (univ : Finset V).map f
  have ten : used.card = 10 := by simp [used,order]
  have missing : usedᶜ.card = 1 := by rw [card_compl,ten]; decide
  obtain ⟨u,hu⟩ := card_eq_one.mp missing
  have image (a : Fin 11) : a ≠ u ↔ ∃ x, f x = a := by
    have h := Finset.ext_iff.mp hu a
    simp only [mem_compl,mem_singleton] at h
    have h' : a ∈ used ↔ a ≠ u := by simpa only [not_not] using not_congr h
    rw [← h']
    simp only [used,mem_map,mem_univ,true_and]
  choose g hg using fun i : Fin 10 => (image _).mp (Fin.succAbove_ne u i)
  have inj : Function.Injective g := by
    intro a b eq
    exact u.succAbove_right_injective ((hg a).symm.trans ((congrArg f eq).trans (hg b)))
  have onto : Function.Surjective g := by
    intro x
    have ne : f x ≠ u := (image _).mpr ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq ne
    exact ⟨i,f.injective ((hg i).trans hi)⟩
  let e := Equiv.ofBijective g ⟨inj,onto⟩
  have model (i j : Fin 10) :
      Erdos23Reinsert21.childAdj k (u.succAbove i) (u.succAbove j) = true ↔ G.Adj (e i) (e j) := by
    change _ ↔ G.Adj (g i) (g j)
    simpa only [hg] using adj (g i) (g j)
  let A := Erdos23Reinsert21.childAdj k
  have rows (i : Fin 10) : (∑ j : Fin 10, (A (u.succAbove i) (u.succAbove j)).toNat) = G.degree (e i) :=
    model_degree G e _ model i
  have small : (∑ i : Fin 10, ∑ j : Fin 10, (A (u.succAbove i) (u.succAbove j)).toNat) = 34 := by
    simp_rw [rows]
    rw [e.sum_comp (fun x => G.degree x),G.sum_degrees_eq_twice_card_edges,mass]
  have ok := Bool.and_eq_true_iff.mp (Erdos23Triple20.holes_checked k)
  have full : (∑ i : Fin 11, ∑ j : Fin 11, (A i j).toNat) = 42 := of_decide_eq_true ok.1
  have total := puncture_sum A (fun _ _ => bitAdj_swap _ _ _) (fun i => by simp [A,Erdos23Reinsert21.childAdj,bitAdj]) u
  have four : holeDegree k u = 4 := by
    change (∑ j : Fin 11, (A u j).toNat) = 4
    omega
  have audit := Bool.and_eq_true_iff.mp (Erdos23Leaf19.holes_checked k)
  have digits (i : Fin 11) : digit k i = holeDegree k i :=
    of_decide_eq_true (List.all_eq_true.mp audit.1 i (by simp))
  have degrees (i : Fin 10) : afterDegree k u i = G.degree (e i) := by
    have split := Fin.sum_univ_succAbove (fun j : Fin 11 => (A (u.succAbove i) j).toNat) u
    rw [rows i] at split
    unfold afterDegree
    rw [digits]
    change (∑ j : Fin 11, (A (u.succAbove i) j).toNat) - (A (u.succAbove i) u).toNat = _
    rw [split,Nat.add_sub_cancel_left]
  have found := List.all_eq_true.mp audit.2 u (by simp)
  have hit : digit k u = 4 := (digits u).trans four
  simp only [Erdos23Leaf19.checkHole,hit,ne_eq,not_true_eq_false,if_false] at found
  let w := codeAt k u
  change (if w=0 then _ else if w<16 then _ else _) = true at found
  have nonzero : w ≠ 0 := by
    intro zero
    rw [if_pos zero] at found
    obtain ⟨x,hx⟩ := leaf
    obtain ⟨i,rfl⟩ := e.surjective x
    have no := of_decide_eq_true (List.all_eq_true.mp found i (by simp))
    exact no ((degrees i).trans hx)
  rw [if_neg nonzero] at found
  have large : ¬ w<16 := by
    intro tiny
    rw [if_pos tiny] at found
    obtain ⟨_,zero⟩ := of_decide_eq_true found
    have ge := positive (e (Fin.ofNat 10 (w-1)))
    rw [← degrees,zero] at ge
    omega
  rw [if_neg large] at found
  obtain ⟨bound,cert⟩ := Bool.and_eq_true_iff.mp found
  let t := Fin.ofNat 116 ((w-16)%128)
  obtain ⟨perm,rel⟩ := relabel_sound 10 (puncture k u) (bitAdj (coreBits t)) ((w-16) >>> 7)
    (fun _ _ => bitAdj_swap _ _ _) (bitAdj_swap _) (fun i => by simp [puncture,bitAdj])
    (fun i => by simp [bitAdj]) cert
  refine ⟨t,perm.symm.trans e,fun i j => ?_⟩
  have same := rel (perm.symm i) (perm.symm j)
  rw [perm.apply_symm_apply,perm.apply_symm_apply] at same
  change bitAdj (coreBits t) i j = true ↔ G.Adj (e (perm.symm i)) (e (perm.symm j))
  rw [← same]
  simpa only [puncture,oldBits,Erdos23Reinsert21.childAdj,label_eq] using model (perm.symm i) (perm.symm j)

#print axioms classify_leaf_core
end Erdos23Leaf19
