import ResidualTripleHoleAudit
import Residual20Embedding

namespace Erdos23Triple20
open Finset SimpleGraph Erdos23Residual22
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

/-- Every triangle-free ten-vertex graph with 17 edges and minimum degree at
least two is isomorphic to one of the 392 cores. -/
theorem classify_core {V : Type*} [Fintype V] (G : SimpleGraph V) (order : Fintype.card V = 10)
    (tri : G.CliqueFree 3) (mass : G.edgeFinset.card = 17) (minimum : ∀ x, 2 ≤ G.degree x) :
    ∃ (t : Fin 392) (e : Fin 10 ≃ V), ∀ i j, parentAdj t i j = true ↔ G.Adj (e i) (e j) := by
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
  have ok := Bool.and_eq_true_iff.mp (holes_checked k)
  have full : (∑ i : Fin 11, ∑ j : Fin 11, (A i j).toNat) = 42 := of_decide_eq_true ok.1
  have total := puncture_sum A (fun _ _ => bitAdj_swap _ _ _) (fun i => by simp [A,Erdos23Reinsert21.childAdj,bitAdj]) u
  have four : holeDegree k u = 4 := by
    change (∑ j : Fin 11, (A u j).toNat) = 4
    omega
  have positive (i : Fin 10) : 2 ≤ ∑ j : Fin 10, (puncture k u i j).toNat := by
    have le := (rows i).ge.trans' (minimum (e i))
    simpa only [A,Erdos23Reinsert21.childAdj,label_eq,puncture,oldBits] using le
  have checked := List.all_eq_true.mp ok.2 u (by simp)
  let w := holeCode k u
  have nz : w ≠ 0 := by
    intro no
    have eq : holeCode k u = 0 := no
    simp [checkHole,eq,four] at checked
  have valid : 16 ≤ w := by
    by_contra! short
    change (if w=0 then _ else if w<16 then _ else _) = true at checked
    rw [if_neg nz,if_pos short] at checked
    obtain ⟨bound,low⟩ := of_decide_eq_true checked
    exact (Nat.not_lt.mpr (positive ⟨w-1,bound⟩)) low
  change (if w=0 then _ else if w<16 then _ else _) = true at checked
  rw [if_neg nz,if_neg (by omega : ¬ w<16)] at checked
  obtain ⟨bound,check⟩ := Bool.and_eq_true_iff.mp checked
  let t : Fin 392 := ⟨(w-16)%512,of_decide_eq_true bound⟩
  obtain ⟨perm,rel⟩ := relabel_sound 10 (puncture k u) (bitAdj (parentBits t)) ((w-16) >>> 9)
    (fun _ _ => bitAdj_swap _ _ _) (bitAdj_swap _) (fun i => by simp [puncture,bitAdj])
    (fun i => by simp [bitAdj]) check
  refine ⟨t,perm.symm.trans e,fun i j => ?_⟩
  have same := rel (perm.symm i) (perm.symm j)
  rw [perm.apply_symm_apply,perm.apply_symm_apply] at same
  change bitAdj (parentBits t) i j = true ↔ G.Adj (e (perm.symm i)) (e (perm.symm j))
  rw [← same]
  simpa only [puncture,oldBits,Erdos23Reinsert21.childAdj,label_eq] using model (perm.symm i) (perm.symm j)

#print axioms classify_core
end Erdos23Triple20
