import Residual19NineAudit
namespace Erdos23Min19
open Finset SimpleGraph Erdos23Triple20 Erdos23Residual22 Erdos23Leaf19
open scoped Classical

private theorem skip_label (u : Fin 10) (i : Fin 9) : (u.succAbove i).val = skip9 u i := by
  by_cases h : i.castSucc < u
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact (if_pos (show i.val < u.val from h)).symm
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    exact (if_neg (show ¬ i.val < u.val from h)).symm

theorem classify_nine {V : Type*} [Fintype V] (G : SimpleGraph V)
    (order : Fintype.card V = 9) (tri : G.CliqueFree 3)
    (lo : 13 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 14) (positive : ∀ x, 1 ≤ G.degree x) :
    ∃ (j : Fin 313) (f : Fin 9 ≃ V), ∀ x y : Fin 9, bitAdj (nineBits j) x y = true ↔ G.Adj (f x) (f y) := by
  classical
  obtain ⟨t,f,adj⟩ := embed_nine G order tri lo hi positive
  let used := (univ : Finset V).map f
  have ten : used.card = 9 := by simp [used,order]
  have missing : usedᶜ.card = 1 := by rw [card_compl,ten]; decide
  obtain ⟨u,hu⟩ := card_eq_one.mp missing
  have image (a : Fin 10) : a ≠ u ↔ ∃ x, f x = a := by
    have h := Finset.ext_iff.mp hu a
    simp only [mem_compl,mem_singleton] at h
    have h' : a ∈ used ↔ a ≠ u := by simpa only [not_not] using not_congr h
    rw [← h']
    simp only [used,mem_map,mem_univ,true_and]
  choose g hg using fun i : Fin 9 => (image _).mp (Fin.succAbove_ne u i)
  have inj : Function.Injective g := by
    intro a b eq
    exact u.succAbove_right_injective ((hg a).symm.trans ((congrArg f eq).trans (hg b)))
  have onto : Function.Surjective g := by
    intro x
    have ne : f x ≠ u := (image _).mpr ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq ne
    exact ⟨i,f.injective ((hg i).trans hi)⟩
  let e := Equiv.ofBijective g ⟨inj,onto⟩
  have model (i j : Fin 9) :
      parent17Adj t (u.succAbove i) (u.succAbove j) = true ↔ G.Adj (e i) (e j) := by
    change _ ↔ G.Adj (g i) (g j)
    simpa only [hg] using adj (g i) (g j)
  let k := index17 t
  have rel (i j : Fin 9) : removed k u i j = true ↔ G.Adj (e i) (e j) := by
    have eq : ∀ x y : Fin 10, bitAdj (bits17 k) x y = parent17Adj t x y := by
      simp only [bits17,k,decode17]
      cases t <;> exact fun _ _ => rfl
    have h := model i j
    rw [← eq,skip_label,skip_label] at h
    exact h
  have rows (i : Fin 9) := model_degree G e _ rel i
  have total : (∑ i : Fin 9, ∑ j : Fin 9, (removed k u i j).toNat) = 2*G.edgeFinset.card := by
    simp_rw [rows]; rw [e.sum_comp (fun x => G.degree x),G.sum_degrees_eq_twice_card_edges]
  have chk := List.all_eq_true.mp (parent_checked k) u (by simp)
  let w := code9 k u
  change (if w=0 then _ else if w<16 then _ else _) = true at chk
  have nz : w ≠ 0 := by
    intro z
    rw [if_pos z] at chk
    have h := of_decide_eq_true chk
    exact h ⟨by omega,by omega⟩
  rw [if_neg nz] at chk
  have large : ¬ w<16 := by
    intro sm
    rw [if_pos sm] at chk
    obtain ⟨bound,zero⟩ := of_decide_eq_true chk
    let i : Fin 9 := ⟨w-1,bound⟩
    have low := positive (e i)
    have eq := rows i
    change (∑ j : Fin 9, (removed k u i j).toNat) = 0 at zero
    omega
  rw [if_neg large] at chk
  obtain ⟨bound,ok⟩ := Bool.and_eq_true_iff.mp chk
  let j : Fin 313 := ⟨(w-16)%512,of_decide_eq_true bound⟩
  obtain ⟨perm,agree⟩ := relabel_sound 9 (removed k u) (bitAdj (nineBits j)) ((w-16) >>> 9)
    (fun _ _ => bitAdj_swap _ _ _) (bitAdj_swap _) (fun i => by simp [removed,bitAdj])
    (fun i => by simp [bitAdj]) ok
  refine ⟨j,perm.symm.trans e,fun x y => ?_⟩
  have same := agree (perm.symm x) (perm.symm y)
  rw [perm.apply_symm_apply,perm.apply_symm_apply] at same
  rw [← same]
  exact rel _ _

#print axioms classify_nine
end Erdos23Min19
