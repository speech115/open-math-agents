import Residual18NineAudit
namespace Erdos23Leaf18
open Finset SimpleGraph Erdos23Triple20 Erdos23Residual22
open scoped Classical

private theorem skip_label (u : Fin 10) (i : Fin 9) : (u.succAbove i).val = skip9 u i := by
  by_cases h : i.castSucc < u
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact (if_pos (show i.val < u.val from h)).symm
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    exact (if_neg (show ¬ i.val < u.val from h)).symm

theorem classify_nine {V : Type*} [Fintype V] (G : SimpleGraph V)
    (order : Fintype.card V = 9) (tri : G.CliqueFree 3)
    (cases : (G.edgeFinset.card = 12 ∧ ∀ x, 2 ≤ G.degree x) ∨
      (13 ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ 15)) :
    ∃ (j : Fin 485) (f : Fin 9 ≃ V), ∀ x y : Fin 9, bitAdj (nineBits j) x y = true ↔ G.Adj (f x) (f y) := by
  classical
  obtain ⟨t,f,adj⟩ := seed_embedding G order tri cases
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
      seedAdj t (u.succAbove i) (u.succAbove j) = true ↔ G.Adj (e i) (e j) := by
    change _ ↔ G.Adj (g i) (g j)
    simpa only [hg] using adj (g i) (g j)
  let k := index t
  have rel (i j : Fin 9) : removed k u i j = true ↔ G.Adj (e i) (e j) := by
    have eq : ∀ x y : Fin 10, bitAdj (sourceBits k) x y = seedAdj t x y := by
      simp only [sourceBits,k,decode]
      cases t <;> exact fun _ _ => rfl
    have h := model i j
    rw [← eq,skip_label,skip_label] at h
    exact h
  have rows (i : Fin 9) := model_degree G e _ rel i
  have total : (∑ i : Fin 9, ∑ j : Fin 9, (removed k u i j).toNat) = 2*G.edgeFinset.card := by
    simp_rw [rows]; rw [e.sum_comp (fun x => G.degree x),G.sum_degrees_eq_twice_card_edges]
  have chk := List.all_eq_true.mp (parents_checked k) u (by simp)
  let w := code9 k u
  change (if w=0 then _ else if w<16 then _ else _) = true at chk
  have nz : w ≠ 0 := by
    intro z
    rw [if_pos z] at chk
    have h := of_decide_eq_true chk
    rcases cases with ⟨a,b⟩ | ⟨a,b⟩ <;> exact h ⟨by omega,by omega⟩
  rw [if_neg nz] at chk
  have large : ¬ w<16 := by
    intro sm
    rw [if_pos sm] at chk
    obtain ⟨bound,size,low⟩ := of_decide_eq_true chk
    let i : Fin 9 := ⟨w-1,bound⟩
    have eq := rows i
    change (∑ j : Fin 9, (removed k u i j).toNat) < 2 at low
    rcases cases with ⟨_,minimum⟩ | ⟨lo,_⟩
    · have := minimum (e i)
      omega
    · omega
  rw [if_neg large] at chk
  obtain ⟨bound,ok⟩ := Bool.and_eq_true_iff.mp chk
  let j : Fin 485 := ⟨(w-16)%512,of_decide_eq_true bound⟩
  obtain ⟨perm,agree⟩ := relabel_sound 9 (removed k u) (bitAdj (nineBits j)) ((w-16) >>> 9)
    (fun _ _ => bitAdj_swap _ _ _) (bitAdj_swap _) (fun i => by simp [removed,bitAdj])
    (fun i => by simp [bitAdj]) ok
  refine ⟨j,perm.symm.trans e,fun x y => ?_⟩
  have same := agree (perm.symm x) (perm.symm y)
  rw [perm.apply_symm_apply,perm.apply_symm_apply] at same
  rw [← same]
  exact rel _ _

#print axioms classify_nine
end Erdos23Leaf18
