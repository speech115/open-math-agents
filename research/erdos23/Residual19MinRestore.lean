import Residual19MinSteps

namespace Erdos23Min19
open Finset SimpleGraph Erdos23Triple20 Erdos23Residual22
open scoped Classical
private def indexBits {n : ℕ} (indices : List (Fin n)) : ℕ :=
  indices.foldr (fun i m => 2^i.val ||| m) 0

private theorem indexBits_test {n : ℕ} (xs : List (Fin n)) (k : ℕ) :
    (indexBits xs).testBit k = true ↔ ∃ i ∈ xs, i.val = k := by
  induction xs with
  | nil => simp [indexBits]
  | cons i xs ih =>
    change (2^i.val ||| indexBits xs).testBit k = true ↔ _
    simp [Nat.testBit_two_pow,ih]

private theorem census_mask {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ∃ s < 2^n, ∀ i : Fin n, s.testBit i.val = true ↔ P i := by
  let raw := indexBits ((List.finRange n).filter (fun i => decide (P i)))
  refine ⟨raw % 2^n,Nat.mod_lt _ (by positivity),fun i => ?_⟩
  rw [Nat.testBit_mod_two_pow]
  simp [raw,indexBits_test,i.isLt,Fin.val_inj]

private theorem mask_degree_sum (n s : ℕ) :
    maskDegree n s = ∑ i : Fin n, (s.testBit i.val).toNat := by
  induction n with
  | zero => simp [maskDegree]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,maskDegree,ih]
    rfl


/-- A checked row restores any deleted vertex of minimum degree. The
degree sum fixes its mask size, and each required bit follows from the
degrees of the surviving vertices in the original graph. -/
theorem restore_minimum (C : Step) {W : Type*} [Fintype W] (K : SimpleGraph W)
    (order : Fintype.card W = C.n+1) (tri : K.CliqueFree 3) (mass : K.edgeFinset.card = C.target)
    (z : W) (least : ∀ x, K.degree z ≤ K.degree x) (t : Fin C.parentCount)
    (f : Fin C.n ≃ ↥(({z} : Set W)ᶜ : Set W))
    (model : ∀ i j : Fin C.n, bitAdj (C.parent t) i j = true ↔ K.Adj (f i).val (f j).val)
    (checked : stepOK C t = true) :
    ∃ (k : Fin C.childCount) (e : Fin (C.n+1) ≃ W),
      ∀ i j : Fin (C.n+1), bitAdj (C.child k) i j = true ↔ K.Adj (e i) (e j) := by
  classical
  let S := ({z} : Set W)ᶜ
  let g := C.parent t
  obtain ⟨s,hs,bits⟩ := census_mask (fun i : Fin C.n => K.Adj z (f i).val)
  let lab : Fin (C.n+1) → W := Fin.lastCases z (fun i => (f i).val)
  have onto : Function.Surjective lab := by
    intro w
    by_cases zw : w=z
    · exact ⟨Fin.last C.n,by simpa only [lab,Fin.lastCases_last] using zw.symm⟩
    · have ws : w ∈ S := by simpa [S] using zw
      obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
      exact ⟨i.castSucc,by simpa [lab] using congrArg Subtype.val eq⟩
  let e := Equiv.ofBijective lab ((Fintype.bijective_iff_surjective_and_card lab).mpr ⟨onto,by simp [order]⟩)
  have relation (i j : Fin (C.n+1)) :
      newAdj g s C.n i j = true ↔ K.Adj (lab i) (lab j) := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨b,rfl⟩ | rfl
    · simpa [newAdj,lab,g] using model a b
    · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
      simpa [newAdj,K.adj_comm] using bits a
    · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
      simpa [newAdj] using bits b
    · simp [newAdj,lab]
  let A := univ.filter fun i : Fin C.n => K.Adj z (f i).val
  let emb := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have cover : A.map emb = K.neighborFinset z := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      exact (K.mem_neighborFinset z _).mpr (mem_filter.mp hi).2
    · intro hw
      have zw := (K.mem_neighborFinset z w).mp hw
      have ws : w ∈ S := by simpa [S] using zw.ne.symm
      obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
      have same := congrArg Subtype.val eq
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,same ▸ zw⟩,same⟩
  have d : maskDegree C.n s = K.degree z := by
    have point (i : Fin C.n) : (s.testBit i.val).toNat = if K.Adj z (f i).val then 1 else 0 := by
      by_cases h : K.Adj z (f i).val
      · simp [h,(bits i).mpr h]
      · have no : s.testBit i.val = false := by simpa using mt (bits i).mp h
        simp [h,no]
    rw [mask_degree_sum]; simp_rw [point]
    rw [sum_boole]
    change A.card = K.degree z
    simpa using congrArg Finset.card cover
  obtain ⟨stored,coverage⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨info,valid⟩ := Bool.and_eq_true_iff.mp stored
  obtain ⟨precheck,blocked⟩ := Bool.and_eq_true_iff.mp info
  obtain ⟨sizeOK,required⟩ := Bool.and_eq_true_iff.mp precheck
  have sizeStored := of_decide_eq_true sizeOK
  let H := K.induce S
  have rows (i : Fin C.n) : degreeAt C.n g i = H.degree (f i) := model_degree H f _ model i
  have total : (∑ i : Fin C.n, degreeAt C.n g i) = 2*H.edgeFinset.card := by
    simp_rw [rows]; rw [f.sum_comp (fun x => H.degree x),H.sum_degrees_eq_twice_card_edges]
  have smaller : H.edgeFinset.card = K.edgeFinset.card - K.degree z :=
    (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
  have notMore := K.degree_le_card_edgeFinset (v := z)
  have targetDegree : requiredDegree C t = K.degree z := by
    change (∑ i : Fin C.n, degreeAt C.n g i) + 2*requiredDegree C t = 2*C.target at sizeStored
    omega
  have extended (i : Fin C.n) : degreeAt C.n g i + (s.testBit i.val).toNat = K.degree (lab i.castSucc) := by
    have eq := model_degree K e (fun i j => newAdj g s C.n i j) relation i.castSucc
    rw [Fin.sum_univ_castSucc] at eq
    simp [newAdj,i.isLt,e] at eq
    unfold degreeAt
    convert eq using 2
    congr 1
  have degBound (i : Fin C.n) : requiredDegree C t ≤ degreeAt C.n g i + (s.testBit i.val).toNat := by
    rw [targetDegree,extended]; exact least _
  have zero : blocker C t = 0 := by
    rcases of_decide_eq_true blocked with yes | ⟨bound,impossible⟩
    · exact yes
    · let i : Fin C.n := ⟨blocker C t-1,bound⟩
      have h := degBound i
      change degreeAt C.n g i+1 < requiredDegree C t at impossible
      cases b : s.testBit i.val <;> simp [b] at h <;> omega
  have permit : permits C t s = true := by
    apply List.all_eq_true.mpr
    intro k hk
    let i : Fin C.n := ⟨k,List.mem_range.mp hk⟩
    by_cases flag : needed C t k = true
    · have validI := List.all_eq_true.mp required i (by simp)
      change (!needed C t k || decide (degreeAt C.n g i < requiredDegree C t)) = true at validI
      simp only [flag,Bool.not_true,Bool.false_or,decide_eq_true_eq] at validI
      have h := degBound i
      have yes : s.testBit k = true := by
        cases b : s.testBit k
        · change requiredDegree C t ≤ degreeAt C.n g i + (s.testBit k).toNat at h
          simp [b] at h
          omega
        · rfl
      simp [yes]
    · simp [show needed C t k = false by simpa using flag]
  have ind : maskIndependent C.n g s = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have ib := List.mem_range.mp hi
    by_cases si : s.testBit i = true
    swap
    · simp [show s.testBit i = false by simpa using si]
    simp only [si,Bool.not_true,Bool.false_or]
    apply List.all_eq_true.mpr
    intro j hj
    have jb := List.mem_range.mp hj
    by_cases sj : s.testBit j = true
    swap
    · simp [show s.testBit j = false by simpa using sj]
    simp only [sj,Bool.not_true,Bool.false_or,Bool.not_eq_true']
    by_contra! yes
    have ij := (model ⟨i,ib⟩ ⟨j,by omega⟩).mp (by simpa [g] using yes)
    exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(bits ⟨i,ib⟩).mp si,(bits ⟨j,by omega⟩).mp sj,ij⟩)
  have eligible : s ∈ masksOfSize C.n (requiredDegree C t) := by
    simp [masksOfSize,hs,d,targetDegree]
  simp only [zero,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at coverage
  have hit := List.all_eq_true.mp coverage s eligible
  dsimp only [g] at ind
  simp only [permit,ind,Bool.not_true,Bool.false_or] at hit
  obtain ⟨r,mem,eq⟩ := List.any_eq_true.mp hit
  have same : r%1024 = s := beq_iff_eq.mp eq
  obtain ⟨bound,yes⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid r mem)
  let k : Fin C.childCount := ⟨(r >>> 10)%1024,of_decide_eq_true bound⟩
  rw [same] at yes
  obtain ⟨perm,agree⟩ := relabel_sound (C.n+1) (newAdj g s C.n) (bitAdj (C.child k)) (r >>> 20)
    (newAdj_swap _ _ _) (bitAdj_swap _) (fun i => by by_cases h : i.val < C.n <;> simp [newAdj,h,bitAdj])
    (fun i => by simp [bitAdj]) yes
  refine ⟨k,perm.symm.trans e,fun x y => ?_⟩
  have same := agree (perm.symm x) (perm.symm y)
  rw [perm.apply_symm_apply,perm.apply_symm_apply] at same
  rw [← same]
  exact relation _ _

#print axioms restore_minimum
end Erdos23Min19
