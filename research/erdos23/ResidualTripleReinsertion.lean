import ResidualTripleInsertions
import Residual20DegreeProfile

/-! Restore a degree-three vertex to any classified 17-edge core. -/
namespace Erdos23Triple20
open Finset SimpleGraph Erdos23Residual22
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

theorem restore_triple {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (tri : K.CliqueFree 3) (edges : K.edgeFinset.card = 20)
    (lower : ∀ x, 3 ≤ K.degree x) (z : W) (dz : K.degree z = 3)
    (t : Fin 392) (f : Fin 10 ≃ ↥(({z} : Set W)ᶜ : Set W))
    (model : ∀ a b, parentAdj t a b = true ↔ K.Adj (f a).val (f b).val) :
    ∃ (k : Fin 533) (e : Fin 11 ≃ W), ∀ i j, childAdj k i j = true ↔ K.Adj (e i) (e j) := by
  classical
  let S := ({z} : Set W)ᶜ
  let g := parentBits t
  obtain ⟨s,hs,bits⟩ := census_mask (fun i : Fin 10 => K.Adj z (f i).val)
  let lab : Fin (10+1) → W := Fin.lastCases z (fun i => (f i).val)
  have onto : Function.Surjective lab := by
    intro w
    by_cases zw : w=z
    · exact ⟨Fin.last 10,by simpa only [lab,Fin.lastCases_last] using zw.symm⟩
    · have ws : w ∈ S := by simpa [S] using zw
      obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
      exact ⟨i.castSucc,by simpa [lab] using congrArg Subtype.val eq⟩
  let e := Equiv.ofBijective lab ((Fintype.bijective_iff_surjective_and_card lab).mpr ⟨onto,by simp [sz]⟩)
  have relation (i j : Fin (10+1)) :
      newAdj g s 10 i j = true ↔ K.Adj (lab i) (lab j) := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨b,rfl⟩ | rfl
    · simpa [newAdj,lab,parentAdj,g] using model a b
    · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
      simpa [newAdj,K.adj_comm] using bits a
    · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
      simpa [newAdj] using bits b
    · simp [newAdj,lab]
  let A := univ.filter fun i : Fin 10 => K.Adj z (f i).val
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
  have d : maskDegree 10 s = K.degree z := by
    have point (i : Fin 10) : (s.testBit i.val).toNat = if K.Adj z (f i).val then 1 else 0 := by
      by_cases h : K.Adj z (f i).val
      · simp [h,(bits i).mpr h]
      · have no : s.testBit i.val = false := by simpa using mt (bits i).mp h
        simp [h,no]
    rw [mask_degree_sum]; simp_rw [point]
    rw [sum_boole]
    change A.card = K.degree z
    simpa using congrArg Finset.card cover
  have ind : maskIndependent 10 g s = true := by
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
    have ij := (model ⟨i,ib⟩ ⟨j,by omega⟩).mp (by simpa [parentAdj,g] using yes)
    exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(bits ⟨i,ib⟩).mp si,(bits ⟨j,by omega⟩).mp sj,ij⟩)
  obtain ⟨flags,coverage⟩ := Bool.and_eq_true_iff.mp (insert_checked t)
  obtain ⟨forced,valid⟩ := Bool.and_eq_true_iff.mp flags
  have weak := (Erdos23DegreeTwo.puncture_three K sz edges lower z dz).2.2
  have permission : permitted t s = true := by
    apply List.all_eq_true.mpr
    intro i hi
    let j : Fin 10 := ⟨i,List.mem_range.mp hi⟩
    by_cases req : (required t).testBit i = true
    · have h := List.all_eq_true.mp forced j (by simp)
      have rq : (required t).testBit j.val = true := req
      simp only [rq,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
      have same := model_degree (K.induce S) f (parentAdj t) model j
      have adjacent := (weak (f j)).2 (same.symm.trans h)
      have yes : s.testBit i = true := (bits j).mpr adjacent
      simp [yes]
    · simp [show (required t).testBit i = false by simpa using req]
  have member := maskSeen_mem s hs
  rw [d,dz] at member
  have hit := List.all_eq_true.mp coverage s member
  simp only [permission,ind,g,Bool.not_true,Bool.false_or,Bool.or_self] at hit
  obtain ⟨r,entry,eq⟩ := List.any_eq_true.mp hit
  have same : r%1024 = s := beq_iff_eq.mp eq
  have row := List.all_eq_true.mp valid r entry
  obtain ⟨bound,verified⟩ := Bool.and_eq_true_iff.mp row
  let k : Fin 533 := ⟨(r >>> 10)%1024,of_decide_eq_true bound⟩
  rw [same] at verified
  obtain ⟨p,rel⟩ := relabel_sound 11 (newAdj g s 10) (bitAdj (childBits k)) (r >>> 20)
    (newAdj_swap _ _ _) (bitAdj_swap _)
    (fun i => by by_cases h : i.val < 10 <;> simp [newAdj,h,bitAdj])
    (fun i => by simp [bitAdj]) verified
  refine ⟨k,p.symm.trans e,fun i j => ?_⟩
  have eq := rel (p.symm i) (p.symm j)
  rw [p.apply_symm_apply,p.apply_symm_apply] at eq
  change childAdj k i j = true ↔ K.Adj (lab (p.symm i)) (lab (p.symm j))
  rw [show childAdj k i j = newAdj g s 10 (p.symm i) (p.symm j) from eq.symm]
  exact relation _ _

#print axioms restore_triple
end Erdos23Triple20
