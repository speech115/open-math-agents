import Residual21Parents
import Residual21Families

/-! Classification of all triangle-free eleven-vertex graphs with exactly
21 edges. The parent is chosen by deleting a vertex of minimum degree.
Its independent neighborhood determines an entry of the checked extension table. -/
namespace Erdos23Reinsert21
open Finset SimpleGraph Erdos23Residual22 Erdos23Puncture21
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

/-- Every such residual is isomorphic to a terminal representative. -/
theorem classify_residual {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (tri : K.CliqueFree 3) (edges : K.edgeFinset.card = 21) :
    ∃ (h : Fin 1571) (e : Fin 11 ≃ W), ∀ i j, childAdj h i j = true ↔ K.Adj (e i) (e j) := by
  classical
  obtain ⟨z,t,f,_,small,weight,model⟩ := minimum_parent K sz tri edges
  let S := ({z} : Set W)ᶜ
  let g := packedGraphValue parentGraphBits (parentIndex t)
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
      newAdj (g / 32) s 10 i j = true ↔ K.Adj (lab i) (lab j) := by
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
  have added : g % 32 + maskDegree 10 s = 21 := by
    rw [d]
    exact weight
  have ind : maskIndependent 10 (g / 32) s = true := by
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
  have can : admits terminalSpec 10 (terminalSpec.graph 10 t) s = true := by
    change (decide (0 ≤ g%32 + maskDegree 10 s ∧ (10=10 → g%32 + maskDegree 10 s = 21) ∧
      11 * maskDegree 10 s ≤ 2 * (g%32 + maskDegree 10 s)) && maskIndependent 10 (g/32) s) = true
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨Nat.zero_le _,fun _ => added,by omega⟩,ind⟩
  obtain ⟨h,p,_,rel⟩ := half_expand terminalSpec 10 t s
    (terminalCheck_sound terminalSpec rfl t (checked t)) hs can
  refine ⟨h,p.symm.trans e,fun i j => ?_⟩
  have eq := rel (p.symm i) (p.symm j)
  rw [p.apply_symm_apply,p.apply_symm_apply] at eq
  change newAdj (g/32) s 10 (p.symm i) (p.symm j) = childAdj h i j at eq
  rw [← eq]
  exact relation _ _

#print axioms classify_residual
end Erdos23Reinsert21
