import Residual22CensusData
import Residual22LowDegree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-! Minimum-degree deletion for eleven-vertex, 22-edge triangle-free graphs admitting a vertex of degree at most three. -/
namespace Erdos23Residual22Census
open Erdos23Residual22 Finset
open scoped Classical
set_option Elab.async false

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

private theorem floor_delete {n m d : ℕ} (hn : n < 10)
    (lo : spec.floor (n+1) ≤ m) (avg : (n+1)*d ≤ 2*m) : spec.floor n ≤ m-d := by
  interval_cases n <;> norm_num [spec,edgeFloor] at lo avg ⊢ <;> omega

private theorem rowDegree_sum (n : ℕ) (f : ℕ → Bool) :
    Erdos23Regular22.rowDegree n f = ∑ i : Fin n, (f i.val).toNat := by
  induction n with
  | zero => simp [Erdos23Regular22.rowDegree]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,Erdos23Regular22.rowDegree,ih]
    rfl

private theorem three_or_early_expand (n k s : ℕ) (ok : check n k = true)
    (hs : s < 2^n) (can : admits spec n (spec.graph n k) s = true) (allowed : extra n (spec.graph n k) s = true) :
    ∃ (h : Fin (spec.size (n+1))) (p : Fin (n+1) ≃ Fin (n+1)),
      spec.graph (n+1) h % 32 = spec.graph n k % 32 + maskDegree n s ∧
      ∀ i j : Fin (n+1), newAdj (spec.graph n k / 32) s n i j =
        bitAdj (spec.graph (n+1) h / 32) (p i) (p j) := by
  change (_ && _) = true at ok
  simp only [Bool.and_eq_true] at ok
  have mem : s ∈ candidates n := by
    by_cases eq : n=10
    · subst n
      have deg : maskDegree 10 s = 3 := of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).1
      have m := maskSeen_mem s hs
      rw [deg] at m
      exact m
    · simpa only [candidates,if_neg eq,List.mem_range] using hs
  have hit := List.all_eq_true.mp ok.2 s mem
  simp only [can,allowed,Bool.not_true,Bool.false_or,Bool.or_false] at hit
  obtain ⟨r,member,sm⟩ := List.any_eq_true.mp hit
  have same : stepMask spec r = s := beq_iff_eq.mp sm
  have valid := List.all_eq_true.mp ok.1 r member
  simp only [halfStep,Bool.and_eq_true,decide_eq_true_eq,same] at valid
  let h : Fin (spec.size (n+1)) := ⟨stepTarget spec n r,valid.1.1⟩
  have each (i : Fin (n+1)) := List.all_eq_true.mp valid.2 i.val (List.mem_range.mpr i.isLt)
  have bound (i : Fin (n+1)) : stepVertex spec n r i < n+1 := by
    have pair := each i
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pair
    exact pair.1
  let v (i : Fin (n+1)) : Fin (n+1) := ⟨stepVertex spec n r i,bound i⟩
  have below (i j : Fin (n+1)) (lt : j.val < i.val) :
      stepVertex spec n r i ≠ stepVertex spec n r j ∧
      newAdj (spec.graph n k / 32) s n i j = bitAdj (spec.graph (n+1) h / 32) (v i) (v j) := by
    have pair := each i
    simp only [Bool.and_eq_true] at pair
    exact of_decide_eq_true (List.all_eq_true.mp pair.2 j.val (List.mem_range.mpr lt))
  have sides (i j : Fin (n+1)) :
      (stepVertex spec n r i = stepVertex spec n r j → i.val = j.val) ∧
      newAdj (spec.graph n k / 32) s n i j = bitAdj (spec.graph (n+1) h / 32) (v i) (v j) := by
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · obtain ⟨distinct,rel⟩ := below j i lt
      refine ⟨fun same => (distinct same.symm).elim,?_⟩
      exact (newAdj_swap _ _ _ _ _).trans (rel.trans (bitAdj_swap _ _ _))
    · obtain rfl := Fin.ext eq
      refine ⟨fun _ => rfl,?_⟩
      by_cases a : i.val < n <;> simp [newAdj,bitAdj,a]
    · obtain ⟨distinct,rel⟩ := below i j gt
      exact ⟨fun same => (distinct same).elim,rel⟩
  have inj : Function.Injective v := fun i j eq => Fin.ext ((sides i j).1 (congrArg Fin.val eq))
  let p := Equiv.ofBijective v ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨h,p,valid.1.2,fun i j => (sides i j).2⟩


private theorem complete
    (n : ℕ) : n ≤ 11 → ∀ {W : Type*} [Fintype W] (K : SimpleGraph W),
    Fintype.card W = n → K.CliqueFree 3 → spec.floor n ≤ K.edgeFinset.card →
    (n=11 → K.edgeFinset.card=22 ∧ ∃ x, K.degree x ≤ 3) →
    ∃ (k : Fin (spec.size n)) (f : Fin n ≃ W),
      spec.graph n k % 32 = K.edgeFinset.card ∧
      ∀ i j : Fin n, bitAdj (spec.graph n k / 32) i j = true ↔ K.Adj (f i) (f j) := by
  classical
  induction n with
  | zero =>
    intro _ W _ K sz _ _ _
    have empty := K.card_edgeFinset_le_card_choose_two
    rw [sz] at empty
    refine ⟨⟨0,spec.hasEmpty⟩,Fintype.equivOfCardEq (by simpa using sz.symm),?_,fun i => i.elim0⟩
    rw [show spec.graph 0 (⟨0,spec.hasEmpty⟩ : Fin (spec.size 0)) % 32 = 0 from spec.emptyMass]
    exact Nat.eq_zero_of_le_zero empty |>.symm
  | succ n ih =>
    intro small W _ K sz tri enough last
    have hn : n < 11 := by omega
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨z,zmin⟩ := K.exists_minimal_degree_vertex
    have avg : (n+1)*K.degree z ≤ 2*K.edgeFinset.card := by
      have sum := sum_le_sum (s := (univ : Finset W)) (fun i _ => K.minDegree_le_degree i)
      simpa [zmin,sz,K.sum_degrees_eq_twice_card_edges] using sum
    let S := ({z} : Set W)ᶜ
    let H := K.induce S
    have size : Fintype.card S = n := by
      dsimp only [S]
      rw [Fintype.card_compl_set,sz,Fintype.card_unique]
      omega
    have edges : H.edgeFinset.card = K.edgeFinset.card - K.degree z :=
      (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
    have ht : H.CliqueFree 3 := by
      intro c hc
      obtain ⟨x,y,w,xy,xw,yw,_⟩ := SimpleGraph.is3Clique_iff.mp hc
      exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
        (show K.Adj x.val y.val ∧ K.Adj x.val w.val ∧ K.Adj y.val w.val from ⟨xy,xw,yw⟩))
    have lastDegree (eq : n=10) : K.degree z ≤ 3 := by
      obtain ⟨x,hx⟩ := (last (by omega)).2
      exact (zmin ▸ K.minDegree_le_degree x).trans hx
    have enoughH : spec.floor n ≤ H.edgeFinset.card := by
      rw [edges]
      by_cases eq : n=10
      · subst eq
        have m := (last rfl).1
        have dz := lastDegree rfl
        change 19 ≤ _
        omega
      · exact floor_delete (by omega) enough avg
    obtain ⟨k,f,mass,model⟩ := ih (by omega) H size ht enoughH (by omega)
    obtain ⟨s,hs,bits⟩ := census_mask (fun i : Fin n => K.Adj z (f i).val)
    let lab : Fin (n+1) → W := Fin.lastCases z (fun i => (f i).val)
    have onto : Function.Surjective lab := by
      intro w
      by_cases zw : w=z
      · exact ⟨Fin.last n,by simp [lab,zw]⟩
      · have ws : w ∈ S := by simpa [S] using zw
        obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
        exact ⟨i.castSucc,by simpa [lab] using congrArg Subtype.val eq⟩
    let e := Equiv.ofBijective lab ((Fintype.bijective_iff_surjective_and_card lab).mpr ⟨onto,by simp [sz]⟩)
    have relation (i j : Fin (n+1)) :
        newAdj (spec.graph n k / 32) s n i j = true ↔ K.Adj (lab i) (lab j) := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨b,rfl⟩ | rfl
      · simpa [newAdj,lab,H] using model a b
      · simpa [newAdj,lab,K.adj_comm] using bits a
      · simpa [newAdj,lab] using bits b
      · simp [newAdj,lab]
    let A := univ.filter fun i : Fin n => K.Adj z (f i).val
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
    have d : maskDegree n s = K.degree z := by
      have point (i : Fin n) : (s.testBit i.val).toNat = if K.Adj z (f i).val then 1 else 0 := by
        by_cases h : K.Adj z (f i).val
        · simp [h,(bits i).mpr h]
        · have no : s.testBit i.val = false := by simpa using mt (bits i).mp h
          simp [h,no]
      rw [mask_degree_sum]; simp_rw [point]
      rw [sum_boole]
      change A.card = K.degree z
      simpa using congrArg Finset.card cover
    have added : spec.graph n k % 32 + maskDegree n s = K.edgeFinset.card := by
      have diff := mass.trans edges
      rw [diff,d,Nat.sub_add_cancel (K.degree_le_card_edgeFinset (v := z))]
    have ind : maskIndependent n (spec.graph n k / 32) s = true := by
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
      have ij := (model ⟨i,ib⟩ ⟨j,by omega⟩).mp (by simpa using yes)
      exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(bits ⟨i,ib⟩).mp si,(bits ⟨j,by omega⟩).mp sj,ij⟩)
    have can : admits spec n (spec.graph n k) s = true := by
      simp only [admits,Bool.and_eq_true,decide_eq_true_eq,added]
      exact ⟨⟨enough,fun eq => (last (by change n = 10 at eq; omega)).1,d ▸ avg⟩,ind⟩
    have step : ∃ (h : Fin (spec.size (n+1))) (p : Fin (n+1) ≃ Fin (n+1)),
        spec.graph (n+1) h % 32 = spec.graph n k % 32 + maskDegree n s ∧
        ∀ i j : Fin (n+1), newAdj (spec.graph n k / 32) s n i j =
          bitAdj (spec.graph (n+1) h / 32) (p i) (p j) := by
      by_cases terminal : n=10
      · subst terminal
        by_cases low : maskDegree 10 s ≤ 2
        · have target := added.trans (last rfl).1
          obtain ⟨h,p,weight,rel⟩ := low_degree_extension (originalParent k) s hs low target ind
          exact ⟨h,p,weight.trans target.symm,rel⟩
        · have dz := lastDegree rfl
          have ds : maskDegree 10 s = 3 := by omega
          have hmin (w : W) : 3 ≤ K.degree w := by
            have cmp := K.minDegree_le_degree w
            omega
          apply three_or_early_expand 10 k s (valid 10 (by decide) k) hs can
          change (decide (maskDegree 10 s = 3) && _) = true
          apply Bool.and_eq_true_iff.mpr
          refine ⟨decide_eq_true ds,?_⟩
          apply List.all_eq_true.mpr
          intro i hi
          apply decide_eq_true
          let u : Fin (10+1) := ⟨i,List.mem_range.mp hi⟩
          have unit (j : Fin (10+1)) :
              (newAdj (spec.graph 10 k / 32) s 10 i j.val).toNat =
                if K.Adj (e u) (e j) then 1 else 0 := by
            have er := relation u j
            change newAdj (spec.graph 10 k / 32) s 10 i j.val = true ↔ K.Adj (e u) (e j) at er
            cases h : newAdj (spec.graph 10 k / 32) s 10 i j.val
            · simp [show ¬ K.Adj (e u) (e j) by simpa [h] using er]
            · simp [er.mp h]
          rw [rowDegree_sum]
          simp_rw [unit]
          rw [e.sum_comp (fun w => if K.Adj (e u) w then (1:ℕ) else 0),sum_boole]
          have neighbors : (univ.filter fun w => K.Adj (e u) w) = K.neighborFinset (e u) := by ext w; simp
          rw [neighbors,K.card_neighborFinset_eq_degree]
          exact hmin _
      · apply three_or_early_expand n k s (valid n hn k) hs can
        simp [extra,terminal]
    obtain ⟨h,p,weight,mapped⟩ := step
    refine ⟨h,p.symm.trans e,weight.trans added,fun i j => ?_⟩
    have eq := mapped (p.symm i) (p.symm j)
    rw [p.apply_symm_apply,p.apply_symm_apply] at eq
    rw [← eq]
    exact relation _ _

/-- Completeness of the shared table whenever the minimum degree is at most three. -/
theorem classify_small_degree {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (tri : K.CliqueFree 3) (edges : K.edgeFinset.card = 22)
    (small : ∃ x, K.degree x ≤ 3) :
    ∃ (k : Fin 698) (f : Fin 11 ≃ W), ∀ i j : Fin 11, bitAdj (packedGraphValue childGraphBits k / 32) i j = true ↔ K.Adj (f i) (f j) := by
  obtain ⟨k,f,_,model⟩ := complete 11 (by decide) K sz tri edges.ge (fun _ => ⟨edges,small⟩)
  exact ⟨k,f,model⟩

#print axioms classify_small_degree
end Erdos23Residual22Census
