import RegularResidual22Data
import Residual22LowDegree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-! Classification of the eleven-vertex, 22-edge triangle-free graphs of maximum degree four. -/
namespace Erdos23Regular22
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

private theorem floor_delete {n m d : ℕ} (hn : n < 11)
    (lo : spec.floor (n+1) ≤ m) (avg : (n+1)*d ≤ 2*m) : spec.floor n ≤ m-d := by
  interval_cases n <;> norm_num [spec,edgeFloor] at lo avg ⊢ <;> omega

private theorem rowDegree_sum (n : ℕ) (f : ℕ → Bool) :
    rowDegree n f = ∑ i : Fin n, (f i.val).toNat := by
  induction n with
  | zero => simp [rowDegree]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,rowDegree,ih]
    rfl

private theorem bounded_expand (C : CensusSpec) (n k s : ℕ) (ok : levelCheck C n k = true)
    (hs : s < 2^n) (can : admits C n (C.graph n k) s = true) (boundNew : degreeBound n (C.graph n k) s = true) :
    ∃ (h : Fin (C.size (n+1))) (p : Fin (n+1) ≃ Fin (n+1)),
      C.graph (n+1) h % 32 = C.graph n k % 32 + maskDegree n s ∧
      ∀ i j : Fin (n+1), newAdj (C.graph n k / 32) s n i j =
        bitAdj (C.graph (n+1) h / 32) (p i) (p j) := by
  change (_ && _) = true at ok
  simp only [Bool.and_eq_true] at ok
  have hit := List.all_eq_true.mp ok.2 s (List.mem_range.mpr hs)
  simp only [can,boundNew,Bool.not_true,Bool.false_or,Bool.or_false] at hit
  obtain ⟨r,member,sm⟩ := List.any_eq_true.mp hit
  have same : stepMask C r = s := beq_iff_eq.mp sm
  have valid := List.all_eq_true.mp ok.1 r member
  simp only [halfStep,Bool.and_eq_true,decide_eq_true_eq,same] at valid
  let h : Fin (C.size (n+1)) := ⟨stepTarget C n r,valid.1.1⟩
  have each (i : Fin (n+1)) := List.all_eq_true.mp valid.2 i.val (List.mem_range.mpr i.isLt)
  have bound (i : Fin (n+1)) : stepVertex C n r i < n+1 := by
    have pair := each i
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pair
    exact pair.1
  let v (i : Fin (n+1)) : Fin (n+1) := ⟨stepVertex C n r i,bound i⟩
  have below (i j : Fin (n+1)) (lt : j.val < i.val) :
      stepVertex C n r i ≠ stepVertex C n r j ∧
      newAdj (C.graph n k / 32) s n i j = bitAdj (C.graph (n+1) h / 32) (v i) (v j) := by
    have pair := each i
    simp only [Bool.and_eq_true] at pair
    exact of_decide_eq_true (List.all_eq_true.mp pair.2 j.val (List.mem_range.mpr lt))
  have sides (i j : Fin (n+1)) :
      (stepVertex C n r i = stepVertex C n r j → i.val = j.val) ∧
      newAdj (C.graph n k / 32) s n i j = bitAdj (C.graph (n+1) h / 32) (v i) (v j) := by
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
    Fintype.card W = n → K.CliqueFree 3 → (∀ x, K.degree x ≤ 4) → spec.floor n ≤ K.edgeFinset.card →
    (n=11 → K.edgeFinset.card=22) →
    ∃ (k : Fin (spec.size n)) (f : Fin n ≃ W),
      spec.graph n k % 32 = K.edgeFinset.card ∧
      ∀ i j : Fin n, bitAdj (spec.graph n k / 32) i j = true ↔ K.Adj (f i) (f j) := by
  classical
  induction n with
  | zero =>
    intro _ W _ K sz _ _ _ _
    have empty := K.card_edgeFinset_le_card_choose_two
    rw [sz] at empty
    refine ⟨⟨0,spec.hasEmpty⟩,Fintype.equivOfCardEq (by simpa using sz.symm),?_,fun i => i.elim0⟩
    rw [show spec.graph 0 (⟨0,spec.hasEmpty⟩ : Fin (spec.size 0)) % 32 = 0 from spec.emptyMass]
    exact Nat.eq_zero_of_le_zero empty |>.symm
  | succ n ih =>
    intro small W _ K sz tri cap enough last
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
    have reduced (w : S) : H.degree w ≤ 4 := by
      let emb := Function.Embedding.subtype (· ∈ S)
      have sub : (H.neighborFinset w).map emb ⊆ K.neighborFinset w.val := by
        intro u hu
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hu
        exact (K.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy)
      exact (show H.degree w ≤ K.degree w.val by simpa [emb] using card_le_card sub).trans (cap w.val)
    obtain ⟨k,f,mass,model⟩ := ih (by omega) H size ht reduced
      (edges ▸ floor_delete hn enough avg) (by omega)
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
      exact ⟨⟨enough,fun eq => last (by change n = 10 at eq; omega),d ▸ avg⟩,ind⟩
    have bounded : degreeBound n (spec.graph n k) s = true := by
      apply List.all_eq_true.mpr
      intro i hi
      apply decide_eq_true
      let u : Fin (n+1) := ⟨i,List.mem_range.mp hi⟩
      have unit (j : Fin (n+1)) :
          (newAdj (spec.graph n k / 32) s n i j.val).toNat =
            if K.Adj (e u) (e j) then 1 else 0 := by
        have er := relation u j
        change newAdj (spec.graph n k / 32) s n i j.val = true ↔ K.Adj (e u) (e j) at er
        cases h : newAdj (spec.graph n k / 32) s n i j.val
        · simp [show ¬ K.Adj (e u) (e j) by simpa [h] using er]
        · simp [er.mp h]
      rw [rowDegree_sum]
      simp_rw [unit]
      rw [e.sum_comp (fun w => if K.Adj (e u) w then (1:ℕ) else 0),sum_boole]
      have neighbors : (univ.filter fun w => K.Adj (e u) w) = K.neighborFinset (e u) := by ext w; simp
      rw [neighbors,K.card_neighborFinset_eq_degree]
      exact cap _
    obtain ⟨h,p,weight,mapped⟩ := bounded_expand spec n k s (valid n hn k) hs can bounded
    refine ⟨h,p.symm.trans e,weight.trans added,fun i j => ?_⟩
    have eq := mapped (p.symm i) (p.symm j)
    rw [p.apply_symm_apply,p.apply_symm_apply] at eq
    rw [← eq]
    exact relation _ _

/-- The two adjacency codes are the two terminal representatives of the bounded census. -/
def regularAdj (k : Fin 2) (i j : Fin 11) : Bool := bitAdj (spec.graph 11 k / 32) i j

theorem regular_classification {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (tri : K.CliqueFree 3) (edges : K.edgeFinset.card = 22)
    (cap : ∀ x, K.degree x ≤ 4) :
    ∃ (k : Fin 2) (f : Fin 11 ≃ W), ∀ i j, regularAdj k i j = true ↔ K.Adj (f i) (f j) := by
  obtain ⟨k,f,_,model⟩ := complete 11 (by decide) K sz tri cap edges.ge (fun _ => edges)
  exact ⟨k,f,model⟩

/-- The edge count forces every degree to be four if the minimum is four. -/
theorem regular_of_lower_bound {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (edges : K.edgeFinset.card = 22) (lo : ∀ x, 4 ≤ K.degree x) :
    ∀ x, K.degree x = 4 := by
  classical
  have sum : (∑ _ : W, (4:ℕ)) = ∑ x : W, K.degree x := by
    simp [K.sum_degrees_eq_twice_card_edges,sz,edges]
  intro x
  exact ((Finset.sum_eq_sum_iff_of_le (fun y _ => lo y)).mp sum x (mem_univ _)).symm

/-- Both terminal codes describe actual graphs with the required parameters. -/
def modelGraph (k : Fin 2) : SimpleGraph (Fin 11) where
  Adj i j := regularAdj k i j = true
  symm := ⟨by
    intro i j h
    exact (bitAdj_swap (spec.graph 11 k / 32) i j).symm.trans h⟩
  loopless := ⟨by intro i; simp [regularAdj,bitAdj]⟩

instance (k : Fin 2) : DecidableRel (modelGraph k).Adj := fun i j =>
  inferInstanceAs (Decidable (regularAdj k i j = true))

theorem model_parameters (k : Fin 2) :
    (modelGraph k).CliqueFree 3 ∧ (modelGraph k).edgeFinset.card = 22 ∧ ∀ i, (modelGraph k).degree i = 4 := by
  have triangles (m : Fin 2) : ∀ i j l : Fin 11,
      regularAdj m i j = true → regularAdj m i l = true → regularAdj m j l = false := by
    fin_cases m <;> decide +kernel
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨i,j,l,ij,il,jl,_⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact Bool.noConfusion ((triangles k i j l ij il).symm.trans jl)
  · fin_cases k <;> decide +kernel

/-- Only the first graph has distinct vertices with identical neighborhoods. -/
theorem models_distinct :
    ¬ ∃ f : Fin 11 ≃ Fin 11, ∀ i j, regularAdj 0 i j = regularAdj 1 (f i) (f j) := by
  have twins : ∀ j, regularAdj 0 1 j = regularAdj 0 2 j := by decide +kernel
  have separate : ∀ i j : Fin 11, (∀ l, regularAdj 1 i l = regularAdj 1 j l) → i = j := by decide +kernel
  rintro ⟨f,rel⟩
  have equal := separate (f 1) (f 2) (fun l => by
    obtain ⟨j,rfl⟩ := f.surjective l
    exact (rel 1 j).symm.trans ((twins j).trans (rel 2 j)))
  exact (by decide : (1 : Fin 11) ≠ 2) (f.injective equal)

#print axioms model_parameters
#print axioms models_distinct

#print axioms regular_classification
#print axioms regular_of_lower_bound
end Erdos23Regular22
