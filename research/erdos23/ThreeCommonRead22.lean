import ThreeCommonTable22

open Finset SimpleGraph
namespace Erdos23AdjacentNine.ThreeCommonRead22
open ThreeCommonCore22 (V inner star mem_star)
open ThreeCommonTable22 (subset rowBits basis base_table)
open TwoFivesEdgeCode22 (Pair fixed ordered)

private theorem bits (a b : ℕ) (i j : V) :
    (rowBits a b i).testBit j.val=true ↔
    ((i,j)∈basis ∨ (j,i)∈basis) ∨
    (i=7 ∧ j∈subset a) ∨ (i∈subset a ∧ j=7) ∨
    (i=8 ∧ j∈subset b) ∨ (i∈subset b ∧ j=8) := by
  have cond (h : Prop) [Decidable h] (x : ℕ) :
      (if h then x else 0).testBit j.val=true ↔ h ∧ x.testBit j.val=true := by
    by_cases m : h <;> simp [m]
  have s7 : ∀ k : V,(128:ℕ).testBit k.val=true ↔ k=7 := by decide
  have s8 : ∀ k : V,(256:ℕ).testBit k.val=true ↔ k=8 := by decide
  simp only [rowBits,Nat.testBit_or,Bool.or_eq_true,cond,s7,s8,base_table,subset,mem_filter,mem_univ,true_and]
  tauto

theorem adjacency (K : SimpleGraph V) [DecidableRel K.Adj] {a b : ℕ}
    (eq : ordered K=(basis∪star (subset a) 7)∪star (subset b) 8) (i j : V) :
    K.Adj i j ↔ (rowBits a b i).testBit j.val=true := by
  have dir : K.Adj i j ↔ (i,j)∈ordered K ∨ (j,i)∈ordered K := by
    constructor
    · intro adj
      rcases lt_or_gt_of_ne adj.ne with lt|gt
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,lt,adj⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,gt,adj.symm⟩)
    · rintro (h|h)
      · exact (mem_filter.mp h).2.2
      · exact ((mem_filter.mp h).2.2 : K.Adj j i).symm
  rw [dir,eq,bits]
  simp only [mem_union,mem_star]
  tauto

/-- Bound the mathematical score of any graph reconstructed from the two outside rows
by the bit-mask score on the finite wing table. -/
theorem compare (K : SimpleGraph V) [DecidableRel K.Adj] (s t : Fin 10)
    (eq : ordered K=(basis∪star (subset (ThreeCommonTable22.wing s)) 7)∪star (subset (ThreeCommonTable22.wing t)) 8) :
    (univ.image (fun i => K.neighborFinset i)).card+(TwoFivesTypeCount22.fives K).card≤ThreeCommonTable22.score s t := by
  classical
  let a := ThreeCommonTable22.wing s
  let b := ThreeCommonTable22.wing t
  have adj := adjacency K eq
  have rows : ∀ i : V,K.neighborFinset i=subset (rowBits a b i) := by
    intro i; ext j
    simpa only [K.mem_neighborFinset,subset,mem_filter,mem_univ,true_and] using adj i j
  have nr : (univ.image (fun i => K.neighborFinset i)).card≤(univ.image (rowBits a b)).card := by
    have sub : univ.image (fun i => K.neighborFinset i)⊆(univ.image (rowBits a b)).image subset := by
      intro Y h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ i),(rows i).symm⟩
    exact (card_le_card sub).trans card_image_le
  have present {i j : V} (h : (i,j)∈(basis∪star (subset a) 7)∪star (subset b) 8) : K.Adj i j :=
    (mem_filter.mp (eq.symm ▸ h : (i,j)∈ordered K)).2.2
  have sub : TwoFivesTypeCount22.fives K⊆(ThreeCommonTable22.possible a b).image subset := by
    intro Z hz
    obtain ⟨five,indep⟩ := mem_filter.mp hz
    have baseFree : ∀ z∈basis,z.1∈Z → z.2∉Z := by
      rintro ⟨i,j⟩ h im jm
      exact indep i im j jm (present (mem_union_left _ (mem_union_left _ h)))
    obtain ⟨m,mm,rfl⟩ := mem_image.mp (ThreeCommonTable22.pool_covers (mem_filter.mpr ⟨five,baseFree⟩))
    have outside {v : V} {d : Fin 10} (bit : m.testBit v.val=true)
        (sees : ∀ k∈subset (ThreeCommonTable22.wing d),K.Adj k v) : (m &&& ThreeCommonTable22.wing d)=0 := by
      apply (ThreeCommonTable22.disjoint_masks m mm d).mpr
      apply Finset.disjoint_left.mpr
      intro k km kd
      exact indep k km v (mem_filter.mpr ⟨mem_univ _,bit⟩) (sees k kd)
    have sa : m.testBit 7=true → (m &&& a)=0 := fun hm => outside (v:=7) (d:=s) hm
      (fun k kh => present (mem_union_left _ (mem_union_right _ ((mem_star _ 7 _).mpr ⟨kh,rfl⟩))))
    have sb : m.testBit 8=true → (m &&& b)=0 := fun hm => outside (v:=8) (d:=t) hm
      (fun k kh => present (mem_union_right _ ((mem_star _ 8 _).mpr ⟨kh,rfl⟩)))
    refine mem_image.mpr ⟨m,mem_filter.mpr ⟨mm,?_⟩,rfl⟩
    simp only [ThreeCommonTable22.allows,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
    exact ⟨(Bool.eq_false_or_eq_true (m.testBit 7)).symm.imp_right sa,(Bool.eq_false_or_eq_true (m.testBit 8)).symm.imp_right sb⟩
  exact Nat.add_le_add nr ((card_le_card sub).trans card_image_le)

#print axioms compare
end Erdos23AdjacentNine.ThreeCommonRead22
