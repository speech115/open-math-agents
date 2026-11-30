import ResolutionNormalization

/-! A reduction of resolution to the normal surface and threefold cases. -/

namespace ResolutionSurfaceThreefoldSplit

open AlgebraicGeometry CategoryTheory

universe u

/-- Normalize the input and stratify the nonsmooth locus of the normal model.
In dimension at most two the reduced locus is already finite étale. In
dimension three it has dimension at most one and its own reduced nonsmooth
locus is finite étale. -/
def H1 : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s]
    [IsSeparated s], topologicalKrullDim X ≤ 3 →
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : IsFinite f), IsIntegral Y ∧ IsProper f ∧
      Scheme.BirationalOver f (𝟙 X) ∧ (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) ∧
      topologicalKrullDim Y ≤ 3 ∧
      ∃ (C : Scheme.{u}) (i : C ⟶ Y) (_ : IsClosedImmersion i), IsReduced C ∧
        Set.range i = ((f ≫ s).smoothLocus : Set Y)ᶜ ∧ topologicalKrullDim C ≤ 1 ∧
        (topologicalKrullDim Y ≤ 2 → IsFinite (i ≫ f ≫ s) ∧ Etale (i ≫ f ≫ s)) ∧
        ∃ (D : Scheme.{u}) (j : D ⟶ C), IsClosedImmersion j ∧ IsReduced D ∧
          Set.range j = ((i ≫ f ≫ s).smoothLocus : Set C)ᶜ ∧
          IsFinite (j ≫ i ≫ f ≫ s) ∧ Etale (j ≫ i ≫ f ≫ s)

/-- Resolve the normal surface case with a finite étale reduced singular locus. -/
def H2 : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (Y : Scheme.{u})
    (t : Y ⟶ Spec (.of k)) [IsIntegral Y] [LocallyOfFiniteType t] [QuasiCompact t]
    [IsSeparated t], (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
    topologicalKrullDim Y ≤ 2 → ∀ (C : Scheme.{u}) (i : C ⟶ Y) [IsClosedImmersion i],
    IsReduced C → Set.range i = (t.smoothLocus : Set Y)ᶜ →
    IsFinite (i ≫ t) → Etale (i ≫ t) → Scheme.HasResolution t

/-- Resolve a normal threefold with a reduced singular locus of dimension
at most one whose own reduced nonsmooth locus is finite étale. -/
def H3 : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (Y : Scheme.{u})
    (t : Y ⟶ Spec (.of k)) [IsIntegral Y] [LocallyOfFiniteType t] [QuasiCompact t]
    [IsSeparated t], (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
    2 < topologicalKrullDim Y → topologicalKrullDim Y ≤ 3 →
    ∀ (C : Scheme.{u}) (i : C ⟶ Y) [IsClosedImmersion i], IsReduced C →
    Set.range i = (t.smoothLocus : Set Y)ᶜ → topologicalKrullDim C ≤ 1 →
    ∀ (D : Scheme.{u}) (j : D ⟶ C), IsClosedImmersion j → IsReduced D →
    Set.range j = ((i ≫ t).smoothLocus : Set C)ᶜ →
    IsFinite (j ≫ i ≫ t) → Etale (j ≫ i ≫ t) → Scheme.HasResolution t

theorem main : H1.{u} → H2.{u} → H3.{u} →
    type_of% @AlgebraicGeometry.resolution_of_singularities_of_topologicalKrullDim_le_three.{u} := by
  intro models surfaces threefolds k _ _ X s _ _ _ _ dim
  obtain ⟨Y, f, hf, hY, hp, bir, normal, dimY, C, i, hi, hC, locus, dimC, small,
    D, j, hj, hD, points, fin, et⟩ := models k X s dim
  have resolves : Scheme.HasResolution (f ≫ s) := by
    by_cases h : topologicalKrullDim Y ≤ 2
    · exact surfaces k Y (f ≫ s) normal h C i hC locus (small h).1 (small h).2
    · exact threefolds k Y (f ≫ s) normal (lt_of_not_ge h) dimY C i hC locus dimC
        D j hj hD points fin et
  obtain ⟨W, g, hW, hg, smooth, birW⟩ := resolves
  have compOver : Scheme.BirationalOver (g ≫ f) f := by
    obtain ⟨e, he⟩ := birW
    refine ⟨e, ?_⟩
    simpa [Scheme.PartialIso.IsOver, Category.assoc] using congrArg (fun a => a ≫ f) he
  exact ⟨W, g ≫ f, hW, inferInstance, by simpa using smooth, compOver.trans bir⟩

/-- The normalization and both bounds on singular loci supply the entire
first hypothesis at the universe of the original scheme. -/
theorem normal_model_exists : H1.{u} := by
  intro k _ _ X s _ _ _ _ dim
  obtain ⟨Y,f,hf,hY,hp,normal,dimY,bir,dimBad⟩ :=
    ResolutionNormalization.model_smooth_in_codimension_one s 1 dim
  let t := f ≫ s
  let Z : TopologicalSpace.Closeds Y := ⟨_, t.smoothLocus.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hC : IsReduced I.subscheme := ResolutionLocusDimension.vanishing_subscheme_reduced Z
  refine ⟨Y,f,hf,hY,hp,bir,normal,dimY.trans dim,I.subscheme,I.subschemeι,inferInstance,
    hC,I.range_subschemeι,dimBad,?_,?_⟩
  · intro h
    have hzero := ResolutionLocusDimension.nonsmooth_dimension_normal t normal 0 h
    obtain ⟨_,_,fin,et⟩ := ResolutionNormalization.finite_etale_of_dimension_zero
      (I.subschemeι ≫ t) hzero
    exact ⟨fin,et⟩
  · let g := I.subschemeι ≫ t
    let S : TopologicalSpace.Closeds I.subscheme := ⟨_,g.smoothLocus.isOpen.isClosed_compl⟩
    let J := Scheme.IdealSheafData.vanishingIdeal S
    have hD : IsReduced J.subscheme := ResolutionLocusDimension.vanishing_subscheme_reduced S
    have hzero := ResolutionLocusDimension.nonsmooth_dimension_reduced g 0 dimBad
    obtain ⟨_,_,fin,et⟩ := ResolutionNormalization.finite_etale_of_dimension_zero
      (J.subschemeι ≫ g) hzero
    exact ⟨J.subscheme,J.subschemeι,inferInstance,hD,J.range_subschemeι,fin,et⟩

/-- Only the two normal cases remain as mathematical hypotheses. -/
theorem of_normal_surface_and_threefold : H2.{u} → H3.{u} →
    type_of% @AlgebraicGeometry.resolution_of_singularities_of_topologicalKrullDim_le_three.{u} :=
  main normal_model_exists

#print axioms main
#print axioms normal_model_exists
#print axioms of_normal_surface_and_threefold

end ResolutionSurfaceThreefoldSplit
