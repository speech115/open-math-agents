import Mathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open Topology

namespace ResolutionLocusDimension

/-- A closed subset missing part of every irreducible component loses one dimension.
The empty subset is included, with dimension bottom. -/
theorem closed_dimension_drop {X : Type*} [TopologicalSpace X]
    {Z : Set X} (hZ : IsClosed Z)
    (misses : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ Z) (n : ℕ)
    (hdim : topologicalKrullDim X ≤ (↑(n+1) : WithBot ℕ∞)) :
    topologicalKrullDim Z ≤ (n : WithBot ℕ∞) := by
  change Order.krullDim (IrreducibleCloseds Z) ≤ _
  refine iSup_le fun chain => ?_
  let lift := IrreducibleCloseds.map (Subtype.val : Z → X) continuous_subtype_val
  let ambient := chain.map lift (IrreducibleCloseds.map_strictMono_of_isInducing .subtypeVal)
  have inside : (ambient.last : Set X) ⊆ Z := by
    change closure (Subtype.val '' (chain.last : Set Z)) ⊆ Z
    exact closure_minimal (fun _ ⟨x, _, h⟩ => h ▸ x.property) hZ
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    _ ambient.last.isIrreducible
  let component : IrreducibleCloseds X := ⟨C, hC.1, isClosed_of_mem_irreducibleComponents _ hC⟩
  have below : ambient.last < component := by
    apply lt_of_le_of_ne hsub
    intro he
    rw [he] at inside
    exact misses C hC inside
  have bound := (Order.LTSeries.length_le_krullDim (ambient.snoc component below)).trans hdim
  change ((chain.length+1 : ℕ) : WithBot ℕ∞) ≤ ↑(n+1) at bound
  have len : chain.length + 1 ≤ n + 1 := by exact_mod_cast bound
  exact_mod_cast Nat.le_of_succ_le_succ len

/-- Over a perfect field, generic smoothness supplies the proper closed subset. -/
theorem nonsmooth_dimension {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (n : ℕ) (hdim : topologicalKrullDim X ≤ (↑(n+1) : WithBot ℕ∞)) :
    topologicalKrullDim ((f.smoothLocus : Set X)ᶜ : Set X) ≤ (n : WithBot ℕ∞) := by
  apply closed_dimension_drop f.smoothLocus.isOpen.isClosed_compl _ n hdim
  intro C hC covered
  rw [irreducibleComponents_eq_singleton, mem_singleton_iff] at hC
  subst C
  obtain ⟨x, hx⟩ := f.dense_smoothLocus_of_perfectField.nonempty
  exact covered (mem_univ x) hx

/-- The same bound for reduced, possibly reducible, finite-type schemes. -/
theorem nonsmooth_dimension_reduced {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsReduced X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (n : ℕ) (hdim : topologicalKrullDim X ≤ (↑(n+1) : WithBot ℕ∞)) :
    topologicalKrullDim ((f.smoothLocus : Set X)ᶜ : Set X) ≤ (n : WithBot ℕ∞) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : IsNoetherian X := ⟨⟩
  apply closed_dimension_drop f.smoothLocus.isOpen.isClosed_compl _ n hdim
  intro C hC covered
  obtain ⟨U, hU, hne, hsub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  obtain ⟨x, hxu, hxs⟩ := f.dense_smoothLocus_of_perfectField.inter_open_nonempty U hU hne
  exact covered (hsub hxu) hxs

/-- Equip a closed set with its reduced induced scheme structure. -/
theorem vanishing_subscheme_reduced {X : Scheme.{u}} (Z : Closeds X) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  apply (IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
  intro U
  apply (affine_isReduced_iff _).mpr
  change _root_.IsReduced (Γ(X, U.1) ⧸ I.ideal U)
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  exact PrimeSpectrum.isRadical_vanishingIdeal _

/-- Realize the entire nonsmooth locus by a reduced closed immersion of
strictly lower dimension, suitable as the input of the same construction. -/
theorem reduced_nonsmooth_subscheme {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsReduced X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (n : ℕ) (hdim : topologicalKrullDim X ≤ (↑(n+1) : WithBot ℕ∞)) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X), IsClosedImmersion i ∧ IsReduced Y ∧
      Set.range i = (f.smoothLocus : Set X)ᶜ ∧ topologicalKrullDim Y ≤ (n : WithBot ℕ∞) := by
  let Z : Closeds X := ⟨_, f.smoothLocus.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  exact ⟨I.subscheme, I.subschemeι, inferInstance, vanishing_subscheme_reduced Z,
    I.range_subschemeι, nonsmooth_dimension_reduced f n hdim⟩

#print axioms vanishing_subscheme_reduced
#print axioms reduced_nonsmooth_subscheme
#print axioms nonsmooth_dimension_reduced
#print axioms closed_dimension_drop
#print axioms nonsmooth_dimension

end ResolutionLocusDimension
