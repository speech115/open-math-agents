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

/-- A chain in a closed subset ends at a point whose coheight still
contributes to the ambient dimension. -/
theorem closed_dimension_of_coheight {X : Scheme.{u}} {Z : Set X} (hZ : IsClosed Z)
    (c n : ℕ) (hcodim : ∀ x ∈ Z, (c : ℕ∞) ≤ Order.coheight x)
    (hdim : topologicalKrullDim X ≤ ((n+c : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim Z ≤ (n : WithBot ℕ∞) := by
  change Order.krullDim (IrreducibleCloseds Z) ≤ _
  refine iSup_le fun chain => ?_
  let lift := IrreducibleCloseds.map (Subtype.val : Z → X) continuous_subtype_val
  let ambient := chain.map lift (IrreducibleCloseds.map_strictMono_of_isInducing .subtypeVal)
  let W := ambient.last
  let x := irreducibleSetEquivPoints W
  have inside : (W : Set X) ⊆ Z :=
    closure_minimal (fun _ ⟨z, _, h⟩ => h ▸ z.property) hZ
  have hx : x ∈ (W : Set X) := by
    have h := W.isIrreducible.isGenericPoint_genericPoint_closure
    exact W.isClosed.closure_eq ▸ h.mem
  have hc : (c : ℕ∞) ≤ Order.coheight W := by
    rw [← Order.coheight_orderIso irreducibleSetEquivPoints W]
    exact hcodim x (inside hx)
  have hh : (chain.length : ℕ∞) ≤ Order.height W := Order.length_le_height_last (p := ambient)
  let : Nonempty (IrreducibleCloseds X) := ⟨W⟩
  change Order.krullDim (IrreducibleCloseds X) ≤ _ at hdim
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty] at hdim
  have upper : Order.height W + Order.coheight W ≤ ((n+c : ℕ) : ℕ∞) :=
    (le_iSup (fun V : IrreducibleCloseds X => Order.height V + Order.coheight V) W).trans
      (WithBot.coe_le_coe.mp hdim)
  have total := (add_le_add hh hc).trans upper
  have hlen : chain.length + c ≤ n + c := by exact_mod_cast total
  exact_mod_cast Nat.le_of_add_le_add_right hlen

/-- Normality at a point of codimension at most one makes its stalk a principal ideal domain. -/
theorem principal_stalk_of_coheight_le_one {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (x : X) [IsIntegrallyClosed (X.presheaf.stalk x)]
    (hx : Order.coheight x ≤ 1) : IsPrincipalIdealRing (X.presheaf.stalk x) := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx
  have : Ring.DimensionLEOne (X.presheaf.stalk x) := ⟨fun hn hp => hp.isMaximal_of_ne_bot hn⟩
  have : IsDedekindDomain (X.presheaf.stalk x) :=
    { toIsDomain := inferInstance, toIsNoetherian := inferInstance,
      toDimensionLEOne := inferInstance, toIsIntegralClosure := inferInstance }
  infer_instance

/-- When a flat local map carries one maximal ideal onto the other,
its closed fiber is the residue field of the target. Over a perfect
residue field this fiber is formally smooth even in positive relative
transcendence degree. -/
theorem formallySmooth_of_maximalIdeal_map (R S : Type u) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [IsNoetherianRing R] [Algebra.EssFiniteType R S] [Module.Flat R S]
    [PerfectField (IsLocalRing.ResidueField R)]
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S) :
    Algebra.FormallySmooth R S := by
  let F := TensorProduct R (IsLocalRing.ResidueField R) S
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (IsLocalRing.maximalIdeal R)
  have hq : IsField (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) := by
    rw [hm]
    exact Field.toIsField (IsLocalRing.ResidueField S)
  have hf : IsField F := e.symm.toRingEquiv.isField hq
  let : Field F := hf.toField
  have : Algebra.FormallySmooth (IsLocalRing.ResidueField R) F := Algebra.FormallySmooth.of_perfectField
  have : Algebra.FinitePresentation R (Algebra.EssFiniteType.subalgebra R S) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (Algebra.EssFiniteType.submonoid R S)

open Polynomial IsLocalRing in
/-- A local PID essentially of finite type over a perfect field is
formally smooth, including when its residue field is transcendental.
The polynomial uniformizer argument adapts the curve proof of
@theopavlove (Left to Solve, notes 541965 and 541972); the closed-fiber
criterion allows arbitrary residue transcendence degree. -/
theorem formallySmooth_local_pid (k S : Type u) [Field k] [PerfectField k] [CommRing S]
    [IsLocalRing S] [IsDomain S] [IsPrincipalIdealRing S] [Algebra k S]
    [Algebra.EssFiniteType k S] : Algebra.FormallySmooth k S := by
  by_cases field : IsField S
  · let : Field S := field.toField
    exact Algebra.FormallySmooth.of_perfectField
  let t := Submodule.IsPrincipal.generator (maximalIdeal S)
  have ht : Ideal.span {t} = maximalIdeal S := Submodule.IsPrincipal.span_singleton_generator _
  have htmem : t ∈ maximalIdeal S := ht ▸ Ideal.subset_span (Set.mem_singleton t)
  have ht0 : t ≠ 0 := fun h => field (IsLocalRing.isField_iff_maximalIdeal_eq.mpr
    (by simpa [h] using ht.symm))
  have htr : Transcendental k t := fun h => htmem (h.isIntegral.isUnit ht0)
  let B := k[X]
  let : Algebra B S := (aeval (R := k) t).toRingHom.toAlgebra
  have : IsScalarTower k B S := IsScalarTower.of_algebraMap_eq' (aeval (R := k) t).comp_algebraMap.symm
  let p := (maximalIdeal S).under B
  have : p.IsPrime := Ideal.IsPrime.comap _
  have hX : (X : B) ∈ p := by change aeval t X ∈ maximalIdeal S; simpa using htmem
  have : p.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot inferInstance
    (fun e => (Polynomial.X_ne_zero (R := k)) (by rwa [e] at hX))
  let R := Localization.AtPrime p
  have units (x : p.primeCompl) : IsUnit (algebraMap B S x) := not_not.mp x.property
  let g : R →+* S := IsLocalization.lift units
  let : Algebra R S := g.toAlgebra
  have : IsScalarTower B R S :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp units).symm
  have : IsScalarTower k R S := .to₁₃₄ k B R S
  have hBS : Function.Injective (algebraMap B S) := transcendental_iff_injective.mp htr
  have hRS : Function.Injective g := (IsLocalization.lift_injective_iff units).mpr fun _ _ =>
    (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors).eq_iff.trans hBS.eq_iff.symm
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hRS
  have hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p), Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
    rw [← ht, Ideal.span_le, Set.singleton_subset_iff]
    simpa [B, RingHom.algebraMap_toAlgebra] using Ideal.mem_map_of_mem (algebraMap B S) hX
  have : IsLocalHom (algebraMap R S) := ((local_hom_TFAE _).out 2 0).mp hm.le
  have : Algebra.EssFiniteType R S := .of_comp k R S
  have : Algebra.FiniteType k p.ResidueField := .trans (inferInstance : Algebra.FiniteType k B) inferInstance
  have : Module.Finite k p.ResidueField := finite_of_finite_type_of_isJacobsonRing k _
  have : PerfectField p.ResidueField := Algebra.IsAlgebraic.perfectField k
  have : Algebra.FormallySmooth R S := formallySmooth_of_maximalIdeal_map R S hm
  have : Algebra.FormallySmooth B R := .of_isLocalization p.primeCompl
  have : Algebra.FormallySmooth k R := .comp k B R
  exact Algebra.FormallySmooth.comp k R S

/-- Every point of codimension zero or one is smooth if its stalk is
integrally closed and the ground field is perfect. -/
theorem smooth_of_coheight_le_one {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    [IsIntegrallyClosed (X.presheaf.stalk x)] (hx : Order.coheight x ≤ 1) :
    x ∈ f.smoothLocus := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsPrincipalIdealRing (X.presheaf.stalk x) := principal_stalk_of_coheight_le_one x hx
  let K := ((Spec (.of k)).presheaf.stalk (f x)).carrier
  let e : K ≃+* k := by
    change ↑((Spec (.of k)).presheaf.stalk (f x)) ≃+* k
    rw [Subsingleton.elim (f x) (IsLocalRing.closedPoint k)]
    exact (stalkClosedPointIso (.of k)).commRingCatIsoToRingEquiv
  let : Field K := (e.isField (Field.toIsField k)).toField
  have : PerfectField K := PerfectField.of_ringEquiv e.symm
  let : Algebra K (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Algebra.EssFiniteType K (X.presheaf.stalk x) := LocallyOfFiniteType.stalkMap f x
  exact formallySmooth_local_pid K (X.presheaf.stalk x)

/-- In a normal integral variety of dimension at most n+2 over a
perfect field, the nonsmooth locus has dimension at most n. -/
theorem nonsmooth_dimension_normal {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (n : ℕ)
    (hdim : topologicalKrullDim X ≤ ((n+2 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim ((f.smoothLocus : Set X)ᶜ : Set X) ≤ (n : WithBot ℕ∞) := by
  apply closed_dimension_of_coheight f.smoothLocus.isOpen.isClosed_compl 2 n _ hdim
  intro x hx
  have := normal x
  exact (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr
    (lt_of_not_ge fun h => hx (smooth_of_coheight_le_one f x h))

#print axioms smooth_of_coheight_le_one
#print axioms nonsmooth_dimension_normal

#print axioms formallySmooth_local_pid

#print axioms formallySmooth_of_maximalIdeal_map

#print axioms closed_dimension_of_coheight
#print axioms principal_stalk_of_coheight_le_one

#print axioms vanishing_subscheme_reduced
#print axioms reduced_nonsmooth_subscheme
#print axioms nonsmooth_dimension_reduced
#print axioms closed_dimension_drop
#print axioms nonsmooth_dimension

end ResolutionLocusDimension
