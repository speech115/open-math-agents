import ResolutionLocusDimension
import FormalConjectures.Wikipedia.ResolutionOfSingularities

/-!
The normalization finiteness, chart descriptions and birationality proofs below
are by @theopavlove, from Left to Solve notes 542783, 542799, 544735, 544740,
544780, 544800 and 544813. The final section applies them to the singular locus.
-/


open Polynomial
open scoped nonZeroDivisors

namespace OMA.ResolutionCurveW8

lemma finite_iterateFrobenius (k A : Type*) [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (p n : ℕ) [ExpChar k p] [ExpChar A p] : (iterateFrobenius A p n).Finite := by
  let f := iterateFrobenius A p n
  let e := iterateFrobeniusEquiv k p n
  have h : f.comp ((algebraMap k A).comp e.symm.toRingHom) = algebraMap k A := by
    ext x
    change (algebraMap k A (e.symm x)) ^ p ^ n = algebraMap k A x
    rw [← map_pow]
    exact congrArg (algebraMap k A) (e.apply_symm_apply x)
  have hf : f.FiniteType := RingHom.FiniteType.of_comp_finiteType
    (h ▸ RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k A))
  apply RingHom.IsIntegral.to_finite _ hf
  intro a
  refine ⟨X ^ (p ^ n) - C a, monic_X_pow_sub_C _ ?_, ?_⟩
  · exact (expChar_pow_pos A p n).ne'
  · simp [f, iterateFrobenius_def]

lemma finite_integralClosure_of_frobenius (A K L : Type*) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Field L] [Algebra A K]
    [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] (p : ℕ) [ExpChar A p] [ExpChar K p] [ExpChar L p]
    (hf : ∀ n, (iterateFrobenius A p n).Finite) : Module.Finite A (integralClosure A L) := by
  let M := separableClosure K L
  let : Algebra A M := Algebra.compHom M (algebraMap A K)
  have : IsScalarTower A K M := .of_algebraMap_eq' rfl
  have : IsScalarTower A M L := IsScalarTower.to₁₃₄ A K M L
  let C := integralClosure A L
  let D := integralClosure A M
  have hD : Module.Finite A D := IsIntegralClosure.finite A K M D
  let n := IsPurelyInseparable.exponent M L
  let F := IsPurelyInseparable.iterateFrobenius M L p (n := n) le_rfl
  have hF (x : L) : algebraMap M L (F x) = x ^ p ^ n :=
    IsPurelyInseparable.algebraMap_iterateFrobenius M p le_rfl x
  let g : C →+* D := (F.comp C.val.toRingHom).codRestrict D.toSubring (by
    rintro ⟨x, hx⟩
    change IsIntegral A (F x)
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A M L) (RingHom.injective (algebraMap M L))).mp
    change IsIntegral A (algebraMap M L (F x))
    rw [hF]
    exact hx.pow _)
  let a : A →+* D := algebraMap A D
  have ha : a.Finite := RingHom.finite_algebraMap.mpr hD
  let φ := a.comp (iterateFrobenius A p n)
  have hφ : φ.Finite := ha.comp (hf n)
  have hg : g.comp (algebraMap A C) = φ := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    change F (algebraMap A L r) = algebraMap A M (r ^ p ^ n)
    apply (algebraMap M L).injective
    rw [hF, ← IsScalarTower.algebraMap_apply, map_pow]
  let m := φ.toAlgebra
  let : Algebra A D := m
  let : Module A D := m.toModule
  have : Module.Finite A D := hφ
  let G : C →ₐ[A] D := ⟨g, DFunLike.congr_fun hg⟩
  exact Module.Finite.of_injective G.toLinearMap (by
    intro x y h
    apply Subtype.ext
    apply F.injective
    exact congrArg (fun d : D => (d : M)) h)

lemma finite_normalization_fractionRing (k A : Type*) [Field k] [PerfectField k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  obtain ⟨s, g, hgi, hgf⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin s) k
  let L := FractionRing A
  let : Algebra R A := g.toRingHom.toAlgebra
  have : Module.Finite R A := hgf
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hgi
  let K := FractionRing R
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : Module.Finite K L := inferInstance
  let p := ringExpChar k
  have : ExpChar R p := expChar_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k R) p
  have : ExpChar K p := expChar_of_injective_algebraMap (IsFractionRing.injective R K) p
  have : ExpChar L p := expChar_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R L) p
  have : Module.Finite R (integralClosure R L) :=
    finite_integralClosure_of_frobenius R K L p fun n => finite_iterateFrobenius k R p n
  let e : integralClosure A L →ₗ[R] integralClosure R L :=
    { toFun := fun x => ⟨x.val, isIntegral_trans (R := R) x.val x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite R (integralClosure A L) :=
    .of_injective e (fun _ _ h => Subtype.ext (congrArg (fun z : integralClosure R L => (z : L)) h))
  exact .of_restrictScalars_finite R A _

lemma finite_normalization (k A L : Type*) [Field k] [PerfectField k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field L] [Algebra A L] [IsFractionRing A L] : Module.Finite A (integralClosure A L) := by
  have := finite_normalization_fractionRing k A
  let e := AlgEquiv.mapIntegralClosure (FractionRing.algEquiv A L)
  exact .of_surjective e.toLinearMap e.surjective

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite IsLocalRing



universe u

noncomputable abbrev genMap (X : Scheme.{u}) [IsIntegral X] : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

instance (X : Scheme.{u}) [IsIntegral X] : QuasiCompact (genMap X) :=
  quasiCompact_iff_forall_isAffineOpen.mpr fun U _ =>
    (Set.toFinite ((genMap X ⁻¹ᵁ U : (Spec X.functionField).Opens) : Set (Spec X.functionField))).isCompact

instance (X : Scheme.{u}) [IsIntegral X] : QuasiSeparated (genMap X) :=
  inferInstanceAs (QuasiSeparated (X.fromSpecStalk (genericPoint X)))

lemma gen_mem {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

lemma gen_preimage_eq_top {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    genMap X ⁻¹ᵁ U = ⊤ := by
  ext z
  have hz : z = closedPoint X.functionField :=
    Subsingleton.elim (α := PrimeSpectrum (↥X.functionField)) _ _
  change genMap X z ∈ U ↔ z ∈ (⊤ : (Spec X.functionField).Opens)
  rw [hz]
  exact ⟨fun _ => trivial, fun _ => by simpa only [genMap, Scheme.fromSpecStalk_closedPoint] using gen_mem U⟩

noncomputable def genSectionsIso {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    Γ(Spec X.functionField, genMap X ⁻¹ᵁ U) ≅ X.functionField :=
  (Spec X.functionField).presheaf.mapIso (eqToIso (gen_preimage_eq_top U).symm).op ≪≫
    Scheme.ΓSpecIso X.functionField

lemma genSectionsIso_comm {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    ((genMap X).app U ≫ (genSectionsIso U).hom : Γ(X,U) ⟶ X.functionField) =
      X.germToFunctionField U := by
  rw [genSectionsIso, Iso.trans_hom, Functor.mapIso_hom]
  change ((X.fromSpecStalk (genericPoint X)).app U ≫ _ : Γ(X,U) ⟶ X.functionField) = _
  rw [Scheme.fromSpecStalk_app (gen_mem U)]
  simp only [Category.assoc, ← Functor.map_comp_assoc]
  let S := Spec X.functionField
  have he : ((homOfLE (le_top : genMap X ⁻¹ᵁ U ≤ ⊤)).op ≫
      (eqToIso (gen_preimage_eq_top U).symm).op.hom : op (⊤ : S.Opens) ⟶ op (⊤ : S.Opens)) = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

noncomputable def genSectionsAlgEquiv {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    letI := ((genMap X).app U).hom.toAlgebra
    Γ(Spec X.functionField, genMap X ⁻¹ᵁ U) ≃ₐ[Γ(X,U)] X.functionField :=
  letI := ((genMap X).app U).hom.toAlgebra
  { (genSectionsIso U).commRingCatIsoToRingEquiv with
    commutes' := fun r => congrArg (fun m : Γ(X,U) ⟶ X.functionField => m.hom r) (genSectionsIso_comm U) }

noncomputable def chartBaseRingHom {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (U : X.Opens) : CommRingCat.of k ⟶ Γ(X,U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U (by simp)

lemma chartBaseRingHom_finiteType {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) :
    (chartBaseRingHom s U).hom.FiniteType := by
  rw [chartBaseRingHom, CommRingCat.hom_comp]
  exact (s.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.finite.finiteType

lemma finite_fromNormalization {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] :
    IsFinite (genMap X).fromNormalization := by
  refine ⟨?_⟩
  intro U hU
  by_cases hne : Nonempty U
  · let A := Γ(X,U)
    let : Algebra k A := (chartBaseRingHom s U).hom.toAlgebra
    have : Algebra.FiniteType k A := chartBaseRingHom_finiteType s hU
    have : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
    have := finite_normalization k A X.functionField
    let : Algebra A Γ(Spec X.functionField, genMap X ⁻¹ᵁ U) := ((genMap X).app U).hom.toAlgebra
    let e := AlgEquiv.mapIntegralClosure (genSectionsAlgEquiv U)
    have h : Module.Finite A (integralClosure A Γ(Spec X.functionField, genMap X ⁻¹ᵁ U)) :=
      .of_surjective e.symm.toLinearMap e.symm.surjective
    rw [(genMap X).fromNormalization_app hU, CommRingCat.hom_comp]
    exact ( (genMap X).normalizationObjIso hU).symm.commRingCatIsoToRingEquiv.finite.comp
      (RingHom.finite_algebraMap.mpr h)
  · have hbot : U = ⊥ := by
      ext x
      exact ⟨fun h => (hne ⟨⟨x,h⟩⟩).elim, fun h => h.elim⟩
    subst U
    let f := ((genMap X).fromNormalization.app ⊥).hom
    have : Subsingleton Γ(X, ⊥) := inferInstance
    have := f.codomain_trivial
    exact RingHom.Finite.of_surjective _ (Function.surjective_to_subsingleton _)

noncomputable def normSectionsIso {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    Γ((genMap X).normalization, (genMap X).fromNormalization ⁻¹ᵁ U) ≅
      .of (integralClosure Γ(X,U) X.functionField) :=
  let := ((genMap X).app U).hom.toAlgebra
  (genMap X).normalizationObjIso hU ≪≫ (AlgEquiv.mapIntegralClosure (genSectionsAlgEquiv U)).toCommRingCatIso

lemma normSectionsIso_comm {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    ((genMap X).fromNormalization.app U ≫ (normSectionsIso hU).hom : Γ(X,U) ⟶ _) =
      CommRingCat.ofHom (algebraMap Γ(X,U) (integralClosure Γ(X,U) X.functionField)) := by
  rw [normSectionsIso, Iso.trans_hom, (genMap X).fromNormalization_app hU, Category.assoc, Iso.inv_hom_id_assoc]
  let := ((genMap X).app U).hom.toAlgebra
  ext1
  apply RingHom.ext
  intro r
  exact AlgEquiv.commutes (AlgEquiv.mapIntegralClosure (genSectionsAlgEquiv U)) r

lemma exists_clear_denominators {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (C : Subalgebra A K) [Module.Finite A C] :
    ∃ a : A, a ≠ 0 ∧ ∀ b : C, ∃ c : A, algebraMap A C c = algebraMap A C a * b := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := C)
  let F : Submodule A C := LinearMap.range (Algebra.linearMap A C)
  have H (i : Fin n) : ∃ b : A⁰, (b : A) • v i ∈ F := by
    obtain ⟨⟨x,b⟩,hb⟩ := IsLocalization.surj A⁰ (v i : K)
    refine ⟨b, x, Subtype.ext ?_⟩
    simpa [Algebra.smul_def, mul_comm] using hb.symm
  choose d hd using H
  let a : A⁰ := ∏ i, d i
  have hgen (i : Fin n) : (a : A) • v i ∈ F := by
    have he : a = (∏ j ∈ (Finset.univ.erase i), d j) * d i :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    rw [he, Submonoid.coe_mul, mul_smul]
    exact F.smul_mem _ (hd i)
  have htop : ⊤ ≤ F.comap ((a : A) • LinearMap.id) := by
    rw [← hv, Submodule.span_le]
    rintro - ⟨i,rfl⟩
    exact hgen i
  refine ⟨a, nonZeroDivisors.coe_ne_zero a, fun b => ?_⟩
  have hh := htop (Submodule.mem_top (x := b))
  change (a : A) • b ∈ F at hh
  simpa [F, Algebra.smul_def] using hh

lemma surjective_away_of_clear {A B A' B' : Type*} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra A A'] [Algebra B B'] (g : A →+* B) (a : A) [IsLocalization.Away a A']
    [IsLocalization.Away (g a) B'] (g' : A' →+* B')
    (hcomp : g'.comp (algebraMap A A') = (algebraMap B B').comp g)
    (h : ∀ b : B, ∃ c : A, g c = g a * b) : Function.Surjective g' := by
  intro z
  obtain ⟨b, ⟨_,n,rfl⟩,hz⟩ := IsLocalization.exists_mk'_eq (.powers (g a)) z
  obtain ⟨c,hc⟩ := h b
  let m : Submonoid.powers a := ⟨a^(n+1), n+1, rfl⟩
  let m' : Submonoid.powers (g a) := ⟨(g a)^(n+1), n+1, rfl⟩
  refine ⟨IsLocalization.mk' A' c m, (IsLocalization.map_units B' m').mul_right_cancel ?_⟩
  have he (x : A) : g' (algebraMap A A' x) = algebraMap B B' (g x) := DFunLike.congr_fun hcomp x
  have hm : algebraMap B B' (m' : B) = g' (algebraMap A A' (m : A)) := by
    rw [he]
    simp [m,m']
  have hspec := IsLocalization.mk'_spec B' b (⟨(g a)^n, n, rfl⟩ : Submonoid.powers (g a))
  rw [hz] at hspec
  calc
    _ = algebraMap B B' (g c) := by rw [hm, ← map_mul, IsLocalization.mk'_spec, he]
    _ = _ := by
      rw [hc, map_mul, show (m' : B) = (g a)^n * g a from pow_succ _ _, map_mul,
        ← mul_assoc, show z * algebraMap B B' (g a ^ n) = _ from hspec, mul_comm]

lemma fromNormalization_app_injective {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    Function.Injective ((genMap X).fromNormalization.app U).hom := by
  have hf : IsFractionRing Γ(X,U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have h := IsFractionRing.injective Γ(X,U) X.functionField
  have hi : Function.Injective (algebraMap Γ(X,U) (integralClosure Γ(X,U) X.functionField)) :=
    Function.Injective.of_comp (f := Subtype.val) h
  have he := normSectionsIso_comm hU
  rw [← CommRingCat.hom_ofHom (algebraMap Γ(X,U) (integralClosure Γ(X,U) X.functionField)), ← he,
    CommRingCat.hom_comp] at hi
  intro a b hab
  apply hi
  simp only [RingHom.comp_apply, hab]

lemma exists_isIso_fromNormalization_restrict {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] :
    ∃ V : X.Opens, Nonempty V ∧ IsIso ((genMap X).fromNormalization ∣_ V) := by
  let n := (genMap X).fromNormalization
  let Y := (genMap X).normalization
  obtain ⟨_, ⟨U, hU, rfl⟩, hη, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have : Nonempty U := ⟨⟨_,hη⟩⟩
  let A := Γ(X,U)
  let C := integralClosure A X.functionField
  let : Algebra k A := (chartBaseRingHom s U).hom.toAlgebra
  have : Algebra.FiniteType k A := chartBaseRingHom_finiteType s hU
  have : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have : Module.Finite A C := finite_normalization k A X.functionField
  obtain ⟨a,ha,hclear⟩ := exists_clear_denominators C
  let V := X.basicOpen a
  have hV : IsAffineOpen V := hU.basicOpen a
  have ha' : algebraMap A X.functionField a ≠ 0 := fun h =>
    ha (IsFractionRing.injective A X.functionField (h.trans (map_zero _).symm))
  have hv : Nonempty V := ⟨⟨genericPoint X, (X.mem_basicOpen _ _ hη).mpr
    (isUnit_iff_ne_zero.mpr ha')⟩⟩
  refine ⟨V,hv,(isIso_morphismRestrict_iff_isIso_app n hV).mpr ?_⟩
  let B := Γ(Y, n ⁻¹ᵁ U)
  let g : A →+* B := (n.app U).hom
  let e := normSectionsIso hU
  have hc (b : B) : ∃ c : A, g c = g a * b := by
    obtain ⟨c,hc⟩ := hclear (e.hom.hom b)
    refine ⟨c, e.commRingCatIsoToRingEquiv.injective ?_⟩
    have hEq (x : A) : e.hom.hom (g x) = algebraMap A C x :=
      congrArg (fun f : A ⟶ CommRingCat.of C => f.hom x) (normSectionsIso_comm hU)
    change e.hom.hom (g c) = e.hom.hom (g a * b)
    rw [map_mul, hEq, hEq]
    exact hc
  let W := Y.basicOpen (g a)
  have hW : W = n ⁻¹ᵁ V := (n.preimage_basicOpen a).symm
  let eW : W ⟶ n ⁻¹ᵁ V := homOfLE hW.le
  let j := Y.presheaf.map eW.op
  have hj : IsIso eW := by
    rw [show eW = eqToHom hW from Subsingleton.elim _ _]
    infer_instance
  have hj' : IsIso j := inferInstanceAs (IsIso (Y.presheaf.map eW.op))
  let sA := (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
  let sB := (Y.presheaf.map (homOfLE (Y.basicOpen_le (g a))).op).hom
  let : Algebra A Γ(X,V) := sA.toAlgebra
  let : Algebra B Γ(Y,W) := sB.toAlgebra
  have : IsLocalization.Away a Γ(X,V) := hU.isLocalization_basicOpen a
  have : IsLocalization.Away (g a) Γ(Y,W) := (hU.preimage n).isLocalization_basicOpen (g a)
  have hcomm : (n.appLE V W hW.le).hom.comp sA = sB.comp g := by
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, n.map_appLE, n.app_eq_appLE, n.appLE_map]
  have hsur := surjective_away_of_clear g a (n.appLE V W hW.le).hom hcomm hc
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨fromNormalization_app_injective hV, ?_⟩
  intro b
  obtain ⟨x,hx⟩ := hsur (j.hom b)
  exact ⟨x, (asIso j).commRingCatIsoToRingEquiv.injective hx⟩

lemma birational_fromNormalization {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s] :
    Scheme.BirationalOver (genMap X).fromNormalization (𝟙 X) := by
  let n := (genMap X).fromNormalization
  obtain ⟨V, hV, hi⟩ := exists_isIso_fromNormalization_restrict s
  let W := n ⁻¹ᵁ V
  let e : W.toScheme ≅ V.toScheme := asIso (n ∣_ V)
  obtain ⟨v⟩ := hV
  let w : W := e.inv v
  refine ⟨{
    source := W
    target := V
    iso := e
    dense_source := W.isOpen.dense ⟨w.val, w.property⟩
    dense_target := V.isOpen.dense ⟨v.val,v.property⟩ }, ?_⟩
  simp [Scheme.PartialIso.IsOver, e, W, n]

end OMA.ResolutionCurveW8

namespace ResolutionNormalization

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace OMA.ResolutionCurveW8
open scoped nonZeroDivisors

/-- Discrete fibers keep a strict specialization chain strict after taking its image. -/
theorem dimension_le_of_locallyQuasiFinite {X Y : Scheme} (f : X ⟶ Y) [LocallyQuasiFinite f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  have mono : StrictMono (fun x : X => f x) := by
    intro a b hab
    have hsp : b ⤳ a := hab.le
    have hle : f a ≤ f b := hsp.map f.continuous
    refine lt_of_le_not_ge hle fun hrev => hab.ne ?_
    have he : f a = f b := (Specializes.antisymm hrev hle).eq
    exact ((f.isDiscrete_preimage_singleton (f b)).eq_of_specializes hsp rfl he).symm
  change Order.krullDim (IrreducibleCloseds X) ≤ Order.krullDim (IrreducibleCloseds Y)
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  exact Order.krullDim_le_of_strictMono _ mono

/-- Every stalk on the function-field normalization is a localization of
the integral closure on an affine chart. -/
theorem normalization_stalk_integrallyClosed {X : Scheme.{u}} [IsIntegral X]
    (y : (genMap X).normalization) :
    IsIntegrallyClosed ((genMap X).normalization.presheaf.stalk y) := by
  let f := (genMap X).fromNormalization
  obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let v : V := ⟨y, hy⟩
  have : Nonempty V := ⟨v⟩
  have : IsFractionRing Γ(X,U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have hC : IsIntegrallyClosed (integralClosure Γ(X,U) X.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension X.functionField
  have : IsIntegrallyClosed Γ((genMap X).normalization,V) :=
    hC.of_equiv (normSectionsIso hU).symm.commRingCatIsoToRingEquiv
  let := (genMap X).normalization.presheaf.algebra_section_stalk v
  have := hV.isLocalization_stalk v
  exact isIntegrallyClosed_of_isLocalization _ _ (hV.primeIdealOf v).asIdeal.primeCompl_le_nonZeroDivisors

/-- The normalization gives a finite proper birational model whose entire
nonsmooth locus has dimension at most n when the input has dimension at most n+2. -/
theorem model_smooth_in_codimension_one {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (n : ℕ) (hdim : topologicalKrullDim X ≤ ((n+2 : ℕ) : WithBot ℕ∞)) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_hf : IsFinite f), IsIntegral Y ∧ IsProper f ∧
      (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) ∧ topologicalKrullDim Y ≤ topologicalKrullDim X ∧
      Scheme.BirationalOver f (𝟙 X) ∧
      topologicalKrullDim (((f ≫ s).smoothLocus : Set Y)ᶜ : Set Y) ≤ (n : WithBot ℕ∞) := by
  let f := (genMap X).fromNormalization
  have : IsFinite f := finite_fromNormalization s
  exact ⟨_, f, inferInstance, inferInstance, inferInstance, normalization_stalk_integrallyClosed,
    dimension_le_of_locallyQuasiFinite f, birational_fromNormalization s,
    ResolutionLocusDimension.nonsmooth_dimension_normal (f ≫ s)
      normalization_stalk_integrallyClosed n ((dimension_le_of_locallyQuasiFinite f).trans hdim)⟩

/-- It suffices to resolve normal threefolds whose nonsmooth points form
a reduced closed subscheme of dimension at most one. The conclusion uses
the catalogue statement at the very same universe as the hypothesis. -/
theorem resolution_of_normal_models (resolve : ∀ (k : Type u) [Field k] [PerfectField k]
    (Y : Scheme.{u}) (t : Y ⟶ Spec (.of k)) [IsIntegral Y]
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t],
    (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) → topologicalKrullDim Y ≤ 3 →
    (∃ (C : Scheme.{u}) (i : C ⟶ Y), IsClosedImmersion i ∧ IsReduced C ∧
      Set.range i = (t.smoothLocus : Set Y)ᶜ ∧ topologicalKrullDim C ≤ 1) →
    Scheme.HasResolution t) :
    type_of% @AlgebraicGeometry.resolution_of_singularities_of_topologicalKrullDim_le_three.{u} := by
  intro k _ _ X s _ _ _ _ hdim
  obtain ⟨Y, f, hf, hY, proper, normal, dimY, birat, dimBad⟩ :=
    model_smooth_in_codimension_one s 1 hdim
  let t := f ≫ s
  let Z : Closeds Y := ⟨_, t.smoothLocus.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have resolves := resolve k Y t normal (dimY.trans hdim)
    ⟨I.subscheme, I.subschemeι, inferInstance, ResolutionLocusDimension.vanishing_subscheme_reduced Z,
      I.range_subschemeι, dimBad⟩
  obtain ⟨W, g, hW, hg, smooth, hbir⟩ := resolves
  have compOver : Scheme.BirationalOver (g ≫ f) f := by
    obtain ⟨e, he⟩ := hbir
    refine ⟨e, ?_⟩
    simpa [Scheme.PartialIso.IsOver, Category.assoc] using congrArg (fun a => a ≫ f) he
  exact ⟨W, g ≫ f, hW, inferInstance, by simpa [t] using smooth, compOver.trans birat⟩


private theorem etale_reduced_finite_algebra (k A : Type*) [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] [Module.Finite k A] [IsReduced A] : Algebra.Etale k A := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  let (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field _
  exact (Algebra.Etale.iff_exists_algEquiv_prod k A).mpr
    ⟨MaximalSpectrum A,inferInstance,(fun m => A ⧸ m.asIdeal),inferInstance,inferInstance,
      (IsArtinianRing.equivPi A).restrictScalars k,fun _ => ⟨inferInstance,inferInstance⟩⟩

private theorem etale_of_finite_reduced_source {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsReduced X] (f : X ⟶ Spec (.of k)) [IsFinite f] : Etale f := by
  wlog hX : ∃ R, X = Spec R generalizing X
  · let affineX : IsAffine X := isAffine_of_isAffineHom f
    have hred : IsReduced (Spec Γ(X, ⊤)) := isReduced_of_isOpenImmersion X.isoSpec.inv
    have : Etale (X.isoSpec.inv ≫ f) := this (X.isoSpec.inv ≫ f) ⟨_,rfl⟩
    simpa using (inferInstance : Etale (X.isoSpec.hom ≫ X.isoSpec.inv ≫ f))
  obtain ⟨R,rfl⟩ := hX
  have : _root_.IsReduced R := (affine_isReduced_iff R).mp inferInstance
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  have hfin := (IsFinite.SpecMap_iff φ).mp inferInstance
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  let := φ.hom.toAlgebra
  have : Module.Finite k R := hfin
  exact etale_reduced_finite_algebra k R

/-- A reduced zero-dimensional scheme of finite type over a perfect field
is finite étale over that field, including when its underlying set is empty. -/
theorem finite_etale_of_dimension_zero {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsReduced X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (hdim : topologicalKrullDim X ≤ 0) :
    Finite X ∧ DiscreteTopology X ∧ IsFinite f ∧ Etale f := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : IsArtinianScheme X :=
    { toIsLocallyArtinian := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  let : LocallyQuasiFinite f := .of_finite_preimage_singleton f (fun _ => Set.toFinite _)
  let : IsFinite f := .of_locallyQuasiFinite f
  exact ⟨inferInstance,inferInstance,inferInstance,etale_of_finite_reduced_source f⟩

/-- A reduced closed subscheme supported on precisely the points where the
given morphism is not smooth, finite étale over the ground field. -/
def HasFiniteEtaleNonsmoothLocus {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : Prop :=
  ∃ (D : Scheme.{u}) (j : D ⟶ X), IsClosedImmersion j ∧ IsReduced D ∧
    Set.range j = (f.smoothLocus : Set X)ᶜ ∧ Finite D ∧ DiscreteTopology D ∧
    IsFinite (j ≫ f) ∧ Etale (j ≫ f)

private theorem finite_etale_nonsmooth_of_dim_zero {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (h : topologicalKrullDim (((f.smoothLocus : Set X)ᶜ) : Set X) ≤ 0) :
    HasFiniteEtaleNonsmoothLocus f := by
  let Z : Closeds X := ⟨_, f.smoothLocus.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hred : IsReduced I.subscheme := ResolutionLocusDimension.vanishing_subscheme_reduced Z
  obtain ⟨hF,hD,hfin,het⟩ := finite_etale_of_dimension_zero (I.subschemeι ≫ f) h
  exact ⟨I.subscheme,I.subschemeι,inferInstance,hred,I.range_subschemeι,hF,hD,hfin,het⟩

/-- The conclusion includes closedness in the ambient scheme, even over a
ground field that is not algebraically closed. -/
theorem HasFiniteEtaleNonsmoothLocus.closed_points {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f] (h : HasFiniteEtaleNonsmoothLocus f) :
    ((f.smoothLocus : Set X)ᶜ).Finite ∧ ∀ x ∉ f.smoothLocus, IsClosed ({x} : Set X) := by
  obtain ⟨D,j,hj,_,hr,hD,hd,_,_⟩ := h
  refine ⟨hr ▸ Set.finite_range _,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := hr.symm.subset hx
  simpa using j.isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := y))

/-- Adjoining one exceptional point at a time to the smooth locus gives
an open cover. Distinct members intersect in precisely the smooth locus,
so a modification which is the identity there has canonical overlaps. -/
theorem HasFiniteEtaleNonsmoothLocus.isolating_cover {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f] (h : HasFiniteEtaleNonsmoothLocus f) :
    ∃ U : ((f.smoothLocus : Set X)ᶜ : Set X) → X.Opens,
      (∀ x, (U x : Set X) = insert x.val (f.smoothLocus : Set X)) ∧
      f.smoothLocus ⊔ iSup U = ⊤ ∧ ∀ x y, x ≠ y → U x ⊓ U y = f.smoothLocus := by
  obtain ⟨hfin,hclosed⟩ := h.closed_points
  have ho (x : X) : IsOpen (insert x (f.smoothLocus : Set X)) := by
    let rest := (insert x (f.smoothLocus : Set X))ᶜ
    have small : rest ⊆ (f.smoothLocus : Set X)ᶜ :=
      fun _ hz hs => hz (Set.mem_insert_of_mem _ hs)
    have cl : IsClosed (⋃ y ∈ rest, ({y} : Set X)) :=
      (hfin.subset small).isClosed_biUnion (fun y hy => hclosed y (small hy))
    rw [Set.biUnion_of_singleton] at cl
    exact isClosed_compl_iff.mp cl
  let U : ((f.smoothLocus : Set X)ᶜ : Set X) → X.Opens :=
    fun x => ⟨_, ho x.val⟩
  refine ⟨U,fun _ => rfl,eq_top_iff.mpr ?_,?_⟩
  · intro z _
    by_cases hz : z ∈ f.smoothLocus
    · exact Or.inl hz
    · exact Or.inr (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨z,hz⟩,Set.mem_insert _ _⟩)
  · intro x y hne
    ext z
    change (z ∈ insert x.val (f.smoothLocus : Set X) ∧
      z ∈ insert y.val (f.smoothLocus : Set X)) ↔ z ∈ f.smoothLocus
    simp only [Set.mem_insert_iff]
    exact ⟨fun ⟨hx,hy⟩ => hx.elim (fun ex => hy.elim
      (fun ey => False.elim (hne (Subtype.ext (ex.symm.trans ey)))) id) id,
      fun hz => ⟨Or.inr hz,Or.inr hz⟩⟩

/-- In dimension at most one, normalization already gives a resolution.
Every point of the normal model has codimension at most one, hence is
smooth over the perfect ground field. -/
theorem resolution_of_dimension_le_one {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (dim : topologicalKrullDim X ≤ 1) : Scheme.HasResolution s := by
  obtain ⟨Y,f,hf,hY,hp,normal,dimY,hbir,_⟩ := model_smooth_in_codimension_one s 0
    (dim.trans (by decide))
  refine ⟨Y,f,hY,hp,Scheme.Hom.smoothLocus_eq_top_iff.mp ?_,hbir⟩
  apply eq_top_iff.mpr
  intro y _
  have := normal y
  apply ResolutionLocusDimension.smooth_of_coheight_le_one (f ≫ s) y
  have bound := dimY.trans dim
  change Order.krullDim (IrreducibleCloseds Y) ≤ 1 at bound
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))] at bound
  exact WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim y).trans bound)

/-- On a normal integral surface of finite type over a perfect field the
reduced nonsmooth locus is finite étale. Dimension at most two suffices. -/
theorem normal_surface_nonsmooth {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (dim : topologicalKrullDim X ≤ 2) :
    HasFiniteEtaleNonsmoothLocus f :=
  finite_etale_nonsmooth_of_dim_zero f
    (ResolutionLocusDimension.nonsmooth_dimension_normal f normal 0 dim)

/-- On the finite proper birational normal model of a threefold the reduced
nonsmooth locus is at most a curve. Its own nonsmooth points, taken with
the reduced structure, form a finite étale scheme over the ground field. -/
theorem threefold_model_with_curve_and_points {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] (dim : topologicalKrullDim X ≤ 3) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_hf : IsFinite f), IsIntegral Y ∧ IsProper f ∧
      Scheme.BirationalOver f (𝟙 X) ∧ (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) ∧
      ∃ (C : Scheme.{u}) (i : C ⟶ Y) (_hi : IsClosedImmersion i), IsReduced C ∧
        Set.range i = ((f ≫ s).smoothLocus : Set Y)ᶜ ∧ topologicalKrullDim C ≤ 1 ∧
        HasFiniteEtaleNonsmoothLocus (i ≫ f ≫ s) := by
  obtain ⟨Y,f,hf,hY,hp,normal,_,hbir,dimBad⟩ := model_smooth_in_codimension_one s 1 dim
  let t := f ≫ s
  let Z : Closeds Y := ⟨_,t.smoothLocus.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hC : IsReduced I.subscheme := ResolutionLocusDimension.vanishing_subscheme_reduced Z
  refine ⟨Y,f,hf,hY,hp,hbir,normal,I.subscheme,I.subschemeι,inferInstance,hC,
    I.range_subschemeι,dimBad,finite_etale_nonsmooth_of_dim_zero _ ?_⟩
  exact ResolutionLocusDimension.nonsmooth_dimension_reduced (I.subschemeι ≫ t) 0 dimBad

#print axioms finite_etale_of_dimension_zero
#print axioms HasFiniteEtaleNonsmoothLocus.isolating_cover
#print axioms HasFiniteEtaleNonsmoothLocus.closed_points
#print axioms resolution_of_dimension_le_one
#print axioms normal_surface_nonsmooth
#print axioms threefold_model_with_curve_and_points

#print axioms resolution_of_normal_models
#print axioms dimension_le_of_locallyQuasiFinite
#print axioms normalization_stalk_integrallyClosed
#print axioms model_smooth_in_codimension_one

end ResolutionNormalization
