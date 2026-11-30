import FormalConjectures.Wikipedia.LocalUniformization
import Mathlib

/-! A monogenic chart for an Artin–Schreier equation with a simple pole. -/
namespace UniformizationRamified

open IsLocalRing Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- In a monogenic algebra each polynomial reduces to its constant term modulo
the generator. This identifies the prime when its contraction dies modulo x. -/
theorem prime_eq_span (q : Ideal S) (x : S) (hx : x ∈ q)
    (hgen : Function.Surjective (aeval x : R[X] →ₐ[R] S))
    (hcon : ∀ a ∈ q.under R, algebraMap R S a ∈ Ideal.span {x}) :
    q = Ideal.span {x} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  intro b hb
  obtain ⟨f, rfl⟩ := hgen b
  have hf := congrArg (aeval x : R[X] →ₐ[R] S) f.divX_mul_X_add
  simp only [map_add, map_mul, aeval_X, aeval_C] at hf
  rw [← hf] at hb ⊢
  have hc : algebraMap R S (f.coeff 0) ∈ q := (q.add_mem_iff_right (q.mul_mem_left _ hx)).mp hb
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton x)))
    (hcon _ hc)

theorem regular_at_principal_prime {B : Type*} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] (q : Ideal B) [q.IsPrime] (x : B) (hq : q = Ideal.span {x}) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let L := Localization.AtPrime q
  have hm : (maximalIdeal L).IsPrincipal := by
    refine ⟨algebraMap B L x, ?_⟩
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q L]
    exact (congrArg (Ideal.map (algebraMap B L)) hq).trans (by rw [Ideal.map_span, Set.image_singleton])
  have : IsPrincipalIdealRing L :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain L).out 4 0).mp hm
  infer_instance

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem fraction_chart (A : Subalgebra k F) (s : Set F) (hs : s ⊆ A)
    (hgen : IntermediateField.adjoin k s = ⊤) : IsFractionRing A F := by
  have hle := Algebra.adjoin_le (S:=A) hs
  refine ⟨fun y => isUnit_iff_ne_zero.mpr (by
    exact fun h => mem_nonZeroDivisors_iff_ne_zero.mp y.2 (Subtype.ext h)), ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z; exact ⟨(0,1), by simp⟩
    have hmem : z ∈ IntermediateField.adjoin k s := hgen ▸ trivial
    obtain ⟨a,ha,b,hb,he⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
    have hb0 : b ≠ 0 := by intro hb0; simp [hb0] at he; exact hz he
    let b' : A := ⟨b,hle hb⟩
    refine ⟨(⟨a,hle ha⟩,⟨b',mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun hh => hb0 (congrArg Subtype.val hh))⟩),?_⟩
    exact (eq_div_iff hb0).mp he
  · intro a b h; exact ⟨1,by simp [Subtype.ext h]⟩

/-- If t generates the centre on A and u is a unit at that centre, the chart
A[1/y] uniformizes a simple-pole relation t (y^(n+2) - y) = u. -/
theorem uniformize_simple_pole (O : ValuationSubring F) (A : Subalgebra k F)
    [Algebra.FiniteType k A] (hA : ∀ a : A, (a:F) ∈ O) (t u : A)
    (ht : O.centerOn A hA = Ideal.span {t}) (hu : u ∉ O.centerOn A hA)
    (y : F) (n : ℕ) (he : (t:F) * (y^(n+2) - y) = u)
    (hg : IntermediateField.adjoin k (insert y (A : Set F)) = ⊤) :
    O.HasLocalUniformization k := by
  have htq : t ∈ O.centerOn A hA := ht ▸ Ideal.subset_span (Set.mem_singleton t)
  have htv := (O.mem_centerOn_iff A hA t).mp htq
  have hy : 1 < O.valuation y := by
    by_contra! h
    have hyO := (O.valuation_le_one_iff y).mp h
    have hz := (O.valuation_le_one_iff _).mpr (O.sub_mem (O.pow_mem hyO (n+2)) hyO)
    apply hu
    apply (O.mem_centerOn_iff A hA u).mpr
    rw [← he, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hz) htv
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  let x := y⁻¹
  have hxv : O.valuation x < 1 := by simpa [x, map_inv₀] using (inv_lt_one_of_one_lt₀ hy)
  have hxO := (O.valuation_le_one_iff x).mp hxv.le
  let B := Algebra.adjoin A ({x} : Set F)
  let Bk : Subalgebra k F := B.restrictScalars k
  have hsub : ∀ z ∈ B, z ∈ O := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz => simpa only [Set.mem_singleton_iff.mp hz] using hxO
    | algebraMap a => exact hA a
    | add z w _ _ hz hw => exact O.add_mem z w hz hw
    | mul z w _ _ hz hw => exact O.mul_mem z w hz hw
  have hB : ∀ b : Bk, (b:F) ∈ O := fun b => hsub _ b.2
  let q : Ideal B := O.centerOn Bk hB
  have : q.IsPrime := inferInstanceAs (O.centerOn Bk hB).IsPrime
  let z : B := ⟨x, Algebra.self_mem_adjoin_singleton A x⟩
  have hzq : z ∈ q := (O.mem_centerOn_iff Bk hB z).mpr hxv
  have he' : algebraMap A B t = z * (algebraMap A B t * z^n + algebraMap A B u * z^(n+1)) := by
    apply Subtype.ext
    change (t:F) = y⁻¹ * ((t:F) * y⁻¹^n + (u:F) * y⁻¹^(n+1))
    rw [← he]
    simp only [inv_pow, pow_add, pow_one, pow_two]
    field_simp
    ring
  have hq : q = Ideal.span {z} := by
    apply prime_eq_span (R := A) q z hzq
    · intro b
      obtain ⟨f,hf⟩ := Algebra.adjoin_eq_exists_aeval A x b
      exact ⟨f, Subtype.ext ((aeval_subalgebra_coe f B z).trans hf)⟩
    · intro a ha
      have hbase : a ∈ O.centerOn A hA := (O.mem_centerOn_iff A hA a).mpr
        ((O.mem_centerOn_iff Bk hB (algebraMap A B a)).mp ha)
      rw [ht, Ideal.mem_span_singleton] at hbase
      obtain ⟨c,rfl⟩ := hbase
      rw [map_mul, he', Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have : Algebra.FiniteType A B := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton x)
  have hfin : Algebra.FiniteType k B := Algebra.FiniteType.trans (R:=k) (S:=A) (A:=B) inferInstance inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let E := IntermediateField.adjoin k (insert x (A:Set F))
  have hg' : E = ⊤ := by
    apply top_unique
    rw [← hg]
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    rcases ha with ha | ha
    · subst a
      simpa [x] using E.inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_insert x (A:Set F)))
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ha)
  refine ⟨Bk,hB,hfin,fraction_chart Bk _ ?_ hg',regular_at_principal_prime q z hq⟩
  intro a ha
  rcases ha with ha | ha
  · subst a; exact z.property
  · exact B.algebraMap_mem (⟨a,ha⟩ : A)

#print axioms uniformize_simple_pole
end UniformizationRamified
