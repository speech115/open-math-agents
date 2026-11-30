import OMAReductions.R_PartitionParity_ono_swaminathan_odd_bound_R1
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
Algebra at the infinity cusp for Ono, *Parity of the partition function*,
Lemma 3.4 and Section 3.4, https://uva.theopenscholar.com/files/ken-ono/files/126.pdf.
The holomorphic lift and the spanning assertion for level six are separate inputs.
-/

namespace PartitionFiniteTest

open Finset Nat NumberField PowerSeries
open scoped PowerSeries

variable {R : Type*} [CommRing R]

/-- With A = E₄³ and δ = Δ, this is δ^deg(P) P(A/δ) without division. -/
noncomputable def correction (P : Polynomial R) (A δ : R⟦X⟧) : R⟦X⟧ :=
  ∑ i ∈ range (P.natDegree + 1), C (P.coeff i) * A^i * δ^(P.natDegree-i)

theorem correction_isUnit {P : Polynomial R} (hP : P.Monic) {A δ : R⟦X⟧}
    (hA : constantCoeff A = 1) (hδ : constantCoeff δ = 0) :
    IsUnit (correction P A δ) := by
  apply isUnit_iff_constantCoeff.mpr
  suffices constantCoeff (correction P A δ) = 1 by rw [this]; exact isUnit_one
  rw [correction, sum_range_succ, map_add, map_sum]
  simp only [map_mul, constantCoeff_C, map_pow, hA, hδ, one_pow, mul_one,
    Nat.sub_self, pow_zero, hP.coeff_natDegree]
  have hz : (∑ i ∈ range P.natDegree, P.coeff i * (0:R)^(P.natDegree-i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hlt := mem_range.mp hi
    simp [zero_pow (by omega : P.natDegree - i ≠ 0)]
  rw [hz, zero_add]

/-- Every unit preserves the complete initial zero coefficient segment. -/
theorem unit_prefix {U : R⟦X⟧} (hu : IsUnit U) (f : R⟦X⟧) (B : ℕ) :
    (∀ n ≤ B, coeff n (U*f) = 0) ↔ ∀ n ≤ B, coeff n f = 0 := by
  simpa only [X_pow_dvd_iff, Nat.lt_succ_iff] using
    (hu.dvd_mul_left (a := (PowerSeries.X : R⟦X⟧)^(B+1)) (b := f))

/-- A family with pivot 1 in degree i, and zero below it, has an exact
coefficient test on its span through the last pivot. -/
theorem triangular_prefix {B : ℕ} (v : ℕ → R⟦X⟧)
    (before : ∀ i ≤ B, ∀ n < i, coeff n (v i) = 0)
    (pivot : ∀ i ≤ B, coeff i (v i) = 1)
    (a : ℕ → R) (hz : ∀ n ≤ B, coeff n (∑ i ∈ range (B+1), C (a i) * v i) = 0) :
    ∀ i ≤ B, a i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    specialize hz i hi
    simp only [map_sum, coeff_C_mul] at hz
    rw [sum_eq_single i] at hz
    · simpa [pivot i hi] using hz
    · intro j hj hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [ih j hlt (hlt.le.trans hi)]
      · simp [before j (by simpa using hj) i hgt]
    · simp [mem_range, hi]

/-- A normalized local parameter has the form XV, V(0)=1. The functions
u (XV)^i have the required pivots for any u with u(0)=1. -/
theorem parameter_prefix {u V : R⟦X⟧} (hu : constantCoeff u = 1)
    (hV : constantCoeff V = 1) (B : ℕ) (a : ℕ → R)
    (hz : ∀ n ≤ B, coeff n (∑ i ∈ range (B+1), C (a i) * (u*(X*V)^i)) = 0) :
    (∑ i ∈ range (B+1), C (a i) * (u*(X*V)^i)) = 0 := by
  have hf (i : ℕ) : u*(X*V)^i = (u*V^i)*X^i := by rw [mul_pow]; ring
  have ha := triangular_prefix (fun i ↦ u*(X*V)^i)
    (fun i _ n hn ↦ X_pow_dvd_iff.mp (hf i ▸ dvd_mul_left _ _) n hn)
    (fun i _ ↦ by
      rw [hf, show coeff i ((u*V^i)*X^i) = coeff 0 (u*V^i) by
        simpa using coeff_mul_X_pow (u*V^i) i 0]
      simp [coeff_zero_eq_constantCoeff, hu, hV]) a hz
  exact sum_eq_zero fun i hi ↦ by simp [ha i (by simpa using hi)]

noncomputable def lambert (D : ℕ) : (ZMod 2)⟦X⟧ :=
  mk fun n ↦ ∑ m ∈ n.divisors, if m.Coprime 6 ∧ (n/m).Coprime D then
    (partitionNumber ((D*m^2+1)/24) : ZMod 2) else 0

noncomputable def cutoff (D : ℕ) [Fact (Irreducible (Polynomial.X^2 + Polynomial.C (D : ℚ)))] : ℕ :=
  12 * classNumber (AdjoinRoot (Polynomial.X^2 + Polynomial.C (D : ℚ))) + 2

/-- A concrete sufficient condition for the exact desk target: the corrected
expansion is a bounded polynomial in a normalized parameter times u. -/
theorem h2_of_parameter_expansions
    (h : ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 →
      ∀ [Fact (Irreducible (Polynomial.X^2 + Polynomial.C (D : ℚ)))],
      ∃ (P : Polynomial (ZMod 2)) (A δ u V : (ZMod 2)⟦X⟧) (a : ℕ → ZMod 2),
        P.Monic ∧ constantCoeff A = 1 ∧ constantCoeff δ = 0 ∧
        constantCoeff u = 1 ∧ constantCoeff V = 1 ∧
        correction P A δ * lambert D =
          ∑ i ∈ range (cutoff D + 1), C (a i) * (u*(X*V)^i)) :
    OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1.H2 := by
  intro D hD hsq hmod hI
  let _ := hI
  obtain ⟨P,A,δ,u,V,a,hP,hA,hδ,hu,hV,heq⟩ := h D hD hsq hmod
  dsimp only
  intro hz n
  have hunit := correction_isUnit hP hA hδ
  have hf : ∀ n ≤ cutoff D, coeff n (lambert D) = 0 := by
    intro j hj
    simpa only [lambert, coeff_mk] using hz j hj
  have hprod := (unit_prefix hunit (lambert D) (cutoff D)).2 hf
  rw [heq] at hprod
  have hzero := heq.trans (parameter_prefix hu hV _ a hprod)
  have hF : lambert D = 0 := hunit.mul_left_cancel (hzero.trans (mul_zero _).symm)
  have hcoeff := congrArg (coeff (R := ZMod 2) n) hF
  simpa only [lambert, coeff_mk, map_zero] using hcoeff

/-- Euler product at q^d, formed by expansion of Mathlib's pentagonal series. -/
noncomputable def euler (d : ℕ) (hd : d ≠ 0) : (ZMod 2)⟦X⟧ :=
  expand d hd (pentagonalSeries (ZMod 2))

@[simp] theorem euler_const (d : ℕ) (hd : d ≠ 0) : constantCoeff (euler d hd) = 1 := by
  rw [euler, constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply]
  exact (coeff_pentagonalSeries_pentagonal (ZMod 2) 0).trans (by decide)

private theorem double_expand (f : (ZMod 2)⟦X⟧) : expand 2 (by decide) f = f^2 := by
  have h := MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide)
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by ext x; exact ZMod.pow_card x
  unfold expand
  rw [hf, MvPowerSeries.map_id, RingHom.id_apply] at h
  exact h

theorem euler_double (d : ℕ) (hd : d ≠ 0) :
    euler (2*d) (Nat.mul_ne_zero (by decide) hd) = (euler d hd)^2 := by
  rw [euler, expand_mul 2 (by decide) d hd, double_expand]; rfl

/-- The numerator and denominator of η₁¹²η₆²/(η₂⁶η₃⁴) have equal
reductions, and each has constant term 1 after removal of its initial q-power. -/
theorem weight_two_reduction :
    euler 1 (by decide)^12 * euler 6 (by decide)^2 =
    euler 2 (by decide)^6 * euler 3 (by decide)^4 := by
  rw [euler_double 1 (by decide), euler_double 3 (by decide)]
  ring

/-- Unit part of the reduction of the inverse of t₆ in van Ekeren, Möller
and Scheithauer, *Dimension formulae in genus zero*, pp. 15–16. -/
noncomputable def parameterUnit : (ZMod 2)⟦X⟧ :=
  euler 3 (by decide)^9 * (euler 1 (by decide)^3)⁻¹

/-- Cross-multiplied identity for the unit part of η₂η₆⁵/(η₁⁵η₃). -/
theorem parameterUnit_spec :
    parameterUnit * (euler 1 (by decide)^5 * euler 3 (by decide)) =
    euler 2 (by decide) * euler 6 (by decide)^5 := by
  let E := euler 1 (by decide)
  let G := euler 3 (by decide)
  have cancel : E^3 * (E^3)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [E])
  rw [euler_double 1 (by decide), euler_double 3 (by decide)]
  change G^9 * (E^3)⁻¹ * (E^5*G) = E^2 * (G^2)^5
  calc
    _ = (E^3 * (E^3)⁻¹) * (E^2 * (G^2)^5) := by ring
    _ = _ := by rw [cancel, one_mul]

noncomputable def discriminant : (ZMod 2)⟦X⟧ := X * euler 1 (by decide)^24

theorem h2_of_eta_polynomials
    (h : ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 →
      ∀ [Fact (Irreducible (Polynomial.X^2 + Polynomial.C (D : ℚ)))],
      ∃ (P : Polynomial (ZMod 2)) (a : ℕ → ZMod 2), P.Monic ∧
        correction P 1 discriminant * lambert D =
          ∑ i ∈ range (cutoff D + 1), C (a i) * (X*parameterUnit)^i) :
    OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1.H2 := by
  apply h2_of_parameter_expansions
  intro D hD hsq hmod hI
  obtain ⟨P,a,hP,hf⟩ := h D hD hsq hmod
  refine ⟨P,1,discriminant,1,parameterUnit,a,hP,by simp,by simp [discriminant],
    by simp,by simp [parameterUnit, constantCoeff_inv],?_⟩
  simpa using hf

#print axioms correction_isUnit
#print axioms unit_prefix
#print axioms triangular_prefix
#print axioms parameter_prefix
#print axioms h2_of_parameter_expansions
#print axioms euler_double
#print axioms weight_two_reduction
#print axioms parameterUnit_spec
#print axioms h2_of_eta_polynomials

end PartitionFiniteTest
