import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP

open Finset ArithmeticFunction
namespace PrimeProgressionMass

noncomputable def mass (q a X : ℕ) : ℝ :=
  ∑ n ∈ (Ioc 0 X).filter (fun n => n ≡ a [MOD q]), vonMangoldt n

theorem prime_of_mass {q a X : ℕ}
    (h : Chebyshev.psi X - Chebyshev.theta X < mass q a X) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ p ≤ X := by
  by_contra! absent
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  apply h.not_ge
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpI, hpmod⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpI, fun hprime =>
      (absent p hprime hpmod).not_ge (mem_Ioc.mp hpI).2⟩
  · intro n _ _
    exact vonMangoldt_nonneg

theorem least_prime_of_mass
    (estimate : ∃ L : ℕ, ∀ q a : ℕ, 2 ≤ q → a.Coprime q →
      2 * Real.sqrt (q ^ L : ℕ) * Real.log (q ^ L : ℕ) < mass q a (q^L)) :
    ∃ L : ℕ, ∀ q a : ℕ, 2 ≤ q → a.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ p ≤ q ^ L := by
  obtain ⟨L, h⟩ := estimate
  refine ⟨L, fun q a hq ha => prime_of_mass ?_⟩
  have hX : 1 ≤ (q^L : ℕ) := Nat.one_le_pow _ _ (by omega)
  exact (Chebyshev.psi_sub_theta_le (by exact_mod_cast hX)).trans_lt (h q a hq ha)

#print axioms prime_of_mass
#print axioms least_prime_of_mass

/-- The finite character twist of the von Mangoldt sum. -/
noncomputable def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 X, χ n * (vonMangoldt n : ℂ)

theorem weighted_sum_eq {q a : ℕ} [NeZero q] (ha : a.Coprime q) (X : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * twist χ X) =
    (q.totient : ℂ) * (mass q a X : ℂ) := by
  classical
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  simp only [twist, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
    mass, Complex.ofReal_sum, sum_filter, mul_sum]
  apply sum_congr rfl
  intro n _
  by_cases h : n ≡ a [MOD q]
  · have he := (ZMod.natCast_eq_natCast_iff n a q).mpr h
    simp [he, h]
  · have he := mt (ZMod.natCast_eq_natCast_iff n a q).mp h
    simp [Ne.symm he, h]

open scoped Classical

/-- A lower bound for the principal twist minus the absolute contribution of
the other characters holds simultaneously for all reduced residue classes. -/
theorem principal_sub_error_le {q a : ℕ} [NeZero q] (ha : a.Coprime q) (X : ℕ) :
    (twist (1 : DirichletCharacter ℂ q) X).re -
      ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖twist χ X‖ ≤
    (q.totient : ℝ) * mass q a X := by
  classical
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hi : IsUnit (a : ZMod q)⁻¹ :=
    isUnit_of_dvd_one ⟨_, (ZMod.inv_mul_of_unit _ hu).symm⟩
  have eq := weighted_sum_eq ha X
  rw [← add_sum_erase univ _ (mem_univ (1 : DirichletCharacter ℂ q)),
    MulChar.one_apply hi, one_mul] at eq
  have re := congrArg Complex.re eq
  simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, zero_mul, sub_zero] at re
  rw [← re]
  apply sub_le_iff_le_add.mpr
  rw [add_assoc]
  apply le_add_of_nonneg_right
  rw [← sum_add_distrib]
  apply sum_nonneg
  intro χ _
  have hnorm : ‖χ (a : ZMod q)⁻¹ * twist χ X‖ ≤ ‖twist χ X‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have lower := Complex.re_le_norm (-(χ (a : ZMod q)⁻¹ * twist χ X))
  rw [Complex.neg_re, Complex.mul_re, norm_neg] at lower
  linarith

#print axioms weighted_sum_eq
#print axioms principal_sub_error_le

/-- At one finite height, cancellation in the nonprincipal twists supplies a
prime in every reduced class modulo q. -/
theorem prime_in_each_class {q X : ℕ} [NeZero q] (hX : 1 ≤ X)
    (h : (q.totient : ℝ) * (2 * Real.sqrt X * Real.log X) <
      (twist (1 : DirichletCharacter ℂ q) X).re -
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖twist χ X‖)
    (a : ℕ) (ha : a.Coprime q) : ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ p ≤ X := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have lower := (mul_lt_mul_iff_right₀ hφ).mp (h.trans_le (principal_sub_error_le ha X))
  exact prime_of_mass ((Chebyshev.psi_sub_theta_le (by exact_mod_cast hX)).trans_lt lower)

#print axioms prime_in_each_class

/-- Summing the two reflected residue classes cancels every odd character. -/
theorem reflected_weighted_sum {q a b : ℕ} [NeZero q] (ha : a.Coprime q)
    (href : (b : ZMod q) = -(a : ZMod q)) (X : ℕ) :
    2 * (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.Even),
      χ (a : ZMod q)⁻¹ * twist χ X) =
    (q.totient : ℂ) * ((mass q a X : ℂ) + mass q b X) := by
  classical
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hv : IsUnit (b : ZMod q) := href ▸ hu.neg
  have hinv : (b : ZMod q)⁻¹ = -(a : ZMod q)⁻¹ := by
    calc
      (b : ZMod q)⁻¹ = (b : ZMod q)⁻¹ * ((a : ZMod q) * (a : ZMod q)⁻¹) := by
        rw [ZMod.mul_inv_of_unit _ hu, mul_one]
      _ = -((b : ZMod q)⁻¹ * (b : ZMod q)) * (a : ZMod q)⁻¹ := by rw [href]; ring
      _ = _ := by rw [ZMod.inv_mul_of_unit _ hv]; ring
  rw [mul_add, ← weighted_sum_eq ha, ← weighted_sum_eq ((ZMod.isUnit_iff_coprime b q).mp hv),
    ← sum_add_distrib, hinv, sum_filter, mul_sum]
  apply sum_congr rfl
  intro χ _
  rcases χ.even_or_odd with h | h
  · rw [if_pos h, h.eval_neg]; ring
  · rw [if_neg h.not_even, h.eval_neg]; ring

/-- A proper prime power cannot contribute to two distinct classes.
Consequently the two-class test pays the prime-power error only once. -/
theorem prime_of_pair {q a b X : ℕ} (hd : ¬ a ≡ b [MOD q])
    (h : Chebyshev.psi X - Chebyshev.theta X < mass q a X + mass q b X) :
    ∃ p : ℕ, p.Prime ∧ (p ≡ a [MOD q] ∨ p ≡ b [MOD q]) ∧ p ≤ X := by
  classical
  by_contra! absent
  let A := (Ioc 0 X).filter (fun n => n ≡ a [MOD q])
  let B := (Ioc 0 X).filter (fun n => n ≡ b [MOD q])
  have hd' : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy =>
    hd ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  change Chebyshev.psi X - Chebyshev.theta X <
    (∑ n ∈ A, vonMangoldt n) + ∑ n ∈ B, vonMangoldt n at h
  rw [← sum_union hd', Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  apply h.not_ge
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rcases mem_union.mp hn with hn | hn
    · obtain ⟨hi, hm⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hi, fun hp => (absent n hp (Or.inl hm)).not_ge (mem_Ioc.mp hi).2⟩
    · obtain ⟨hi, hm⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hi, fun hp => (absent n hp (Or.inr hm)).not_ge (mem_Ioc.mp hi).2⟩
  · intro n _ _
    exact vonMangoldt_nonneg

#print axioms reflected_weighted_sum
#print axioms prime_of_pair

/-- An explicit finite criterion using even character twists alone. -/
theorem prime_of_even_twists {q a b X : ℕ} [NeZero q] (ha : a.Coprime q)
    (href : (b : ZMod q) = -(a : ZMod q)) (hd : ¬ a ≡ b [MOD q])
    (hX : 1 ≤ X) (h : (q.totient : ℝ) * (2 * Real.sqrt X * Real.log X) <
      2 * (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.Even),
        χ (a : ZMod q)⁻¹ * twist χ X).re) :
    ∃ p : ℕ, p.Prime ∧ (p ≡ a [MOD q] ∨ p ≡ b [MOD q]) ∧ p ≤ X := by
  have heq := congrArg Complex.re (reflected_weighted_sum ha href X)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    Complex.add_re, show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl,
    zero_mul, sub_zero] at heq
  rw [heq] at h
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  exact prime_of_pair hd ((Chebyshev.psi_sub_theta_le (by exact_mod_cast hX)).trans_lt
    ((mul_lt_mul_iff_right₀ hφ).mp h))

#print axioms prime_of_even_twists
end PrimeProgressionMass
