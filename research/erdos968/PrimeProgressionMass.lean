import OMAReductions.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Finite character sums and reflected covering classes for Erdős problem 968. -/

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

/- The normalization, gap conversion, unsigned radius lemma, and final indexing
argument below are adapted from the Left to Solve R2 reduction by @yuka30240. -/
private lemma normalized_le_log (n : ℕ) :
    Erdos968.u n ≤ 16 * Real.log (Nat.nth Nat.Prime n) := by
  let p := Nat.nth Nat.Prime n
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hcount : Nat.primeCounting p = n + 1 :=
    Nat.count_nth_succ (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  have hc := Chebyshev.pi_ge p
  rw [div_le_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < p)), hcount] at hc
  push_cast at hc
  have ht := Real.log_le_sub_one_of_pos (show 0 < ((p : ℝ) + 1) / 2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at ht
  have hlo : (0.69 : ℝ) * p ≤ p * Real.log 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
  change (p : ℝ) / (n + 1) ≤ 16 * Real.log p
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hc, ht, hlo, Real.log_two_lt_d9, hp]

private lemma increasing_of_gap (n : ℕ)
    (h : Erdos968.u n < (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n) :
    Erdos968.u n < Erdos968.u (n + 1) := by
  unfold Erdos968.u at h ⊢
  push_cast
  rw [div_lt_iff₀ (by positivity)] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- All other primes lie outside the covered offsets. Primes dividing q are
handled separately, since they need not be coprime to q. -/
private lemma radius_le_prime_dist {q a r p : ℕ} (hq : 0 < q) (hr : r ≤ q)
    (hcover : ∀ d, 0 < d → d ≤ r → ¬ (a + d).Coprime q ∧ ¬ (a + (q - d)).Coprime q)
    (hlift : 2 * q ≤ p) (hres : p ≡ a [MOD q])
    {s : ℕ} (hs : s.Prime) (hne : s ≠ p) : r ≤ Nat.dist s p := by
  by_cases hsmall : s ≤ q
  · rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  have hunit := hs.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (by omega))
  by_contra! hclose
  rcases lt_or_gt_of_ne hne with hleft | hright
  · rw [Nat.dist_eq_sub_of_le hleft.le] at hclose
    let d := p - s
    have hd : 0 < d := Nat.sub_pos_of_lt hleft
    have hdr : d ≤ r := hclose.le
    have heq : p + (q - d) = s + q := by dsimp [d] at *; omega
    have hshift := hres.add_right (q - d)
    rw [heq] at hshift
    have hsmod : s ≡ a + (q - d) [MOD q] := by simpa [Nat.ModEq] using hshift
    exact (hcover d hd hdr).2 (hsmod.gcd_eq.symm.trans hunit)
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hright.le] at hclose
    let d := s - p
    have hshift := hres.add_right d
    have heq : p + d = s := by dsimp [d]; omega
    rw [heq] at hshift
    exact (hcover d (Nat.sub_pos_of_lt hright) hclose.le).1 (hshift.gcd_eq.symm.trans hunit)

def Covered (q a r : ℕ) : Prop :=
  ∀ d, 0 < d → d ≤ r → ¬ (a + d).Coprime q ∧ ¬ (a + (q - d)).Coprime q

/-- Negation interchanges the two forbidden offsets. -/
theorem covered_reflect {q a b r : ℕ} (hr : r ≤ q)
    (hb : (b : ZMod q) = -(a : ZMod q)) (hc : Covered q a r) : Covered q b r := by
  intro d hd hdr
  have hneg : ((q - d : ℕ) : ZMod q) = -(d : ZMod q) := by
    rw [Nat.cast_sub (hdr.trans hr), ZMod.natCast_self, zero_sub]
  have hplus : ((b + d : ℕ) : ZMod q) = -((a + (q - d) : ℕ) : ZMod q) := by
    push_cast
    rw [hb, hneg]
    ring
  have hminus : ((b + (q - d) : ℕ) : ZMod q) = -((a + d : ℕ) : ZMod q) := by
    push_cast
    rw [hb, hneg]
    ring
  obtain ⟨h1,h2⟩ := hc d hd hdr
  simp only [← ZMod.isUnit_iff_coprime, hplus, hminus, IsUnit.neg_iff] at *
  exact ⟨h2,h1⟩

/-- Either sign of the lifted residue gives a prime above twice the original
modulus and the same two-sided isolation radius. -/
theorem lifted_pair_isolated {q a r p : ℕ} (hq : 6 ≤ q) (ha : a < q)
    (hr : r ≤ q) (hc : Covered q a r)
    (hp : p ≡ a + 2*q [MOD q^2] ∨ p ≡ q^2 - (a + 2*q) [MOD q^2]) :
    2*q ≤ p ∧ ∀ s : ℕ, s.Prime → s ≠ p → r ≤ Nat.dist s p := by
  have hlarge : 6*q ≤ q^2 := by nlinarith [Nat.mul_le_mul_right q hq]
  have hsum : a + 2*q + (q^2 - (a + 2*q)) = q^2 := by omega
  have hqmod : q ∣ q^2 := dvd_pow_self q (by decide)
  have ra : a + 2*q ≡ a [MOD q] := by simp [Nat.ModEq]
  have rb : q^2 - (a + 2*q) ≡ q-a [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sub (by omega), Nat.cast_sub ha.le]
    push_cast
    simp
  have ref : ((q-a : ℕ) : ZMod q) = -(a : ZMod q) := by
    rw [Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]
  rcases hp with h | h
  · have hmin := h.symm.le_of_lt_add (show a + 2*q < p + q^2 by omega)
    exact ⟨by omega, fun _ hs hn => radius_le_prime_dist (by omega) hr hc
      (by omega) ((h.of_dvd hqmod).trans ra) hs hn⟩
  · have hmin := h.symm.le_of_lt_add (show q^2 - (a + 2*q) < p + q^2 by omega)
    exact ⟨by omega, fun _ hs hn => radius_le_prime_dist (by omega) hr (covered_reflect hr ref hc)
      (by omega) ((h.of_dvd hqmod).trans rb) hs hn⟩

#print axioms covered_reflect
#print axioms lifted_pair_isolated

/-- The analytic condition is restricted to square moduli and lifted
representatives of two-sided covered classes. -/
def LiftedEstimate (L : ℕ) : Prop :=
  ∀ (q a r : ℕ) [NeZero q], 6 ≤ q → a < q → a.Coprime q → r ≤ q → Covered q a r →
    ((32 * L + 1 : ℕ) : ℝ) * Real.log q ≤ r →
    let m := q^2
    let X := m^L
    (m.totient : ℝ) * (2 * Real.sqrt X * Real.log X) <
      2 * (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q^2) => χ.Even),
        χ ((a + 2*q : ℕ) : ZMod (q^2))⁻¹ * twist χ X).re

/-- Conditional reduction of the exact upstream target. The only analytic
input beyond the existing covering is the finite even-character estimate. -/
theorem increasing_triples_of_even_estimate
    (hcovering : OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R2.H1)
    (hEstimate : ∃ L, LiftedEstimate L) :
    type_of% @Erdos968.erdos_968.variants.infinite_increasingTriples := by
  obtain ⟨L, estimate⟩ := hEstimate
  apply Set.infinite_of_forall_exists_gt
  intro N
  let P := Nat.nth Nat.Prime
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨q, hlarge, a, r, ha, hu, hr, hlength, hc⟩ :=
    hcovering (32 * L + 1) (max 6 (P (N + 1)))
  have hq : 6 ≤ q := (le_max_left _ _).trans hlarge
  let : NeZero q := ⟨by omega⟩
  have hlargeSq : 6*q ≤ q^2 := by nlinarith [Nat.mul_le_mul_right q hq]
  have hcLift : (a + 2*q).Coprime (q^2) := by
    apply Nat.Coprime.pow_right
    simpa using hu
  have hneg : ((q^2 - (a + 2*q) : ℕ) : ZMod (q^2)) = -((a+2*q : ℕ) : ZMod (q^2)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have hne : ¬ a + 2*q ≡ q^2 - (a + 2*q) [MOD q^2] := by
    intro he
    change (a + 2*q) % (q^2) = (q^2 - (a + 2*q)) % (q^2) at he
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he
    omega
  obtain ⟨p, hp, hclass, hbound⟩ := prime_of_even_twists hcLift hneg hne
    (Nat.one_le_pow _ _ (by positivity)) (estimate q a r hq ha hu hr hc hlength)
  obtain ⟨hmin, hsep'⟩ := lifted_pair_isolated hq ha hr hc hclass
  have hsep {s : ℕ} := hsep' s
  have hscale := Real.log_le_log (by exact_mod_cast hp.pos)
    (show (p : ℝ) ≤ ((q : ℝ) ^ 2) ^ L by exact_mod_cast hbound)
  rw [Real.log_pow, Real.log_pow] at hscale
  push_cast at hlength hscale
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hwide : 16 * Real.log p < r := by nlinarith only [hlength, hscale, hlog]
  let k := Nat.count Nat.Prime p
  have hk : P k = p := Nat.nth_count hp
  have hNk : N + 1 < k := by
    apply hmono.lt_iff_lt.mp
    rw [hk]
    have := (le_max_right 6 (P (N + 1))).trans hlarge
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hmid : P (n + 1) = p := by simpa only [hn] using hk
  have hleft : P n < p := by
    rw [← hmid]
    exact hmono (Nat.lt_succ_self n)
  have hright : p < P (n + 2) := by
    rw [← hmid]
    exact hmono (Nat.lt_succ_self (n + 1))
  have hleftGap := hsep (Nat.prime_nth_prime n) hleft.ne
  have hrightGap := hsep (Nat.prime_nth_prime (n + 2)) hright.ne'
  rw [Nat.dist_eq_sub_of_le hleft.le] at hleftGap
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hright.le] at hrightGap
  have hlogLeft := Real.log_le_log (by exact_mod_cast (Nat.prime_nth_prime n).pos)
    (show (P n : ℝ) ≤ p by exact_mod_cast hleft.le)
  have h1 : (r : ℝ) ≤ (p : ℝ) - P n := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show r + P n ≤ p by omega)
  have h2 : (r : ℝ) ≤ (P (n + 2) : ℝ) - p := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show r + p ≤ P (n + 2) by omega)
  refine ⟨n, ⟨increasing_of_gap n ?_, increasing_of_gap (n + 1) ?_⟩, by omega⟩
  · change Erdos968.u n < (P (n + 1) : ℝ) - P n
    rw [hmid]
    linarith [show Erdos968.u n ≤ 16 * Real.log (P n) from normalized_le_log n]
  · change Erdos968.u (n + 1) < (P (n + 2) : ℝ) - P (n + 1)
    have hu : Erdos968.u (n + 1) ≤ 16 * Real.log (P (n + 1)) := normalized_le_log _
    rw [hmid] at hu ⊢
    linarith

#print axioms increasing_triples_of_even_estimate
end PrimeProgressionMass
