import Mathlib

/-!
# An absolute majorant for the Dedekind zeta function

The ideal encoding below is due to @rautej1, from
https://github.com/lefttosolve2/open-math-agents/pull/143891 (Apache-2.0).
We apply it at each norm and then pass from bounded products to the entire
half-plane of absolute convergence. In particular this supplies the Euler
factor comparison requested in hypothesis H2 of PR 116885.
-/

/- The discriminant and scalar gamma-zeta bounds below are from @rautej1, PR 116885,
https://github.com/lefttosolve2/open-math-agents/pull/116885 (Apache-2.0).
They formalize the elementary factors used with Louboutin, Theorem 2,
https://doi.org/10.1006/jnth.2000.2545. -/
namespace SawinScalar.Louboutin
open NumberField
open scoped NumberField

/-- A quadratic extension has enough absolute discriminant to dominate both the
square of its base discriminant and an exponential in the base degree. -/
theorem quadratic_discriminant_ratio (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (hdeg : Module.finrank F K = 2) :
    (3/2 : ℝ) ^ Module.finrank ℚ F ≤ |(discr K : ℝ)| / |(discr F : ℝ)| := by
  let d := Module.finrank ℚ F
  have hd : 0 < d := Module.finrank_pos
  have degree : Module.finrank ℚ K = 2*d := by
    rw [← Module.finrank_mul_finrank ℚ F K, hdeg, Nat.mul_comm]
  have lower := NumberField.abs_discr_ge (K := K) (by omega : 1 < Module.finrank ℚ K)
  rw [degree] at lower
  have scale : (2/3 : ℝ) ^ (2*d) ≤ 4/9 := calc
    _ ≤ (2/3 : ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by norm_num
  have main : ((3/2 : ℝ)^d)^2 ≤ |(discr K : ℝ)| := calc
    _ = (3/2 : ℝ)^(2*d) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ ((2/3 : ℝ)*(3*Real.pi/4))^(2*d) := by
      gcongr
      linarith [Real.pi_gt_three]
    _ = (2/3 : ℝ)^(2*d)*(3*Real.pi/4)^(2*d) := mul_pow _ _ _
    _ ≤ 4/9*(3*Real.pi/4)^(2*d) := mul_le_mul_of_nonneg_right scale (by positivity)
    _ ≤ _ := by exact_mod_cast lower
  have tower := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)
  rw [hdeg] at tower
  have norm_pos : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) := by
    by_contra! h
    have : (discr K).natAbs = 0 := by simpa [Nat.eq_zero_of_le_zero h] using tower
    exact discr_ne_zero K (Int.natAbs_eq_zero.mp this)
  have smaller : (discr F).natAbs ^ 2 ≤ (discr K).natAbs := by
    rw [tower]
    exact Nat.le_mul_of_pos_left _ norm_pos
  have smaller' : |(discr F : ℝ)| ^ 2 ≤ |(discr K : ℝ)| := by
    have cast_abs (v : ℤ) : |(v : ℝ)| = (v.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp only [cast_abs]
    exact_mod_cast smaller
  apply (le_div_iff₀ (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))).mpr
  rcases le_total |(discr F : ℝ)| ((3/2 : ℝ)^d) with h | h
  · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by simpa [sq] using main)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (by simpa [sq] using smaller')

/-- Uniform logarithmic conductor lower bound, including imaginary quadratic fields. -/
theorem cm_log_discriminant_ratio (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    2 * (Module.finrank ℚ (maximalRealSubfield K) : ℝ) / 5 ≤
      Real.log (|(discr K : ℝ)| / |(discr (maximalRealSubfield K) : ℝ)|) := by
  let F := maximalRealSubfield K
  have ratio := quadratic_discriminant_ratio F K (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  have hlog := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 3/2) ratio
  have c : (2/5 : ℝ) ≤ Real.log (3/2) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  change 2 * (Module.finrank ℚ F : ℝ) / 5 ≤ _
  linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (Module.finrank ℚ F) : 0 ≤ (Module.finrank ℚ F : ℝ))]

end SawinScalar.Louboutin

namespace SawinScalar.LouboutinParameter
open Real

theorem value_at_minimizer {a : ℝ} {d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    exp (a*(2*(d:ℝ)/a)/2)/(2*(d:ℝ)/a)^d = (exp 1*a/(2*(d:ℝ)))^d := by
  have h : a*(2*(d:ℝ)/a)/2 = (d:ℝ)*1 := by field_simp
  rw [h, Real.exp_nat_mul, ← div_pow]
  congr 1
  field_simp

end SawinScalar.LouboutinParameter

/- Piecewise elementary estimates for the odd gamma and zeta factors in
Louboutin's explicit bound. The numerical bounds on the four unit intervals
use only convex interpolation and the integral test for the zeta series. -/
namespace SawinScalar.LouboutinChords
open Real Set

theorem tail_decreasing {i t : ℝ} (hi : 0 ≤ i) (hit : i ≤ t) :
    (1+t/2)/(2:ℝ)^t ≤ (1+i/2)/2^i := by
  let u := t-i
  have hu : 0 ≤ u := sub_nonneg.mpr hit
  have hz : 1+u/2 ≤ (2:ℝ)^u := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hl : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Real.add_one_le_exp (log 2*u), mul_nonneg (sub_nonneg.mpr hl) hu]
  have rel : (2:ℝ)^t = 2^i * 2^u := by rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [u]; ring
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)).mpr
  rw [rel]
  have hh : 1+t/2 ≤ (1+i/2)*2^u := calc
    _ ≤ (1+i/2)*(1+u/2) := by dsimp [u] at *; nlinarith [mul_nonneg hi (sub_nonneg.mpr hit)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) i).le]

private theorem chord {A : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) A) {i t lo up : ℝ}
    (hi : 0 ≤ i) (hit : i ≤ t) (hti : t ≤ i+1) (hl : A i ≤ lo) (hu : A (i+1) ≤ up) :
    A t ≤ (i+1-t)*lo + (t-i)*up := by
  have w := hc.2 (show i ∈ Ici 0 from hi) (show i+1 ∈ Ici 0 by exact le_add_of_le_of_nonneg hi zero_le_one)
    (show 0 ≤ i+1-t by linarith) (show 0 ≤ t-i by linarith) (show i+1-t+(t-i)=1 by ring)
  simp only [smul_eq_mul] at w
  have eq : (i+1-t)*i+(t-i)*(i+1) = t := by ring
  rw [eq] at w
  exact w.trans (add_le_add (mul_le_mul_of_nonneg_left hl (by linarith))
    (mul_le_mul_of_nonneg_left hu (by linarith)))

/-- Valid for t from 1 to 5. The input z stands for t ζ(1+t). -/
theorem high_interval {A : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) A)
    (a1 : A 1 ≤ 1/2) (a2 : A 2 ≤ 8/25) (a3 : A 3 ≤ 6/25)
    (a4 : A 4 ≤ 41/200) (a5 : A 5 ≤ 24/125) {t z : ℝ}
    (h1 : 1 ≤ t) (h5 : t ≤ 5) (ha : 0 ≤ A t) (hz : z ≤ t+(1+t/2)/2^t) :
    z*A t ≤ 1 := by
  have piece {i lo up c : ℝ} (hi : 0 ≤ i) (hlo : i ≤ t) (hup : t ≤ i+1)
      (al : A i ≤ lo) (au : A (i+1) ≤ up) (cc : (1+i/2)/2^i=c) (pc : 0 ≤ t+c) :
      z*A t ≤ (t+c)*((i+1-t)*lo+(t-i)*up) := by
    have tail := tail_decreasing hi hlo
    rw [cc] at tail
    exact (mul_le_mul_of_nonneg_right (hz.trans (add_le_add_right tail t)) ha).trans
      (mul_le_mul_of_nonneg_left (chord hc hi hlo hup al au) pc)
  by_cases b2 : t ≤ 2
  · have b := piece (i:=1) (c:=3/4) (by norm_num) h1 (by linarith) a1
      (by norm_num; exact a2) (by norm_num) (by linarith)
    nlinarith [sq_nonneg (t-3/2)]
  by_cases b3 : t ≤ 3
  · have b := piece (i:=2) (c:=1/2) (by norm_num) (by linarith) (by linarith) a2
      (by norm_num; exact a3) (by norm_num) (by linarith)
    nlinarith [sq_nonneg (t-5/2)]
  by_cases b4 : t ≤ 4
  · have b := piece (i:=3) (c:=5/16) (by norm_num) (by linarith) (by linarith) a3
      (by norm_num; exact a4) (by norm_num) (by linarith)
    nlinarith [sq_nonneg (t-4)]
  · have b := piece (i:=4) (c:=3/16) (by norm_num) (by linarith) (by linarith) a4
      (by norm_num; exact a5) (by norm_num) (by linarith)
    nlinarith [sq_nonneg (t-5)]

end SawinScalar.LouboutinChords

namespace SawinScalar.Louboutin

open Set MeasureTheory Filter

/-- The defining Dirichlet series on the real half-line to the right of one. -/
theorem zeta_series {t : ℝ} (ht : 0 < t) :
    (riemannZeta (1+(t:ℂ))).re = ∑' n : ℕ, (n:ℝ)^(-(1+t)) := by
  have hsum : riemannZeta (1+(t:ℂ)) = ((∑' n : ℕ, (n:ℝ)^(-(1+t)) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using ht), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    exact one_div _
  exact congrArg Complex.re hsum

theorem real_zeta_one_le {t : ℝ} (ht : 0 < t) : 1 ≤ (riemannZeta (1+(t:ℂ))).re := by
  rw [zeta_series ht]
  have hsum : Summable (fun n : ℕ => (n:ℝ)^(-(1+t))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa only [Nat.cast_one, Real.one_rpow] using hsum.le_tsum
    (1:ℕ) (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Retain the first two terms of the series and bound its tail by the integral
starting at two. -/
theorem zeta_two_term_bound {t : ℝ} (ht : 0 < t) :
    t * (riemannZeta (1+(t:ℂ))).re ≤ t + (1+t/2)*(2:ℝ)^(-t) := by
  let s := -(1+t)
  have hs : s < -1 := by dsimp [s]; linarith
  have tail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x^s) 2
    (fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (by exact_mod_cast
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hx)) hxy (by linarith))
    (integrableOn_Ioi_rpow_of_lt hs (by norm_num)) (fun x hx => Real.rpow_nonneg (by
      exact le_of_lt (lt_trans (by norm_num : (0:ℝ)<2) hx)) _)
  rw [integral_Ioi_rpow_of_lt hs (by norm_num)] at tail
  have hplus : s+1 = -t := by dsimp [s]; ring
  rw [hplus, neg_div_neg_eq] at tail
  have hsum := (Real.summable_nat_rpow.mpr hs).sum_add_tsum_nat_add 3
  have hzero : (0:ℝ)^s = 0 := Real.zero_rpow (by linarith)
  have htwo : (2:ℝ)^s = (2:ℝ)^(-t)/2 := by
    rw [show s = -t-1 by dsimp [s]; ring, Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [zeta_series ht]
  change t * (∑' n : ℕ, (n:ℝ)^s) ≤ _
  rw [← hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, hzero, Real.one_rpow, zero_add, htwo]
  have bound := (le_div_iff₀ ht).mp tail
  change (∑' n : ℕ, ((n+3:ℕ):ℝ)^s)*t ≤ (2:ℝ)^(-t) at bound
  linarith

end SawinScalar.Louboutin

namespace SawinScalar.Louboutin
open Real Set Filter MeasureTheory
open scoped Interval

/-- The tangent to a negative power lies below its graph on the positive axis. -/
private theorem rpow_tangent {m x p : ℝ} (hm : 0 < m) (hx : 0 < x) (hp : p ≤ 0) :
    (m ^ p * p / m) * x + (m ^ p - (m ^ p * p / m) * m) ≤ x ^ p := by
  have hu := div_pos hx hm
  have support : 1 + (x / m - 1) * p ≤ (x / m) ^ p := by
    rw [Real.rpow_def_of_pos hu]
    have h := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos hu) hp
    linarith [Real.add_one_le_exp (Real.log (x / m) * p)]
  calc
    _ = m ^ p * (1 + (x / m - 1) * p) := by field_simp; ring
    _ ≤ m ^ p * (x / m) ^ p := mul_le_mul_of_nonneg_left support (Real.rpow_nonneg hm.le _)
    _ = _ := by rw [← Real.mul_rpow hm.le hu.le, show m * (x / m) = x by field_simp]

/-- The integral over the unit interval centred at m dominates its midpoint
value because integrating the lower tangent cancels its linear displacement. -/
theorem midpoint_rpow_step {t m : ℝ} (ht : 0 < t) (hm : 1 ≤ m) :
    t * m ^ (-(1+t)) ≤ (m - 1/2) ^ (-t) - (m + 1/2) ^ (-t) := by
  let p := -(1+t)
  let c := m ^ p * p / m
  have edges : m - 1/2 ≤ m + 1/2 := by linarith
  have nonzero : (0:ℝ) ∉ [[m-1/2, m+1/2]] := by
    rw [Set.uIcc_of_le edges]
    intro h
    linarith [h.1]
  have tangent : (∫ x in m-1/2..m+1/2, c*x + (m^p-c*m)) = m^p := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; ring
    · exact (by fun_prop : Continuous (fun x : ℝ => c * x)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  have lower : m^p ≤ ∫ x in m-1/2..m+1/2, x^p := by
    rw [← tangent]
    apply intervalIntegral.integral_mono_on edges
      ((by fun_prop : Continuous (fun x : ℝ => c*x+(m^p-c*m))).intervalIntegrable _ _)
      (intervalIntegral.intervalIntegrable_rpow (Or.inr nonzero))
    intro x hx
    exact rpow_tangent (by linarith) (by linarith [hx.1]) (by dsimp [p]; linarith)
  rw [integral_rpow (Or.inr ⟨by dsimp [p]; linarith, nonzero⟩),
    show p+1 = -t by dsimp [p]; ring] at lower
  have := (le_div_iff_of_neg (neg_neg_of_pos ht)).mp lower
  dsimp [p] at this
  linarith

/-- Summing the centred integrals telescopes to the integral from one half. -/
theorem zeta_midpoint_series {t : ℝ} (ht : 0 < t) :
    t * (∑' n : ℕ, (n:ℝ)^(-(1+t))) ≤ (2:ℝ)^t := by
  let p := -(1+t)
  have hp : p < -1 := by dsimp [p]; linarith
  have hzero : (0:ℝ)^p = 0 := Real.zero_rpow (by linarith)
  have finite_bound (N : ℕ) :
      t * ∑ n ∈ Finset.range (N+1), (n:ℝ)^p ≤
        (1/2:ℝ)^(-t) - ((N:ℝ)+1/2)^(-t) := by
    induction N with
    | zero => simp [hzero]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have step := midpoint_rpow_step ht (m := (n:ℝ)+1) (by
        linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [show (n:ℝ)+1-1/2 = n+1/2 by ring] at step
      push_cast
      exact (add_le_add ih step).trans (by linarith)
  have half : (1/2:ℝ)^(-t) = (2:ℝ)^t := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have summ := (Real.summable_nat_rpow.mpr hp).hasSum.tendsto_sum_nat
  apply le_of_tendsto (tendsto_const_nhds.mul summ)
  apply Eventually.of_forall
  intro N
  cases N with
  | zero => simp; positivity
  | succ n =>
    have rem := Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)+1/2) (-t)
    rw [← half]
    exact (finite_bound n).trans (sub_le_self _ rem)


theorem zeta_midpoint_bound {t : ℝ} (ht : 0 < t) :
    t * (riemannZeta ((1+t:ℝ):ℂ)).re ≤ (2:ℝ)^t := by
  push_cast
  rw [zeta_series ht]
  exact zeta_midpoint_series ht

end SawinScalar.Louboutin

/- Uniform control of the normalized odd gamma–zeta factor on the whole
interval relevant to CM fields. -/
namespace SawinScalar.LouboutinScalar
open Real Set

theorem gamma_bounds :
    let a := fun t : ℝ => π ^ (-t / 2) * Real.Gamma (1 + t / 2)
    ConvexOn ℝ (Set.Ici 0) a ∧ (∀ {t : ℝ}, 0 ≤ t → 0 < a t) ∧
      (∀ {t : ℝ}, t ∈ Set.Icc 0 1 → a t ≤ (2:ℝ)^(-t)) ∧
      a 1 ≤ 1/2 ∧ a 2 ≤ 8/25 ∧ a 3 ≤ 6/25 ∧ a 4 ≤ 41/200 ∧ a 5 ≤ 24/125 :=
by
  let a := fun t : ℝ => π ^ (-t / 2) * Real.Gamma (1 + t / 2)
  have a_pos {t : ℝ} (ht : 0 ≤ t) : 0 < a t :=
    mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by linarith))

  have log_a {t : ℝ} (ht : 0 ≤ t) :
      log (a t) = (-t / 2) * log π + log (Real.Gamma (1 + t / 2)) := by
    dsimp only [a]
    rw [log_mul (rpow_pos_of_pos pi_pos _).ne' (Gamma_pos_of_pos (by linarith)).ne',
      log_rpow pi_pos]

  have logconvex_a : ConvexOn ℝ (Ici 0) (fun t => log (a t)) := by
    refine ⟨convex_Ici _, fun x hx y hy u v hu hv huv => ?_⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    simp only [smul_eq_mul]
    have h₁ : 0 < 1 + x / 2 := by linarith
    have h₂ : 0 < 1 + y / 2 := by linarith
    have hγ := convexOn_log_Gamma.2 h₁ h₂ hu hv huv
    simp only [smul_eq_mul, Function.comp_apply] at hγ
    have hmix : 1 + (u * x + v * y) / 2 = u * (1 + x / 2) + v * (1 + y / 2) := by
      linear_combination -huv
    rw [log_a (by positivity), log_a hx, log_a hy, hmix]
    linarith

  have convex_a : ConvexOn ℝ (Ici 0) a := by
    refine ⟨convex_Ici _, fun x hx y hy u v hu hv huv => ?_⟩
    have hlog := logconvex_a.2 hx hy hu hv huv
    have hexp := convexOn_exp.2 (mem_univ (log (a x))) (mem_univ (log (a y))) hu hv huv
    have huvx : 0 ≤ u * x + v * y := add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
    simpa [smul_eq_mul, exp_log (a_pos hx), exp_log (a_pos hy), exp_log (a_pos huvx)]
      using ((exp_le_exp.mpr hlog).trans hexp)

  have a_zero : a 0 = 1 := by simp [a]

  have a_one : a 1 = 1 / 2 := by
    have hs : 0 < √π := sqrt_pos.mpr pi_pos
    dsimp only [a]
    rw [neg_div, rpow_neg pi_pos.le, ← sqrt_eq_rpow,
      add_comm (1 : ℝ) (1 / 2), Gamma_add_one (by norm_num), Gamma_one_half_eq]
    field_simp

  have a_add_two (t : ℝ) (ht : 0 ≤ t) : a (t + 2) = a t * (1 + t / 2) / π := by
    dsimp only [a]
    rw [show -(t + 2) / 2 = -t / 2 + -1 by ring,
      rpow_add pi_pos, rpow_neg_one,
      show 1 + (t + 2) / 2 = (1 + t / 2) + 1 by ring,
      Gamma_add_one (by linarith)]
    ring

  have a_two : a 2 = 1 / π := by
    simpa [a_zero] using a_add_two 0 (by norm_num)

  have a_three : a 3 = 3 / (4 * π) := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, a_add_two _ (by norm_num), a_one]
    ring

  have a_four : a 4 = 2 / π ^ 2 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, a_add_two _ (by norm_num), a_two]
    field_simp
    ring

  have a_five : a 5 = 15 / (8 * π ^ 2) := by
    rw [show (5 : ℝ) = 3 + 2 by norm_num, a_add_two _ (by norm_num), a_three]
    field_simp
    ring

  have a_le_two_neg {t : ℝ} (ht : t ∈ Icc 0 1) : a t ≤ (2 : ℝ) ^ (-t) := by
    obtain ⟨h₀, h₁⟩ := ht
    have h := logconvex_a.2 (show (0 : ℝ) ∈ Ici 0 by norm_num) (show (1 : ℝ) ∈ Ici 0 by norm_num)
      (show 0 ≤ 1 - t by linarith) h₀ (show 1 - t + t = 1 by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, a_zero, log_one, a_one, one_div, log_inv] at h
    rw [← exp_log (a_pos h₀), rpow_def_of_pos (by norm_num)]
    apply exp_le_exp.mpr
    linarith

  have rational_endpoints :
      a 1 ≤ 1 / 2 ∧ a 2 ≤ 8 / 25 ∧ a 3 ≤ 6 / 25 ∧
      a 4 ≤ 41 / 200 ∧ a 5 ≤ 24 / 125 := by
    have hp : (3.14 : ℝ) < π := pi_gt_d2
    have hp₂ : (3.14 : ℝ)^2 ≤ π^2 := by gcongr
    simp only [a_one, le_refl, true_and, a_two, a_three, a_four, a_five]
    constructor
    · apply (div_le_iff₀ pi_pos).mpr
      linarith
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith
  exact ⟨convex_a, a_pos, a_le_two_neg, rational_endpoints⟩

theorem odd_factor_bound_of_midpoint {t : ℝ} (ht : 0 < t) (h5 : t ≤ 5)
    (mid : t * (riemannZeta (1+(t:ℂ))).re ≤ (2:ℝ)^t) :
    t * ((π ^ (-t/2) * Real.Gamma (1+t/2)) * (riemannZeta (1+(t:ℂ))).re) ≤ 1 := by
  let a := fun u : ℝ => π ^ (-u/2) * Real.Gamma (1+u/2)
  let z := (riemannZeta (1+(t:ℂ))).re
  obtain ⟨conv, pos, small, a1,a2,a3,a4,a5⟩ := gamma_bounds
  have ap : 0 ≤ a t := (pos ht.le).le
  have nonneg : 0 ≤ z := zero_le_one.trans (Louboutin.real_zeta_one_le ht)
  suffices goal : (t*z)*a t ≤ 1 by
    change t*(a t*z) ≤ 1
    linarith only [goal]
  by_cases low : t ≤ 1
  · have v : a t ≤ (2:ℝ)^(-t) := small ⟨ht.le,low⟩
    calc
      (t*z)*a t ≤ (2:ℝ)^t*2^(-t) := mul_le_mul mid v ap (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
  · apply LouboutinChords.high_interval conv a1 a2 a3 a4 a5 (le_of_not_ge low) h5 ap
    simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv] using Louboutin.zeta_two_term_bound ht

end SawinScalar.LouboutinScalar

namespace SawinZeta.PrimePacking
open scoped Classical

/-- Factorization and a distinguishing slot over each prime encode a multiset
as a positive tuple without changing its total weight. -/
theorem pack_positive {A J : Type*} [Fintype J] (p f : A → ℕ) (label : A → J)
    (hp : ∀ x, (p x).Prime) (hf : ∀ x, 0 < f x)
    (unique : ∀ x y, p x = p y → label x = label y → x = y) :
    ∃ e : Multiset A ↪ (J → ℕ), (∀ l j, 0 < e l j) ∧
      ∀ l, ∏ j, e l j = (l.map fun x => (p x)^(f x)).prod := by
  let coord (p f : A → ℕ) (label : A → J) (l : Multiset A) (j : J) : ℕ :=
    (l.map fun x => if label x = j then (p x)^(f x) else 1).prod

  have coord_pos (p f : A → ℕ) (label : A → J) (hp : ∀ x, (p x).Prime)
      (l : Multiset A) (j : J) : 0 < coord p f label l j := by
    induction l using Multiset.induction with
    | empty => simp [coord]
    | cons x l ih =>
      simp only [coord, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
      split <;> positivity [hp x |>.pos]

  have coord_prod (p f : A → ℕ) (label : A → J) (l : Multiset A) :
      ∏ j, coord p f label l j = (l.map fun x => (p x)^(f x)).prod := by
    induction l using Multiset.induction with
    | empty => simp [coord]
    | cons x l ih =>
      simp only [coord, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
      rw [Finset.prod_mul_distrib, ih]
      simp

  have coord_valuation (p f : A → ℕ) (label : A → J) (hp : ∀ x, (p x).Prime)
      (unique : ∀ x y, p x = p y → label x = label y → x = y)
      (l : Multiset A) (x : A) :
      (coord p f label l (label x)).factorization (p x) = l.count x * f x := by
    induction l using Multiset.induction with
    | empty => simp [coord]
    | cons y l ih =>
      have hc : coord p f label (y ::ₘ l) (label x) =
          (if label y = label x then p y ^ f y else 1) * coord p f label l (label x) := by simp [coord]
      rw [hc, Nat.factorization_mul (by split <;> positivity [hp y |>.pos])
        (coord_pos p f label hp l (label x)).ne', Finsupp.add_apply, ih]
      by_cases e : y = x
      · subst y
        simp [Nat.Prime.factorization_pow (hp x), Nat.add_mul, Nat.add_comm]
      · have ene : x ≠ y := Ne.symm e
        by_cases h : label y = label x
        · have hne : p y ≠ p x := fun eq => e (unique y x eq h)
          simp [ene, h, Ne.symm hne, (hp y).factorization_pow]
        · simp [ene, h]

  have coord_injective (p f : A → ℕ) (label : A → J) (hp : ∀ x, (p x).Prime)
      (hf : ∀ x, 0 < f x) (unique : ∀ x y, p x = p y → label x = label y → x = y) :
      Function.Injective (coord p f label) := by
    intro l m heq
    apply Multiset.ext.mpr
    intro x
    have h := congrArg (fun a : J → ℕ => (a (label x)).factorization (p x)) heq
    change (coord p f label l (label x)).factorization (p x) =
      (coord p f label m (label x)).factorization (p x) at h
    simp only [coord_valuation p f label hp unique] at h
    exact Nat.eq_of_mul_eq_mul_right (hf x) h
  exact ⟨⟨coord p f label, coord_injective p f label hp hf unique⟩,
    coord_pos p f label hp, coord_prod p f label⟩

end SawinZeta.PrimePacking

namespace SawinZeta
open NumberField UniqueFactorizationMonoid
open scoped NumberField Classical

/-- A norm-preserving injection of the nonzero integral ideals into ordered positive
integer tuples with one entry for each degree of the number field. -/
theorem exists_ideal_norm_encoding (F : Type*) [Field F] [NumberField F] :
    ∃ e : { I : Ideal (𝓞 F) // I ≠ ⊥ } ↪ (Fin (Module.finrank ℚ F) → ℕ),
      (∀ I j, 0 < e I j) ∧ ∀ I, ∏ j, e I j = Ideal.absNorm I.val := by
  let PrimeIdeal := { P : Ideal (𝓞 F) // Prime P }
  let primeFiber (p : ℕ) := (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)

  /- Enumerate the primes above each rational prime among at most `[F:ℚ]` slots. -/
  let fiberSlot (p : ℕ) (hp : p.Prime) :
      primeFiber p ↪ Fin (Module.finrank ℚ F) := by
    let : Fact p.Prime := ⟨hp⟩
    have h := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p:ℤ)}) (𝓞 F)
    rw [RingOfIntegers.rank] at h
    have hc : Fintype.card (primeFiber p) ≤ Module.finrank ℚ F := by
      rw [← h, ← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun q _ => Nat.mul_pos
        (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ))
    exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hc)

  let ratPrime (P : PrimeIdeal) : ℕ := (P.val.under ℤ).absNorm

  have ratPrime_prime (P : PrimeIdeal) : (ratPrime P).Prime := by
    let : P.val.IsPrime := Ideal.isPrime_of_prime P.property
    let : NeZero P.val := ⟨P.property.ne_zero⟩
    exact Nat.absNorm_under_prime P.val

  let asOver (P : PrimeIdeal) : primeFiber (ratPrime P) :=
    ⟨P.val, Ideal.isPrime_of_prime P.property, Int.liesOver_span_absNorm P.val⟩

  let slot (P : PrimeIdeal) := fiberSlot _ (ratPrime_prime P) (asOver P)

  have slot_unique (P Q : PrimeIdeal) (hpp : ratPrime P = ratPrime Q)
      (hslot : slot P = slot Q) : P = Q := by
    have recover {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (A : primeFiber p) (B : primeFiber q)
        (he : p = q) (hs : fiberSlot p hp A = fiberSlot q hq B) : A.val = B.val := by
      subst q
      exact congrArg Subtype.val ((fiberSlot p hp).injective hs)
    exact Subtype.ext <| recover (ratPrime_prime P) (ratPrime_prime Q) (asOver P) (asOver Q) hpp hslot

  let degreeAt (P : PrimeIdeal) := P.val.inertiaDeg ℤ

  have degreeAt_pos (P : PrimeIdeal) : 0 < degreeAt P := by
    let : P.val.IsPrime := Ideal.isPrime_of_prime P.property
    exact P.val.inertiaDeg_pos ℤ

  have norm_atom (P : PrimeIdeal) : (ratPrime P)^(degreeAt P) = P.val.absNorm := by
    let : P.val.IsPrime := Ideal.isPrime_of_prime P.property
    let : P.val.LiesOver (Ideal.span {((ratPrime P : ℕ) : ℤ)}) := Int.liesOver_span_absNorm P.val
    exact Ideal.pow_inertiaDeg _ _

  let primeFactors (I : Ideal (𝓞 F)) : Multiset (PrimeIdeal) :=
    (normalizedFactors I).attach.map fun P => ⟨P.val, prime_of_normalized_factor _ P.property⟩

  have factor_ideals (I : Ideal (𝓞 F)) :
      (primeFactors I).map Subtype.val = normalizedFactors I := by
    simp [primeFactors]

  have recover_ideal {I : Ideal (𝓞 F)} (hne : I ≠ ⊥) :
      ((primeFactors I).map Subtype.val).prod = I := by
    rw [factor_ideals]
    exact associated_iff_eq.mp (prod_normalizedFactors hne)
  obtain ⟨encode,positive,product_eq⟩ := SawinZeta.PrimePacking.pack_positive
    ratPrime degreeAt slot ratPrime_prime degreeAt_pos slot_unique
  let e : { I : Ideal (𝓞 F) // I ≠ ⊥ } ↪ (Fin (Module.finrank ℚ F) → ℕ) :=
    ⟨fun I => encode (primeFactors I.val), by
      intro I J h
      have he := encode.injective h
      apply Subtype.ext
      rw [← recover_ideal I.property, ← recover_ideal J.property, he]⟩
  refine ⟨e, fun I j => positive _ j, ?_⟩
  intro I
  change ∏ j, encode (primeFactors I.val) j = _
  rw [product_eq]
  simp_rw [norm_atom]
  have product := congrArg Ideal.absNorm (recover_ideal I.property)
  simpa only [map_multiset_prod, Multiset.map_map, Function.comp_def] using product

end SawinZeta

namespace SawinZeta
open NumberField Finset Module
open scoped Classical NumberField
noncomputable section

/-- Number of integral ideals with a specified absolute norm. -/
def idealCount (F : Type*) [Field F] [NumberField F] (n : ℕ) :=
  Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}

/-- The number of ordered positive d-tuples whose product is n. -/
def divisorCount (d n : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin d => Icc 1 n)).filter fun v => ∏ i, v i = n).card

theorem idealCount_le_box (F : Type*) [Field F] [NumberField F] (n N : ℕ)
    (hn : 0<n) (hN : n≤N) : idealCount F n ≤
    ((Fintype.piFinset (fun _ : Fin (finrank ℚ F) => Icc 1 N)).filter
      fun v => ∏ i, v i = n).card := by
  classical
  obtain ⟨e, positive, norm_eq⟩ := exists_ideal_norm_encoding F
  let IType := {I : Ideal (𝓞 F) // Ideal.absNorm I = n}
  let box := (Fintype.piFinset (fun _ : Fin (finrank ℚ F) => Icc 1 N)).filter
    fun v => ∏ i, v i = n
  let nz (I : IType) : {I : Ideal (𝓞 F) // I ≠ ⊥} :=
    ⟨I.val, fun h => hn.ne' (I.prop.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h))⟩
  let f (I : IType) : box := ⟨e (nz I), by
    have eq : ∏ i, e (nz I) i = n := (norm_eq _).trans I.prop
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun j => mem_Icc.mpr ⟨positive _ j,?_⟩),eq⟩
    exact (single_le_prod' (fun i _ => positive (nz I) i) (mem_univ j)).trans (eq.le.trans hN)⟩
  have inj : Function.Injective f := by
    intro I J eq
    apply Subtype.ext
    exact congrArg (fun A : {I : Ideal (𝓞 F) // I ≠ ⊥} => A.val) (e.injective (congrArg Subtype.val eq))
  simpa only [Nat.card_eq_finsetCard,idealCount,IType,box] using Nat.card_le_card_of_injective f inj

theorem idealCount_le_divisorCount (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (hn : 0<n) : idealCount F n ≤ divisorCount (finrank ℚ F) n :=
  idealCount_le_box F n n hn le_rfl

/-- A finite, multiplicatively weighted Euler majorant. The weights at zero
and at one are specified by the hypotheses. -/
theorem weighted_prefix (F : Type*) [Field F] [NumberField F] (N : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0≤w n) (zero : w 0=0) (one : w 1=1)
    (mult : ∀ a b, w (a*b)=w a*w b) :
    ∑ n ∈ range N, (idealCount F n:ℝ)*w n ≤ (∑ n ∈ Icc 1 N, w n)^finrank ℚ F := by
  classical
  let d := finrank ℚ F
  let S := Fintype.piFinset (fun _ : Fin d => Icc 1 N)
  let prod (v : Fin d → ℕ) := ∏ i, v i
  let hom : ℕ →* ℝ := ⟨⟨w,one⟩,mult⟩
  calc
    _ ≤ ∑ n ∈ range N, ∑ v ∈ S with prod v = n, w n := by
      apply sum_le_sum
      intro n hn
      by_cases h0 : n=0
      · simp [h0,zero]
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast idealCount_le_box F n N (Nat.pos_of_ne_zero h0) (mem_range.mp hn).le) (hw n)
    _ = ∑ v ∈ S with prod v ∈ range N, w (prod v) :=
      sum_fiberwise_eq_sum_filter' S (range N) prod w
    _ ≤ ∑ v ∈ S, w (prod v) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => hw _)
    _ = _ := by
      rw [sum_pow']
      apply sum_congr rfl
      intro v _
      exact map_prod hom v univ

private theorem zeta_real_series (s : ℝ) (hs : 1<s) :
    (riemannZeta (s:ℂ)).re = ∑' n : ℕ, (n:ℝ)^(-s) := by
  have eq : riemannZeta (s:ℂ) = ((∑' n : ℕ, (n:ℝ)^(-s) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Real.rpow_neg (Nat.cast_nonneg _),Complex.ofReal_inv,Complex.ofReal_cpow (Nat.cast_nonneg _)]
    simp
  exact congrArg Complex.re eq

private theorem power_prefix (F : Type*) [Field F] [NumberField F] (s : ℝ) (hs : 1<s) (N : ℕ) :
    ∑ n ∈ range N, (idealCount F n:ℝ)*(n:ℝ)^(-s) ≤
      (riemannZeta (s:ℂ)).re^finrank ℚ F := by
  let w (n : ℕ) := (n:ℝ)^(-s)
  have nonneg (n) : 0≤w n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have sm : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  have initial :=  weighted_prefix F N w nonneg (by simp [w,Real.zero_rpow (by linarith : -s ≠ 0)])
    (by simp [w]) (fun a b => by simp [w,Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)])
  rw [zeta_real_series s hs]
  exact initial.trans (pow_le_pow_left₀ (sum_nonneg (fun n _ => nonneg n))
    (sm.sum_le_tsum _ (fun n _ => nonneg n)) _)

private theorem term_norm (F : Type*) [Field F] [NumberField F] (s : ℂ) (hs : 1<s.re) (n : ℕ) :
    ‖LSeries.term (fun k => (idealCount F k:ℂ)) s n‖ =
      (idealCount F n:ℝ)*(n:ℝ)^(-s.re) := by
  rw [LSeries.norm_term_eq]
  by_cases hn : n=0
  · simp [hn,Real.zero_rpow (by linarith : -s.re≠0)]
  · simp [hn,Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]

/-- Absolute convergence with an explicit norm bound, on the whole
half-plane Re(s)>1 and for any number field. -/
theorem absolute_majorant (F : Type*) [Field F] [NumberField F] {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (fun k => (idealCount F k:ℂ)) s ∧
    ‖dedekindZeta F s‖ ≤ (riemannZeta (s.re:ℂ)).re^finrank ℚ F := by
  let term := LSeries.term (fun k => (idealCount F k:ℂ)) s
  have bound (N : ℕ) : ∑ n ∈ range N, ‖term n‖ ≤
      (riemannZeta (s.re:ℂ)).re^finrank ℚ F := by
    simpa only [term,term_norm F s hs] using power_prefix F s.re hs N
  have nonneg (n : ℕ) := norm_nonneg (term n)
  have summ := summable_of_sum_range_le nonneg bound
  exact ⟨summ.of_norm,(norm_tsum_le_tsum_norm summ).trans (Real.tsum_le_of_sum_range_le nonneg bound)⟩

/-- The precise real-axis estimate appearing in the Louboutin reduction. -/
theorem louboutin_euler (F : Type*) [Field F] [NumberField F] (t : ℝ) (ht : 0<t) :
    (dedekindZeta F (1+(t:ℂ))).re ≤ (riemannZeta (1+(t:ℂ))).re^finrank ℚ F := by
  have h := (absolute_majorant F (s:=1+(t:ℂ)) (by simpa using ht)).2
  exact (Complex.re_le_norm _).trans (by simpa using h)

open MeasureTheory Set Real

private noncomputable abbrev positiveLine : Measure ℝ := volume.restrict (Ioi 0)
private noncomputable def moment (g : ℝ → ℝ) (t : ℝ) := ∫ x in Ioi (0:ℝ), g x*x^t

/-- A positive density with specified moments on the positive real line. -/
structure HasMoments (g V : ℝ → ℝ) : Prop where
  measurable : Measurable g
  nonneg : ∀ x>0, 0≤g x
  positive : ∀ t>0, 0<V t
  value : ∀ t>0, moment g t=V t

lemma HasMoments.integrable {g V : ℝ → ℝ} (h : HasMoments g V) {t : ℝ} (ht : 0<t) :
    IntegrableOn (fun x => g x*x^t) (Ioi 0) := by
  by_contra bad
  exact (h.positive t ht).ne' ((h.value t ht).symm.trans (integral_undef bad))

private theorem scaled_moment {g V : ℝ → ℝ} (h : HasMoments g V) {b t : ℝ}
    (hb : 0<b) (ht : 0<t) :
    (∫ x in Ioi (0:ℝ), b*g (b*x)*x^t) = b^(-t)*V t := by
  calc
    _ = ∫ x in Ioi (0:ℝ), (b*b^(-t))*(g (b*x)*(b*x)^t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [Real.mul_rpow hb.le (le_of_lt hx),Real.rpow_neg hb.le]
      field_simp [(Real.rpow_pos_of_pos hb t).ne']
    _ = _ := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi (fun x => g x*x^t) 0 hb,
        mul_zero,smul_eq_mul]
      change _*(_*moment g t)=_
      rw [h.value t ht]; field_simp

/-- Superpose dilations, multiplying their Mellin moments. -/
private theorem mix_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (w b : Ω → ℝ) (wm : Measurable w) (bm : Measurable b)
    (wp : ∀ᵐ y ∂μ, 0≤w y) (bp : ∀ᵐ y ∂μ, 0<b y)
    {g V : ℝ → ℝ} (h : HasMoments g V) {T : ℝ → ℝ}
    (tp : ∀ t>0, 0<T t)
    (tw : ∀ t>0, (∫ y, w y*(b y)^(-t) ∂μ)=T t) :
    HasMoments (fun x => ∫ y, w y*(b y*g (b y*x)) ∂μ) (fun t => T t * V t) := by
  have gm := h.measurable
  refine ⟨?_,?_,fun t ht => mul_pos (tp t ht) (h.positive t ht),?_⟩
  · have mh : Measurable (fun z : ℝ × Ω => w z.2*(b z.2*g (b z.2*z.1))) := by fun_prop
    exact (mh.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  · intro x hx
    apply integral_nonneg_of_ae
    filter_upwards [wp,bp] with y hw hb using mul_nonneg hw (mul_nonneg hb.le (h.nonneg _ (mul_pos hb hx)))
  intro t ht
  let f (z : Ω × ℝ) := w z.1*(b z.1*g (b z.1*z.2))*z.2^t
  have inner (y : Ω) (hb : 0<b y) :
      (∫ x in Ioi (0:ℝ), f (y,x))=w y*(b y)^(-t)*V t := by
    dsimp [f]
    simp_rw [mul_assoc (w y)]
    rw [integral_const_mul,scaled_moment h hb ht]
  have tI : Integrable (fun y => w y*(b y)^(-t)) μ := by
    by_contra bad
    exact (tp t ht).ne' ((tw t ht).symm.trans (integral_undef bad))
  have joint : Integrable f (μ.prod positiveLine) := by
    have mf : Measurable f := by dsimp [f]; fun_prop
    apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [bp,wp] with y hb hw
      by_cases zero : w y=0
      · simp [f,zero]
      by_contra bad
      have hp := mul_pos (mul_pos (lt_of_le_of_ne hw (Ne.symm zero)) (Real.rpow_pos_of_pos hb (-t))) (h.positive t ht)
      exact hp.ne' ((inner y hb).symm.trans (integral_undef bad))
    · apply (tI.mul_const (V t)).congr
      filter_upwards [wp,bp] with y hw hb
      rw [←inner y hb]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      have pos : 0≤f (y,x) := mul_nonneg (mul_nonneg hw (mul_nonneg hb.le (h.nonneg _ (mul_pos hb hx))))
        (Real.rpow_nonneg (le_of_lt hx) _)
      exact (Real.norm_of_nonneg pos).symm
  unfold moment
  calc
    _ = ∫ x, ∫ y, f (y,x) ∂μ ∂positiveLine := by simp [f,integral_mul_const]
    _ = ∫ y, ∫ x, f (y,x) ∂positiveLine ∂μ := (integral_integral_swap joint).symm
    _ = ∫ y, w y*(b y)^(-t)*V t ∂μ := integral_congr_ae (bp.mono fun y hb => inner y hb)
    _ = _ := by rw [integral_mul_const,tw t ht]

/-- Normalized odd archimedean factor. -/
noncomputable def gammaFactor (t : ℝ) := π^(-t/2)*Real.Gamma (1+t/2)
private noncomputable def rayleigh (x : ℝ) := 2*π*x*Real.exp (-π*x^2)

private theorem rayleigh_moments : HasMoments rayleigh gammaFactor := by
  refine ⟨by unfold rayleigh; fun_prop,fun x hx => by unfold rayleigh; positivity,
    fun t ht => mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith)),?_⟩
  intro t ht
  unfold moment gammaFactor
  calc
    _ = 2*π*(∫ x in Ioi (0:ℝ), x^(1+t)*Real.exp (-π*x^(2:ℝ))) := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [Real.rpow_add (show 0<x from hx),Real.rpow_one,Real.rpow_two]
      dsimp [rayleigh]; ring
    _ = _ := by
      rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ)<2) (by linarith) Real.pi_pos]
      rw [show (1+t+1)/2=1+t/2 by ring,show -(1+t+1)/2=(-1)+(-t/2) by ring,
        Real.rpow_add Real.pi_pos,Real.rpow_neg_one]
      field_simp

/-- Product of all archimedean factors as moments of a single real density. -/
theorem bounded_archimedean_kernel (d : ℕ) (hd : 0<d) :
    ∃ g : ℝ → ℝ, HasMoments g (fun t => gammaFactor t ^ d) ∧ ∃ C>0, ∀ x>0, g x ≤ C/x^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction m with
  | zero =>
    refine ⟨rayleigh,by simpa using rayleigh_moments,2*π,by positivity,?_⟩
    intro x hx
    have hxexp : x≤exp (x-1) := by linarith [Real.add_one_le_exp (x-1)]
    have hc : x^3≤exp (π*x^2) := calc
      x^3 ≤ (exp (x-1))^3 := by gcongr
      _ = exp (3*(x-1)) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x-1), mul_nonneg (le_of_lt (sub_pos.mpr Real.pi_gt_three)) (sq_nonneg x)])
    apply (le_div_iff₀ (sq_pos_of_pos hx)).mpr
    dsimp [rayleigh]; rw [neg_mul,Real.exp_neg]
    calc
      _ = (2*π*x^3)/exp (π*x^2) := by ring
      _ ≤ _ := (div_le_iff₀ (exp_pos _)).mpr (by gcongr)
  | succ m ih =>
    obtain ⟨g,h,C,hC,bound⟩ := ih (by omega)
    have base := rayleigh_moments
    let μ := positiveLine
    have pos : ∀ᵐ y ∂μ, 0<y := ae_restrict_mem (μ:=volume) measurableSet_Ioi
    have step := mix_moment μ rayleigh (fun y => y⁻¹) base.measurable (by fun_prop)
      (pos.mono (fun y hy => base.nonneg y hy)) (pos.mono (fun y hy => inv_pos.mpr hy)) h
      base.positive (fun t ht => by
        rw [←base.value t ht]
        apply integral_congr_ae
        filter_upwards [pos] with y hy
        simp [Real.inv_rpow hy.le,Real.rpow_neg hy.le])
    refine ⟨_,by simpa only [pow_succ (gammaFactor _) (m+1), mul_comm (gammaFactor _) ((gammaFactor _)^(m+1))] using step,
      C*gammaFactor 1,mul_pos hC (base.positive 1 (by norm_num)),?_⟩
    intro x hx
    have normBound (y : ℝ) (hy : 0<y) :
        ‖rayleigh y*(y⁻¹*g (y⁻¹*x))‖ ≤ (C/x^2)*(rayleigh y*y^(1:ℝ)) := by
      rw [Real.norm_of_nonneg (mul_nonneg (base.nonneg y hy) (mul_nonneg (inv_nonneg.mpr hy.le)
        (h.nonneg _ (mul_pos (inv_pos.mpr hy) hx))))]
      calc
        _ ≤ rayleigh y*(y⁻¹*(C/(y⁻¹*x)^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound _ (mul_pos (inv_pos.mpr hy) hx))
          (inv_nonneg.mpr hy.le)) (base.nonneg y hy)
        _ = _ := by rw [Real.rpow_one]; field_simp
    have major := norm_integral_le_of_norm_le ((base.integrable (t:=1) (by norm_num)).const_mul (C/x^2))
      (pos.mono fun y hy => normBound y hy)
    apply (Real.le_norm_self _).trans (major.trans_eq ?_)
    rw [integral_const_mul]
    change C/x^2*moment rayleigh 1=_
    rw [base.value 1 (by norm_num)]; ring

private noncomputable def idealWeight (F : Type*) [Field F] [NumberField F] (s : ℝ) (n : ℕ) : ℝ :=
  idealCount F (n+1)*((n:ℝ)+1)^(-s)

private theorem idealWeight_series (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1<s) :
    HasSum (idealWeight F s) (dedekindZeta F (s:ℂ)).re := by
  let f := LSeries.term (fun n => (idealCount F n:ℂ)) (s:ℂ)
  have sm : Summable f := (absolute_majorant F (s:=(s:ℂ)) hs).1
  have realTerm (n : ℕ) : (f n).re = (idealCount F n : ℝ)*(n:ℝ)^(-s) := by
    by_cases hn : n=0
    · simp [f,hn,Real.zero_rpow (by linarith : -s≠0)]
    have eq : f n = (((idealCount F n:ℝ)*(n:ℝ)^(-s) : ℝ):ℂ) := by
      simp [f,LSeries.term_of_ne_zero hn,Real.rpow_neg (Nat.cast_nonneg n),
        Complex.ofReal_cpow (Nat.cast_nonneg n),div_eq_mul_inv]
    rw [eq,Complex.ofReal_re]
  have hs0 := Complex.hasSum_re sm.hasSum
  have shifted := (summable_nat_add_iff (f:=fun n => (f n).re) 1).mpr hs0.summable
  have agree (n : ℕ) : (f (n+1)).re = idealWeight F s n := by simp [realTerm,idealWeight]
  have sum_eq := hs0.summable.tsum_eq_zero_add
  have zero : (f 0).re = 0 := by simp [f]
  rw [zero,zero_add] at sum_eq
  have eq : (dedekindZeta F (s:ℂ)).re = ∑' n, idealWeight F s n := by
    change (∑' n, f n).re = _
    rw [Complex.re_tsum sm,sum_eq]
    exact tsum_congr agree
  rw [eq]
  exact (shifted.congr agree).hasSum

private theorem dedekind_real_positive (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1<s) :
    0 < (dedekindZeta F (s:ℂ)).re := by
  have h := idealWeight_series F hs
  have : Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = 1} := Ideal.finite_setOfPred_absNorm_eq 1
  have : Nonempty {I : Ideal (𝓞 F) // Ideal.absNorm I = 1} := ⟨⟨⊤,by simp⟩⟩
  have pos : 0 < idealCount F 1 := Nat.card_pos
  rw [←h.tsum_eq]
  apply lt_of_lt_of_le (b:=idealWeight F s 0)
  · simpa [idealWeight] using (Nat.cast_pos (α:=ℝ)).mpr pos
  · apply h.summable.le_tsum
    intro n _; dsimp [idealWeight]; positivity

/-- A single untwisted positive real kernel realizes the full conductor,
archimedean and ideal Dirichlet-series factors simultaneously for all t>0. -/
theorem common_kernel (F : Type*) [Field F] [NumberField F] (a : ℝ) :
    ∃ (g h : ℝ → ℝ), HasMoments g (fun t => gammaFactor t^finrank ℚ F) ∧
      (∀ x>0, ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ idealCount F (n+1)) →
        let b (n : ℕ) := ((n:ℝ)+1)*exp (-a/2)
        ‖∑' n, (c n/((n:ℝ)+1))*(b n*g (b n*x):ℝ)‖ ≤ h x) ∧
      Measurable h ∧ (∀ x>0, 0≤h x) ∧ ∀ t>0,
      IntegrableOn (fun x : ℝ => h x*x^t) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), h x*x^t) = exp (a*t/2) *
        (π^(-t/2)*Real.Gamma (1+t/2))^finrank ℚ F * (dedekindZeta F (1+(t:ℂ))).re := by
  obtain ⟨g,hg,C,hC,gcap⟩ := bounded_archimedean_kernel (finrank ℚ F) finrank_pos
  let w (n : ℕ) : ℝ := idealCount F (n+1)/((n:ℝ)+1)
  let b (n : ℕ) : ℝ := ((n:ℝ)+1)*exp (-a/2)
  let T (t : ℝ) := exp (a*t/2)*(dedekindZeta F (1+(t:ℂ))).re
  have bp (n : ℕ) : 0<b n := by dsimp [b]; positivity
  have wp (n : ℕ) : 0≤w n := by dsimp [w]; positivity
  have Tp (t : ℝ) (ht : 0<t) : 0<T t := by
    apply mul_pos (exp_pos _)
    simpa using dedekind_real_positive F (s:=1+t) (by linarith)
  have moments (t : ℝ) (ht : 0<t) : (∫ n, w n*(b n)^(-t) ∂Measure.count)=T t := by
    have eq (n : ℕ) : w n*(b n)^(-t) = exp (a*t/2)*idealWeight F (1+t) n := by
      dsimp [w,b,idealWeight]
      have pos : 0 < (n:ℝ)+1 := by positivity
      rw [Real.mul_rpow pos.le (exp_pos _).le,←Real.exp_mul,show -a/2*(-t)=a*t/2 by ring,
        show -(1+t)=(-1)+(-t) by ring,Real.rpow_add pos,Real.rpow_neg_one]; ring
    have sum := (idealWeight_series F (s:=1+t) (by linarith)).mul_left (exp (a*t/2))
    have sum' : HasSum (fun n => w n*(b n)^(-t)) (exp (a*t/2)*(dedekindZeta F ((1+t:ℝ):ℂ)).re) := by
      rwa [show (fun n => w n*(b n)^(-t)) = _ from funext eq]
    have integ : Integrable (fun n => w n*(b n)^(-t)) Measure.count :=
      integrable_count_iff.mpr sum'.summable.norm
    rw [integral_countable integ]
    simpa [Measure.real,T] using sum'.tsum_eq
  have mix := mix_moment (Measure.count : Measure ℕ) w b (measurable_of_countable _)
    (measurable_of_countable _) (.of_forall wp) (.of_forall bp) hg Tp moments
  refine ⟨g,_,hg,?_,mix.measurable,mix.nonneg,fun t ht => ⟨mix.integrable ht,?_⟩⟩
  · intro x hx c hc
    let H (n : ℕ) := w n*(b n*g (b n*x))
    have posH (n : ℕ) : 0≤H n :=
      mul_nonneg (wp _) (mul_nonneg (bp _).le (hg.nonneg _ (mul_pos (bp _) hx)))
    have wi : Integrable (fun n => w n*(b n)^(-(1:ℝ))) Measure.count := by
      by_contra bad
      exact (Tp 1 (by norm_num)).ne' ((moments 1 (by norm_num)).symm.trans (integral_undef bad))
    have hs : Summable H := by
      apply Summable.of_nonneg_of_le posH (g:=H) (f:=fun n => (C/x^2)*‖w n*(b n)^(-(1:ℝ))‖) _ ((integrable_count_iff.mp wi).mul_left _)
      intro n
      rw [Real.rpow_neg_one,Real.norm_of_nonneg (mul_nonneg (wp n) (inv_nonneg.mpr (bp n).le))]
      calc
        H n ≤ w n*(b n*(C/(b n*x)^2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (gcap _ (mul_pos (bp _) hx)) (bp _).le) (wp _)
        _ = _ := by field_simp [(bp n).ne']
    let f (n : ℕ) : ℂ := (c n/((n:ℝ)+1))*(b n*g (b n*x):ℝ)
    have comp (n : ℕ) : ‖f n‖ ≤ H n := by
      dsimp [f,H,w]
      rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg
        (mul_nonneg (bp n).le (hg.nonneg _ (mul_pos (bp n) hx)))]
      have den : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
      rw [den]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hc n) (by positivity))
        (mul_nonneg (bp n).le (hg.nonneg _ (mul_pos (bp n) hx)))
    have actual := hs.of_nonneg_of_le (fun n => norm_nonneg (f n)) comp
    change ‖∑' n, f n‖ ≤ ∫ n, H n ∂Measure.count
    rw [integral_countable (integrable_count_iff.mpr hs.norm)]
    simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
    exact (norm_tsum_le_tsum_norm actual).trans (actual.tsum_le_tsum comp hs)
  · exact (mix.value t ht).trans (by dsimp [T,gammaFactor]; ring)


/-- Smoothed sum for ideal coefficients indexed by norm n+1. -/
noncomputable def twist (g : ℝ → ℝ) (a : ℝ) (c : ℕ → ℂ) (x : ℝ) :=
  let b (n : ℕ) := ((n:ℝ)+1)*exp (-a/2)
  ∑' n, (c n/((n:ℝ)+1))*(b n*g (b n*x):ℝ)

/-- Both tails in the central approximate functional equation. -/
noncomputable def central (g : ℝ → ℝ) (a : ℝ) (c c' : ℕ → ℂ) (W : ℂ) :=
  (∫ x in Ioi (1:ℝ), twist g a c x) + W*(∫ x in Ioi (1:ℝ), twist g a c' x / (x:ℂ))

private lemma tail_bound {h : ℝ → ℝ} (hp : ∀ x>0, 0≤h x) (f : ℝ → ℂ)
    (hf : ∀ x>1, ‖f x‖ ≤ h x) {t : ℝ} (ht : 0<t)
    (hi : IntegrableOn (fun x : ℝ => h x*x^t) (Ioi 0)) :
    ‖∫ x in Ioi (1:ℝ), f x‖ ≤ ∫ x in Ioi (0:ℝ), h x*x^t := by
  have sub : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have maj := norm_integral_le_of_norm_le (hi.mono_set sub) ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
    (fun x (hx : 1<x) => (hf x hx).trans (le_mul_of_one_le_right (hp x (by linarith))
      (Real.one_le_rpow hx.le ht.le))))
  exact maj.trans (setIntegral_mono_set hi (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact mul_nonneg (hp _ hx) (Real.rpow_nonneg (le_of_lt hx) _)) sub.eventuallyLE)

/-- Only identification of the arithmetic residue with the smoothed
central value is needed to apply this estimate. No reflection law is
assumed in this theorem about the two explicit tails. -/
theorem central_bound (F : Type*) [Field F] [NumberField F] (a : ℝ)
    (ha : 2*(finrank ℚ F : ℝ)/5 ≤ a) :
    ∃ g : ℝ → ℝ, HasMoments g (fun t => gammaFactor t^finrank ℚ F) ∧
      ∀ (c c' : ℕ → ℂ) (W : ℂ), ‖W‖ ≤ 1 →
        (∀ n, ‖c n‖ ≤ idealCount F (n+1)) → (∀ n, ‖c' n‖ ≤ idealCount F (n+1)) →
        ‖central g a c c' W‖ ≤ 2*(exp 1*a/(2*(finrank ℚ F:ℝ)))^finrank ℚ F := by
  obtain ⟨g,h,hg,dom,_,hn,hm⟩ := common_kernel F a
  refine ⟨g,hg,?_⟩
  intro c c' W hw hc hc'
  let d := finrank ℚ F
  let t := 2*(d:ℝ)/a
  have hd : 0<d := finrank_pos
  have hdr : 0<(d:ℝ) := by exact_mod_cast hd
  change 2*(d:ℝ)/5 ≤ a at ha
  have hap : 0<a := by linarith
  have ht : 0<t := div_pos (by positivity) hap
  have h5 : t≤5 := (div_le_iff₀ hap).mpr (by linarith)
  have m := hm t ht
  have first := tail_bound hn (twist g a c) (fun x hx => dom x (by linarith) c hc) ht m.1
  have second := tail_bound hn (fun x => twist g a c' x/(x:ℂ)) (fun x hx => by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0≤x)]
    exact (div_le_self (norm_nonneg _) hx.le).trans (dom x (by linarith) c' hc')) ht m.1
  let z := (riemannZeta (1+(t:ℂ))).re
  have zp : 0≤z := (SawinScalar.Louboutin.real_zeta_one_le ht).trans' zero_le_one
  have gp := hg.positive t ht
  have ap : 0 < gammaFactor t := mul_pos (Real.rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by linarith))
  have mid := SawinScalar.Louboutin.zeta_midpoint_bound ht
  push_cast at mid
  have scalar := SawinScalar.LouboutinScalar.odd_factor_bound_of_midpoint ht h5 mid
  have base : gammaFactor t*z ≤ 1/t := (le_div_iff₀ ht).mpr (by
    change t*(gammaFactor t*z) ≤ 1 at scalar
    linarith only [scalar])
  calc
    ‖central g a c c' W‖ ≤ _ := norm_add_le _ _
    _ ≤ 2*(∫ x in Ioi (0:ℝ), h x*x^t) := by
      rw [norm_mul]; linarith [mul_le_mul_of_nonneg_right hw (norm_nonneg (∫ x in Ioi (1:ℝ), twist g a c' x/(x:ℂ)))]
    _ = 2*(exp (a*t/2)*gammaFactor t^d*(dedekindZeta F (1+(t:ℂ))).re) := by rw [m.2]; rfl
    _ ≤ 2*(exp (a*t/2)*gammaFactor t^d*z^d) := by
      gcongr; exact louboutin_euler F t ht
    _ = 2*(exp (a*t/2)*(gammaFactor t*z)^d) := by rw [mul_pow]; ring
    _ ≤ 2*(exp (a*t/2)*(1/t)^d) := by gcongr
    _ = _ := by rw [div_pow,one_pow,mul_div_assoc',mul_one,
      SawinScalar.LouboutinParameter.value_at_minimizer hap hd]

/-- The precise discriminant bound used in Sawin's argument, conditional only on
identifying the relative residue with the two explicit signed integral tails. -/
theorem cm_residue_bridge (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    let F := maximalRealSubfield K
    let d := finrank ℚ F
    let a := log (|(discr K : ℝ)| / |(discr F : ℝ)|)
    ∃ g : ℝ → ℝ, HasMoments g (fun t => gammaFactor t^d) ∧
      ∀ (c c' : ℕ → ℂ) (W : ℂ), ‖W‖ ≤ 1 →
        (∀ n, ‖c n‖ ≤ idealCount F (n+1)) → (∀ n, ‖c' n‖ ≤ idealCount F (n+1)) →
        dedekindZeta_residue K / dedekindZeta_residue F = (central g a c c' W).re →
        dedekindZeta_residue K ≤ dedekindZeta_residue F * (2*(exp 1*a/(2*(d:ℝ)))^d) := by
  let F := maximalRealSubfield K
  let a := log (|(discr K : ℝ)| / |(discr F : ℝ)|)
  obtain ⟨g, hm, bound⟩ := central_bound F a (SawinScalar.Louboutin.cm_log_discriminant_ratio K)
  refine ⟨g,hm,?_⟩
  intro c c' W hW hc hc' hvalue
  have h := (Complex.re_le_norm _).trans (bound c c' W hW hc hc')
  rw [← hvalue] at h
  exact ((div_le_iff₀ (dedekindZeta_residue_pos F)).mp h).trans_eq (mul_comm _ _)

/-- Exact type of the Euler comparison in Left to Solve PR 116885. -/
example : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (t : ℝ), 0 < t →
    (dedekindZeta F (1+(t:ℂ))).re ≤ (riemannZeta (1+(t:ℂ))).re ^ finrank ℚ F :=
  fun F _ _ _ t ht => louboutin_euler F t ht

#print axioms cm_residue_bridge
#print axioms central_bound
#print axioms common_kernel
#print axioms bounded_archimedean_kernel
#print axioms idealCount_le_divisorCount
#print axioms weighted_prefix
#print axioms absolute_majorant
#print axioms louboutin_euler
end
end SawinZeta
