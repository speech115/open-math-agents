import Mathlib
import FormalConjectures.Wikipedia.HasseWeil

/-!
# The conductor-37 rank-one test case

For a self-dual weight-two Fricke pair of sign -1, the central derivative
is twice its upper logarithmic Mellin moment. Integration by parts and a
summable Fourier majorant show this derivative is positive at conductor 37
under the usual normalized coefficient bounds. The result yields the
registered right-hand logarithmic-derivative band. For the arithmetic model
37a1, the Mellin transform of the Fourier expansion on the positive axis
identifies the completed function with the Dirichlet series for Re(s) > 2.
Meromorphic uniqueness then identifies the central germ. The final theorem
requires the prime-power Hasse bounds and the odd Fricke inversion of the
explicit arithmetic series.

References: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed.,
Proposition 2.13.1; LMFDB 37.a1, model y² + y = x³ - x.
-/

namespace BSDConductor37

noncomputable def kernel (b : ℕ → ℝ) (q : ℝ) : ℝ :=
  q * (1 - q + q^2 * ∑' k : ℕ, b k * q^k)

theorem geometric_lower_bound {b : ℕ → ℝ} (hb : ∀ k, |b k| ≤ 2)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 2/5) : q/15 ≤ kernel b q := by
  have hlt : q < 1 := by linarith
  have hs := (hasSum_geometric_of_lt_one hq hlt).mul_left (2 : ℝ)
  have ht : ‖∑' k : ℕ, b k * q^k‖ ≤ 2 * (1-q)⁻¹ := by
    apply tsum_of_norm_bounded hs
    intro k
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hq k)]
    exact mul_le_mul_of_nonneg_right (hb k) (pow_nonneg hq k)
  have hinv : (1-q)⁻¹ ≤ (5/3 : ℝ) := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1-q)]
    linarith
  have ht' : -(10/3 : ℝ) ≤ ∑' k : ℕ, b k * q^k := by
    rw [Real.norm_eq_abs,abs_le] at ht
    linarith [ht.1]
  have hq2 : q^2 ≤ (2/5 : ℝ)^2 := by gcongr
  have h := mul_le_mul_of_nonneg_left ht' (sq_nonneg q)
  unfold kernel
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hq
  linarith

theorem conductor37_parameter {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-(2 * Real.pi / Real.sqrt 37 * t)) < 2/5 := by
  have hs : 0 < Real.sqrt 37 := by positivity
  have hsmall : Real.sqrt 37 < 6.1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 37)]
  have hb : 1 < 2 * Real.pi / Real.sqrt 37 := by
    rw [lt_div_iff₀ hs]
    linarith [Real.pi_gt_d2]
  have ht' : 1 ≤ 2 * Real.pi / Real.sqrt 37 * t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr ht)]
  rw [Real.exp_neg,inv_eq_one_div,div_lt_iff₀ (Real.exp_pos _)]
  linarith [Real.exp_le_exp.mpr ht',Real.exp_one_gt_d9]

theorem conductor37_kernel_lower {b : ℕ → ℝ} (hb : ∀ k, |b k| ≤ 2)
    {t : ℝ} (ht : 1 ≤ t) :
    let q := Real.exp (-(2 * Real.pi / Real.sqrt 37 * t))
    q / 15 ≤ kernel b q :=
  geometric_lower_bound hb (Real.exp_pos _).le (conductor37_parameter ht).le

open MeasureTheory Set Filter
open scoped Topology

noncomputable def scale : ℝ := 2 * Real.pi / Real.sqrt 37
noncomputable def decay (t : ℝ) : ℝ := Real.exp (-(scale * t))

/-- The exponential integral in Cremona, Algorithms for Modular Elliptic
Curves, §2.13. The argument includes the Fourier index. -/
noncomputable def expIntegral (x : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 1, Real.exp (-(x*t)) / t

private theorem decay_integrable : IntegrableOn decay (Ioi 1) := by
  have hs : 0 < scale := by unfold scale; positivity
  unfold decay
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1

private theorem decay_bound {t : ℝ} (ht : 1 < t) : decay t ≤ 2/5 :=
  (conductor37_parameter ht.le).le

/-- Sum of all normalized Fourier terms at the point q, keeping the exact
first two terms when bounding the tail. Index zero denotes frequency one. -/
private theorem full_series_lower {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 2)
    (h0 : c 0 = 1) (h1 : -1 ≤ c 1) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2/5) :
    (1:ℝ)/15 ≤ ∑' n : ℕ, c n * q^n := by
  have hsum : Summable (fun n : ℕ => c n * q^n) :=
    ((summable_geometric_of_lt_one hq.le (by linarith)).mul_left 2).of_norm_bounded
      (fun n => by simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hq.le n)]
                     using mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hq.le n))
  have he := geometric_lower_bound (b := fun n => c (n+2)) (fun n => hc _) hq.le hq'
  rw [kernel,div_eq_mul_inv] at he
  have he' := (mul_le_mul_iff_right₀ hq).mp he
  rw [← hsum.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    h0,mul_one,pow_add,← mul_assoc,tsum_mul_right]
  linarith [he',mul_le_mul_of_nonneg_right h1 hq.le,mul_comm (∑' n : ℕ, c (n+2) * q^n) (q^2)]

private noncomputable def term (c : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ := c n * decay t ^ n * (decay t / t)

private theorem term_bound {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 2)
    (n : ℕ) {t : ℝ} (ht : 1 < t) : ‖term c n t‖ ≤ (2*(2/5:ℝ)^n)*decay t := by
  have hp : 0 < decay t := Real.exp_pos _
  have hd : decay t / t ≤ decay t := div_le_self hp.le ht.le
  simp only [term,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hp.le n),
    abs_of_nonneg (div_nonneg hp.le (by linarith : 0≤t))]
  exact mul_le_mul (mul_le_mul (hc n) (pow_le_pow_left₀ hp.le (decay_bound ht) n)
    (pow_nonneg hp.le n) (by norm_num)) hd (by positivity) (by positivity)

private theorem total_integrable {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 2) :
    IntegrableOn (fun t => ∑' n, term c n t) (Ioi 1) := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : 0≤(2/5:ℝ)) (by norm_num)).mul_left 2
  apply (decay_integrable.const_mul (2*(1-(2/5:ℝ))⁻¹)).mono'
  · exact (Measurable.tsum (fun n => by unfold term decay; fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with t ht
  exact tsum_of_norm_bounded (hs.mul_right (decay t)) (fun n => term_bound hc n ht)

theorem integral_positive {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 2)
    (h0 : c 0 = 1) (h1 : -1 ≤ c 1) :
    0 < ∫ t : ℝ in Ioi 1, ∑' n : ℕ, c n * decay t ^ n * (decay t / t) := by
  change 0 < ∫ t : ℝ in Ioi 1, ∑' n, term c n t
  have hpos (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : 0 < ∑' n, term c n t := by
    change 1 < t at ht
    simp only [term,tsum_mul_right]
    have hp : 0 < decay t := Real.exp_pos _
    exact mul_pos (lt_of_lt_of_le (by norm_num) (full_series_lower hc h0 h1 hp (decay_bound ht)))
      (div_pos hp (by linarith))
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) (fun t ht => (hpos t ht).le))
    (total_integrable hc)).mpr
  have hsub : Ioi (1:ℝ) ⊆ Function.support (fun t => ∑' n, term c n t) :=
    fun t ht => (hpos t ht).ne'
  rw [inter_eq_right.mpr hsub,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Positivity of the actual series of exponential integrals after interchanging
the sum with the integral. Frequency n+1 carries normalized coefficient c n. -/
theorem exponential_series_positive {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 2)
    (h0 : c 0 = 1) (h1 : -1 ≤ c 1) :
    0 < ∑' n : ℕ, c n * expIntegral (((n:ℝ)+1)*scale) := by
  have hterm (n : ℕ) : IntegrableOn (term c n) (Ioi 1) := by
    apply (decay_integrable.const_mul (2*(2/5:ℝ)^n)).mono' (by unfold term decay; fun_prop)
    exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) (fun t ht => term_bound hc n ht)
  have hs : Summable (fun n : ℕ => ∫ t : ℝ in Ioi 1, ‖term c n t‖) := by
    have hg := ((summable_geometric_of_lt_one (by norm_num : 0≤(2/5:ℝ)) (by norm_num)).mul_left
      2).mul_right (∫ t : ℝ in Ioi 1, decay t)
    apply hg.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro n
    rw [← integral_const_mul]
    apply integral_mono_ae (hterm n).norm (decay_integrable.const_mul _)
    exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) (fun t ht => term_bound hc n ht)
  have he (n : ℕ) : (∫ t : ℝ in Ioi 1, term c n t) =
      c n * expIntegral (((n:ℝ)+1)*scale) := by
    rw [expIntegral,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [term,decay,← Real.exp_nat_mul,div_eq_mul_inv]
    rw [show -(((n:ℝ)+1)*scale*t) = (n:ℝ)*(-(scale*t)) + -(scale*t) by ring,Real.exp_add]
    ring
  simp_rw [← he]
  rw [integral_tsum_of_summable_integral_norm hterm hs]
  exact integral_positive hc h0 h1

private theorem residue_band_of_simple_zero {F L : ℂ → ℂ} (hF : AnalyticAt ℂ F 1)
    (hz : F 1 = 0) (hL : L =ᶠ[𝓝[≠] 1] F) (hD' : deriv F 1 ≠ 0) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ)-1)*logDeriv L (x : ℂ)).re - 1| ≤ 1/2 := by
  have hne := hF.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun he => by
    have he' : F =ᶠ[𝓝 1] fun _ => 0 := he
    exact hD' (he'.deriv_eq.trans (deriv_const _ _)))
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (Complex.continuous_ofReal.continuousAt (x := (1:ℝ))).continuousWithinAt.tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt (show 1 < x from hx))
  have hres := (hF.tendsto_mul_logDeriv_simple_zero hz hD').comp ht
  have hr : Tendsto (fun x : ℝ => (((x : ℂ)-1)*logDeriv F (x : ℂ)).re)
      (𝓝[>] 1) (𝓝 (1:ℝ)) := Complex.continuous_re.continuousAt.tendsto.comp hres
  have hb := (Metric.tendsto_nhds.mp hr) (1/2) (by norm_num)
  filter_upwards [ht.eventually hne,ht.eventually hL,ht.eventually hL.nhdsNE_deriv,hb]
    with x hx he hd hb'
  exact ⟨he.trans_ne hx,by simpa only [logDeriv_apply,he,hd,Real.dist_eq] using hb'.le⟩

/-- The half-unit band from the registered target follows on the entire
right-hand germ, for any continuation agreeing away from the central point. -/
theorem residue_band_of_cremona {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 2)
    (h0 : c 0 = 1) (h1 : -1 ≤ c 1) {F L : ℂ → ℂ} (hF : AnalyticAt ℂ F 1)
    (hz : F 1 = 0) (hL : L =ᶠ[𝓝[≠] 1] F)
    (hD : (deriv F 1).re = 2 * ∑' n : ℕ, c n * expIntegral (((n:ℝ)+1)*scale)) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ)-1) * logDeriv L (x : ℂ)).re - 1| ≤ 1/2 := by
  apply residue_band_of_simple_zero hF hz hL
  intro he
  rw [he,Complex.zero_re] at hD
  linarith only [hD,exponential_series_positive hc h0 h1]

/-- Pair each positive divisor above the square root with its complementary
divisor below the square root. -/
theorem divisor_count_bound (n : ℕ) : n.divisors.card ≤ 2*n.sqrt := by
  let s := Finset.Icc 1 n.sqrt
  have hsub : n.divisors ⊆ s ∪ s.image (n / ·) := by
    intro d hd
    obtain ⟨hdiv,hn⟩ := Nat.mem_divisors.mp hd
    have hd0 := Nat.pos_of_mem_divisors hd
    obtain ⟨e,he⟩ := hdiv
    have he0 : 0 < e := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at he
      contradiction
    rcases Nat.le_sqrt_of_eq_mul he with hlow | hlow
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd0,hlow⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨e,Finset.mem_Icc.mpr ⟨he0,hlow⟩,by simp [he,he0]⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ s.card + (s.image (n / ·)).card := Finset.card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [s,two_mul]

/-- Sharp local Hasse bounds give a uniform bound on the normalized global
coefficients by multiplicativity. -/
theorem normalized_hasse_bound (a : ArithmeticFunction ℤ) (hm : a.IsMultiplicative)
    (hp : ∀ p k : ℕ, p.Prime → |(a (p^k) : ℝ)| ≤ ((k:ℝ)+1)*Real.sqrt (p:ℝ)^k)
    {n : ℕ} (hn : 0 < n) : |(a n : ℝ) / n| ≤ 2 := by
  have hall (m : ℕ) : |(a m : ℝ)| ≤ (m.divisors.card : ℝ)*Real.sqrt m := by
    induction m using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow p k h =>
      rw [← ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow h]
      simpa [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity : (0:ℝ)≤p),
        ← Real.rpow_mul_natCast (by positivity : (0:ℝ)≤p),mul_comm (k:ℝ) (2:ℝ)⁻¹] using hp p k h
    | coprime m n _ _ h ih1 ih2 =>
      rw [hm.map_mul_of_coprime h,h.card_divisors_mul]
      push_cast
      rw [abs_mul,Real.sqrt_mul (by positivity)]
      have hs := mul_le_mul ih1 ih2 (abs_nonneg _) (by positivity)
      linarith only [hs]
  have hdiv : (n.divisors.card : ℝ) ≤ 2 * Real.sqrt n := calc
    _ ≤ 2*(n.sqrt:ℝ) := by exact_mod_cast divisor_count_bound n
    _ ≤ _ := by gcongr; exact Real.nat_sqrt_le_real_sqrt
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),div_le_iff₀ (Nat.cast_pos.mpr hn)]
  calc
    _ ≤ _ := hall n
    _ ≤ (2*Real.sqrt n)*Real.sqrt n := mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (by positivity)]

/-- The integral Weierstrass model used for the conductor-37 example. -/
def curve37 (R : Type*) [CommRing R] : WeierstrassCurve.Affine R := ⟨0,0,1,-1,0⟩

theorem curve37_discriminant (R : Type*) [CommRing R] : (curve37 R).Δ = 37 := by
  simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈,curve37]
  ring

theorem curve37_point_count_two : Nat.card (curve37 (ZMod 2)).Point = 5 := by
  let W := curve37 (ZMod 2)
  have : W.IsElliptic := ⟨by rw [curve37_discriminant]; decide⟩
  have he (xy : ZMod 2 × ZMod 2) : W.Equation xy.1 xy.2 := by
    rcases xy with ⟨x,y⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    change y^2 + 0*x*y + 1*y = x^3 + 0*x^2 + (-1)*x + 0
    fin_cases x <;> fin_cases y <;> decide
  rw [Nat.card_congr W.pointEquiv]
  change Nat.card (Option {xy : ZMod 2 × ZMod 2 // W.Equation xy.1 xy.2}) = 5
  rw [Finite.card_option,Nat.card_congr (Equiv.subtypeUnivEquiv he),Nat.card_prod]
  norm_num

theorem curve37_trace_two : (2:ℤ)+1-(Nat.card (curve37 (ZMod 2)).Point : ℤ) = -2 := by
  rw [curve37_point_count_two]
  norm_num

/-- The formal Dirichlet coefficients of any number-field elliptic curve are
multiplicative at coprime rational indices. -/
theorem coefficients_multiplicative {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) : E.LFunction.IsMultiplicative := by
  classical
  unfold WeierstrassCurve.LFunction
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro v
  let R := v.adicCompletionIntegers K
  let κ := IsLocalRing.ResidueField R
  let G := (E.baseChange (v.adicCompletion K)).localPowerSeries R
  have hG : G.constantCoeff = 1 := by simp [G,WeierstrassCurve.localPowerSeries]
  change (ArithmeticFunction.ofPowerSeries (Nat.card κ) G).IsMultiplicative
  by_cases hfin : Finite κ
  · let _ := Fintype.ofFinite κ
    apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ _ _ hG
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card κ
  · have : Infinite κ := not_finite_iff_infinite.mp hfin
    simp [Nat.card_eq_zero_of_infinite,ArithmeticFunction.ofPowerSeries,hG,
      ArithmeticFunction.isMultiplicative_one]

private theorem second_coefficient_lower (a : ArithmeticFunction ℤ)
    (hp : ∀ p k : ℕ, p.Prime → |(a (p^k) : ℝ)| ≤ ((k:ℝ)+1)*Real.sqrt (p:ℝ)^k) :
    -1 ≤ (a (1+1) : ℝ) / ((1:ℝ)+1) := by
  have hh := hp 2 1 Nat.prime_two
  norm_num only [pow_one,Nat.cast_one,Nat.cast_ofNat] at hh
  have hs : Real.sqrt 2 < 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hi : (-3:ℝ) < (a 2 : ℝ) := by linarith [(abs_le.mp hh).1]
  have hz' : (-3:ℤ) < a 2 := by exact_mod_cast hi
  have hz'' : (-2:ℝ) ≤ (a 2 : ℝ) := by exact_mod_cast (by omega : (-2:ℤ) ≤ _)
  norm_num
  linarith

/-- A criterion for the precise registered residue-band conclusion on the
37a1 model, under the prime-power Hasse bounds and Cremona's
derivative formula for an analytic continuation vanishing at the center. -/
theorem curve37_residue_band (F L : ℂ → ℂ)
    (hF : HasseWeil.HasAnalyticContinuation (curve37 ℚ) F) (hz : F 1 = 0)
    (hL : HasseWeil.HasMeromorphicContinuation (curve37 ℚ) L)
    (hp : ∀ p k : ℕ, p.Prime → |((curve37 ℚ).LFunction (p^k) : ℝ)| ≤
      ((k:ℝ)+1)*Real.sqrt (p:ℝ)^k)
    (hD : (deriv F 1).re = 2 * ∑' n : ℕ,
      (((curve37 ℚ).LFunction (n+1) : ℝ) / ((n:ℝ)+1)) * expIntegral (((n:ℝ)+1)*scale)) :
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ)-1)*logDeriv L (x : ℂ)).re - 1| ≤ 1/2 := by
  have hm := coefficients_multiplicative (curve37 ℚ)
  apply Eventually.frequently
  apply residue_band_of_cremona (c := fun n => ((curve37 ℚ).LFunction (n+1) : ℝ) / ((n:ℝ)+1))
    _ _ _ (hF.1 1) hz (hL.unique hF.hasMeromorphicContinuation 1) hD
  · exact fun n => by simpa using normalized_hasse_bound _ hm hp (n := n+1) (by omega)
  · simp [hm.1]
  · simpa only [Nat.cast_one] using second_coefficient_lower _ hp

/-- For a self-dual weight-two Fricke pair of negative root number, the
completed central value vanishes and the derivative is twice the upper
half of its logarithmic Mellin moment. -/
theorem fricke_half_moment (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = -1) (hself : P.g = P.f) :
    P.Λ 1 = 0 ∧ deriv P.Λ 1 =
      2 * ∫ t : ℝ in Ioi 1, (Real.log t : ℂ) * P.f t := by
  have hs := P.functional_equation 1
  rw [hP.symm_Λ_eq,hself,← hP.Λ_eq,hk,hsign] at hs
  norm_num at hs
  constructor
  · linear_combination (norm := ring) hs / 2
  let f := fun t : ℝ => (Real.log t : ℂ) * P.f t
  have hm := mellin_hasDerivAt_of_isBigO_rpow (s := (1:ℂ)) (a := 2) (b := 0)
    P.hf_int (hP.hf_top _) (by norm_num) (hP.hf_zero _) (by norm_num)
  have hi : IntegrableOn f (Ioi 0) := by
    simpa [MellinConvergent,f,Complex.real_smul] using hm.1
  have hd : deriv P.Λ 1 = ∫ t : ℝ in Ioi 0, f t := by
    rw [hP.Λ_eq,hm.2.deriv]
    simp [mellin,f,Complex.real_smul]
  have himage : (fun t : ℝ => t⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [show (fun t : ℝ => t⁻¹) '' Ioi 1 = (Ioi (1:ℝ))⁻¹ from Set.image_inv_eq_inv,
      Set.inv_Ioi₀ zero_lt_one,inv_one]
  have hinv := integral_image_eq_integral_abs_deriv_smul (s := Ioi (1:ℝ)) measurableSet_Ioi
    (fun t ht => (hasDerivAt_inv (by linarith [show 1<t from ht] : t ≠ 0)).hasDerivWithinAt)
    inv_injective.injOn f
  rw [himage] at hinv
  have half : (∫ t : ℝ in Ioo 0 1, f t) = ∫ t : ℝ in Ioi 1, f t := by
    rw [hinv]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    have htransform := P.h_feq t ht'
    rw [hsign,hk,hself,one_div] at htransform
    simp only [Real.rpow_two,Complex.ofReal_pow,neg_one_mul,smul_eq_mul] at htransform
    simp only [f,Real.log_inv,Complex.ofReal_neg,htransform,Complex.real_smul]
    simp [abs_of_nonneg (sq_nonneg t),Complex.ofReal_pow,field]
    field_simp [Complex.ofReal_ne_zero.mpr ht'.ne']
  rw [hd,← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1),setIntegral_union]
  · rw [integral_Ioc_eq_integral_Ioo,half]
    change _ = 2 * ∫ t : ℝ in Ioi 1, f t
    ring
  · exact Set.disjoint_left.mpr fun t h1 h2 => (not_lt_of_ge h1.2) h2
  · exact measurableSet_Ioi
  · exact hi.mono_set (fun t ht => ht.1)
  · exact hi.mono_set (Ioi_subset_Ioi zero_le_one)

private theorem integrable_log_exp {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-(x*t))) (Ioi 1) := by
  have h : IntegrableOn (fun t : ℝ => t * Real.exp (-(x*t))) (Ioi 0) := by
    simpa only [Real.rpow_one,neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := 1) (by norm_num) (by norm_num) hx
  apply (h.mono_set (Ioi_subset_Ioi zero_le_one)).mono' (by fun_prop)
  filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
  change 1 < t at ht
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.log_nonneg ht.le) (Real.exp_pos _).le)]
  gcongr
  linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans ht)]

/-- Integration by parts converts the logarithmic Mellin moment of one
Fourier term to the exponential integral, including its 1/x factor. -/
theorem log_moment_eq {x : ℝ} (hx : 0 < x) :
    x * (∫ t : ℝ in Ioi 1, Real.log t * Real.exp (-(x*t))) = expIntegral x := by
  let e := fun t : ℝ => Real.exp (-(x*t))
  have he : IntegrableOn e (Ioi 1) := by
    simpa [e,neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 1
  have hi : IntegrableOn (fun t : ℝ => t⁻¹ * e t) (Ioi 1) := by
    apply he.mono' (by dsimp [e]; fun_prop)
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ ht'.le)
  have hlog : ∀ t ∈ Ioi (1:ℝ), HasDerivAt Real.log t⁻¹ t :=
    fun t ht => Real.hasDerivAt_log (zero_lt_one.trans ht).ne'
  have hexp (t : ℝ) (_ht : t ∈ Ioi (1:ℝ)) : HasDerivAt e (-x * e t) t := by
    dsimp [e]
    convert! (Real.hasDerivAt_exp _).comp t (((hasDerivAt_id t).const_mul x).neg) using 1
    simp [mul_comm]
  have hi' : IntegrableOn (fun t : ℝ => Real.log t * (-x * e t)) (Ioi 1) := by
    simpa only [IntegrableOn,e,mul_left_comm (Real.log _) (-x)] using (integrable_log_exp hx).const_mul (-x)
  have hzero : Tendsto (Real.log * e) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (Real.log * e) 1 :=
      (Real.continuousAt_log one_ne_zero).mul (by dsimp [e]; fun_prop)
    simpa [e] using hc.continuousWithinAt.tendsto (s := Ioi 1)
  have htop : Tendsto (Real.log * e) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      exact mul_nonneg (Real.log_nonneg ht) (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos ht]) (Real.exp_pos _).le
    · simpa only [Real.rpow_one,neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 x hx
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul hlog hexp hi' hi hzero htop
  simp only [sub_zero,zero_sub] at hparts
  change (∫ t : ℝ in Ioi 1, Real.log t * (-x * e t)) = _ at hparts
  simp_rw [mul_left_comm (Real.log _) (-x)] at hparts
  rw [integral_const_mul] at hparts
  have heq : (∫ t : ℝ in Ioi 1, t⁻¹ * e t) = expIntegral x := by
    simp only [expIntegral,e,div_eq_mul_inv,mul_comm]
  rw [heq] at hparts
  linear_combination -hparts

/-- Reconstruct the central derivative from the Fricke symmetry and the
Fourier expansion on t > 1. No derivative identity is assumed. -/
theorem fricke_central_simple_zero (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = -1) (hself : P.g = P.f)
    (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 2) (h0 : c 0 = 1) (h1 : -1 ≤ c 1)
    (hfourier : ∀ t : ℝ, 1 < t →
      P.f t = ((∑' n : ℕ, (((n:ℝ)+1)*c n) * (decay t^n * decay t) : ℝ) : ℂ)) :
    P.Λ 1 = 0 ∧ 0 < (deriv P.Λ 1).re := by
  obtain ⟨hz,hd⟩ := fricke_half_moment P hP hk hsign hself
  refine ⟨hz,?_⟩
  let w := fun t : ℝ => Real.log t * decay t
  let u := fun n : ℕ => 2 * (((n:ℝ)+1) * (2/5:ℝ)^n)
  let f := fun (n : ℕ) (t : ℝ) => Real.log t * ((((n:ℝ)+1)*c n)*(decay t^n * decay t))
  have hscale : 0 < scale := by unfold scale; positivity
  have hw : IntegrableOn w (Ioi 1) := integrable_log_exp hscale
  have hu : Summable u := by
    have hgeom := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/5) (by norm_num)
    have hlin := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2/5:ℝ)) (by norm_num)
    simpa [u,add_mul] using (hlin.add hgeom).mul_left 2
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : ‖f n t‖ ≤ u n * w t := by
    have hdpos : 0 ≤ decay t := (Real.exp_pos _).le
    have hlog := Real.log_nonneg (le_of_lt ht)
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg hdpos,abs_of_nonneg hlog,
      abs_of_nonneg (pow_nonneg hdpos n),abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
    dsimp [u,w]
    calc
      _ ≤ Real.log t * ((((n:ℝ)+1)*2)*((2/5:ℝ)^n * decay t)) := by
        gcongr
        · exact hc n
        · exact decay_bound ht
      _ = _ := by ring
  have hfi (n : ℕ) : IntegrableOn (f n) (Ioi 1) := by
    apply (hw.const_mul (u n)).mono' (by dsimp [f,decay]; fun_prop)
    exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) (hbound n)
  have hsum : Summable (fun n => ∫ t : ℝ in Ioi 1, ‖f n t‖) := by
    refine (hu.mul_right (∫ t : ℝ in Ioi 1, w t)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_)
    rw [← integral_const_mul]
    exact integral_mono_ae (hfi n).norm (hw.const_mul _) <|
      eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) (hbound n)
  have hsingle (n : ℕ) : (∫ t : ℝ in Ioi 1, f n t) =
      (scale⁻¹ * (c n * expIntegral (((n:ℝ)+1)*scale))) := by
    have ha : 0 < ((n:ℝ)+1)*scale := by positivity
    rw [← log_moment_eq ha]
    have heq (t : ℝ) : f n t = (((n:ℝ)+1)*c n) *
        (Real.log t * Real.exp (-((((n:ℝ)+1)*scale)*t))) := by
      rw [show -((((n:ℝ)+1)*scale)*t) = (n:ℝ)*(-(scale*t)) + -(scale*t) by ring,
        Real.exp_add,Real.exp_nat_mul]
      dsimp [f,decay]
      ring
    simp_rw [heq]
    rw [integral_const_mul]
    field_simp [hscale.ne']
  have hm : (∫ t : ℝ in Ioi 1, (Real.log t : ℂ)*P.f t) =
      ((∫ t : ℝ in Ioi 1, ∑' n : ℕ, f n t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (Real.log t : ℂ)*P.f t = ((∑' n : ℕ, f n t : ℝ) : ℂ)
    rw [hfourier t ht,← Complex.ofReal_mul]
    simp only [f,tsum_mul_left]
  rw [hd,hm,← integral_tsum_of_summable_integral_norm hfi hsum]
  simp_rw [hsingle,tsum_mul_left]
  simpa using mul_pos (by norm_num : (0:ℝ)<2)
    (mul_pos (inv_pos.mpr hscale) (exponential_series_positive hc h0 h1))

/-- Transfer the simple zero to any meromorphic germ differing from the
completed Fricke L-function by a nonvanishing analytic factor. -/
theorem residue_band_of_fricke (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = -1) (hself : P.g = P.f)
    (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 2) (h0 : c 0 = 1) (h1 : -1 ≤ c 1)
    (hfourier : ∀ t : ℝ, 1 < t →
      P.f t = ((∑' n : ℕ, (((n:ℝ)+1)*c n) * (decay t^n * decay t) : ℝ) : ℂ))
    {U L : ℂ → ℂ} (hu : AnalyticAt ℂ U 1) (hu1 : U 1 ≠ 0)
    (hmatch : L =ᶠ[𝓝[≠] 1] P.Λ / U) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ)-1)*logDeriv L (x : ℂ)).re - 1| ≤ 1/2 := by
  obtain ⟨hz,hd⟩ := fricke_central_simple_zero P hP hk hsign hself c hc h0 h1 hfourier
  have hA : AnalyticAt ℂ P.Λ 1 := hP.differentiable_Λ.analyticAt 1
  apply residue_band_of_simple_zero (hA.div hu hu1) (by simp [Pi.div_apply,hz]) hmatch
  rw [deriv_div hA.differentiableAt hu.differentiableAt hu1,hz,zero_mul,sub_zero]
  have hne : deriv P.Λ 1 ≠ 0 := fun h => by simp [h] at hd
  exact div_ne_zero (mul_ne_zero hne hu1) (pow_ne_zero _ hu1)


/-- The modular input for 37a1 is isolated from the sign and derivative
conclusions. Here the q-expansion uses the actual Dirichlet coefficients
of the Weierstrass model, and its completion factor is a unit at 1. -/
theorem curve37_band_of_fricke (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = -1) (hself : P.g = P.f)
    (hp : ∀ p k : ℕ, p.Prime → |((curve37 ℚ).LFunction (p^k) : ℝ)| ≤
      ((k:ℝ)+1)*Real.sqrt (p:ℝ)^k)
    (hfourier : ∀ t : ℝ, 1 < t → P.f t =
      ((∑' n : ℕ, ((curve37 ℚ).LFunction (n+1) : ℝ) * (decay t^n * decay t) : ℝ) : ℂ))
    {U L : ℂ → ℂ} (hu : AnalyticAt ℂ U 1) (hu1 : U 1 ≠ 0)
    (hmatch : L =ᶠ[𝓝[≠] 1] P.Λ / U) :
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ)-1)*logDeriv L (x : ℂ)).re - 1| ≤ 1/2 := by
  have hm := coefficients_multiplicative (curve37 ℚ)
  apply Eventually.frequently
  apply residue_band_of_fricke P hP hk hsign hself
    (fun n => ((curve37 ℚ).LFunction (n+1) : ℝ) / ((n:ℝ)+1)) _ _ _ _ hu hu1 hmatch
  · exact fun n => by simpa using normalized_hasse_bound _ hm hp (n := n+1) (by omega)
  · simp [hm.1]
  · simpa only [Nat.cast_one] using second_coefficient_lower _ hp
  · intro t ht
    have hc (n : ℕ) : ((n:ℝ)+1) * (((curve37 ℚ).LFunction (n+1) : ℝ) / ((n:ℝ)+1)) =
        ((curve37 ℚ).LFunction (n+1) : ℝ) := by field_simp
    simpa only [hc] using hfourier t ht

/-- Reciprocal of the conductor-37 archimedean completion factor. -/
noncomputable def uncomplete (s : ℂ) : ℂ :=
  (scale : ℂ)^s * (Complex.Gamma s)⁻¹

private theorem scale_positive : 0 < scale := by unfold scale; positivity

private theorem scale_complex_ne_zero : (scale : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr scale_positive.ne'

private theorem differentiable_uncomplete : Differentiable ℂ uncomplete := by
  exact (differentiable_id.const_cpow (.inl scale_complex_ne_zero)).mul
    Complex.differentiable_one_div_Gamma

private theorem uncomplete_one : uncomplete 1 ≠ 0 := by
  simpa [uncomplete] using scale_complex_ne_zero

/-- The Fourier input is stated on the positive axis, including convergence. -/
def HasArithmeticExpansion (P : WeakFEPair ℂ) (a : ArithmeticFunction ℤ) : Prop :=
  ∀ t : ℝ, 0 < t → HasSum (fun n : ℕ => (a n : ℂ) *
    (Real.exp (-(scale*(n:ℝ))*t) : ℂ)) (P.f t)

private theorem weighted_coefficients_summable (a : ArithmeticFunction ℤ)
    (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ 2*(n:ℝ)) {σ : ℝ} (hσ : 2 < σ) :
    Summable fun n : ℕ => ‖(a n : ℂ)‖ / (scale*(n:ℝ))^σ := by
  have h := (Real.summable_nat_rpow.mpr (show 1-σ < -1 by linarith)).mul_left
    (2 / scale^σ)
  apply h.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnorm : ‖(a n : ℂ)‖ = |(a n : ℝ)| := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (mul_nonneg scale_positive.le hn'.le) _)),
    Real.mul_rpow scale_positive.le hn'.le, hnorm, Real.rpow_sub hn',Real.rpow_one]
  calc
    _ ≤ (2*(n:ℝ))/(scale^σ*(n:ℝ)^σ) :=
      div_le_div_of_nonneg_right (ha n) (mul_nonneg (Real.rpow_nonneg scale_positive.le _)
        (Real.rpow_nonneg hn'.le _))
    _ = _ := by ring

theorem mellin_recovers_LSeries (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (E : WeierstrassCurve ℚ) (hF : HasArithmeticExpansion P E.LFunction)
    (ha : ∀ n : ℕ, |(E.LFunction n : ℝ)| ≤ 2*(n:ℝ)) {s : ℂ} (hs : 2 < s.re) :
    P.Λ s * uncomplete s = E.LSeries s := by
  let a := E.LFunction
  have hfreq (n : ℕ) : (a n : ℂ) = 0 ∨ 0 < scale*(n:ℝ) := by
    cases n with
    | zero => simp [a]
    | succ n => exact Or.inr (mul_pos scale_positive (by positivity))
  have hM := hasSum_mellin (a := fun n : ℕ => (a n : ℂ))
    (p := fun n => scale*(n:ℝ)) hfreq (show 0 < s.re by linarith) hF
    (weighted_coefficients_summable a ha hs)
  have hfactor (n : ℕ) : Complex.Gamma s * (a n : ℂ) / (↑(scale*(n:ℝ)) : ℂ)^s =
      (Complex.Gamma s / (scale:ℂ)^s) * ((a n : ℂ)/(n:ℂ)^s) := by
    rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg scale_positive.le n.cast_nonneg,
      Complex.ofReal_natCast]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [hP.Λ_eq,← hM.tsum_eq]
  simp_rw [hfactor]
  rw [tsum_mul_left,WeierstrassCurve.LSeries,LSeries_def₀ (by simp)]
  change (Complex.Gamma s / (scale:ℂ)^s * _) * uncomplete s = ∑' n : ℕ, (a n:ℂ)/(n:ℂ)^s
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have hpow : (scale:ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl scale_complex_ne_zero)
  unfold uncomplete
  field_simp

/-- Analytic continuation propagates the half-plane computation to every
punctured germ without making any assertion about removable point values. -/
theorem arithmetic_germ (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (E : WeierstrassCurve ℚ) (hF : HasArithmeticExpansion P E.LFunction)
    (ha : ∀ n : ℕ, |(E.LFunction n : ℝ)| ≤ 2*(n:ℝ)) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L) (z : ℂ) :
    L =ᶠ[𝓝[≠] z] fun s => P.Λ s * uncomplete s := by
  let N := fun s => P.Λ s * uncomplete s
  have hN : Meromorphic N := fun s =>
    ((hP.differentiable_Λ.mul differentiable_uncomplete).analyticAt s).meromorphicAt
  have h3 : meromorphicOrderAt (L-N) 3 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt 2).mem_nhds
      (by norm_num)) fun s hs => sub_eq_zero.2
        ((hL.2 s (lt_trans (by norm_num) hs)).trans (mellin_recovers_LSeries P hP E hF ha hs).symm)
  have hz : meromorphicOrderAt (L-N) z = ⊤ := not_not.1 fun h =>
    (hL.1.sub hN).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨z,h⟩ 3 h3
  exact (meromorphicOrderAt_eq_top_iff.1 hz).mono fun s hs => sub_eq_zero.1 hs

private theorem shifted_expansion (P : WeakFEPair ℂ) (a : ArithmeticFunction ℤ)
    (hF : HasArithmeticExpansion P a) {t : ℝ} (ht : 0 < t) :
    P.f t = ((∑' n : ℕ, (a (n+1) : ℝ) * (decay t^n * decay t) : ℝ) : ℂ) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hF t ht)
  simp only [Finset.sum_range_one,ArithmeticFunction.map_zero,Int.cast_zero,
    zero_mul,sub_zero] at h
  rw [← h.tsum_eq,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  have harg : -(scale*((n+1:ℕ):ℝ))*t = (n:ℝ)*(-(scale*t)) + -(scale*t) := by
    push_cast
    ring
  rw [harg,Real.exp_add,Real.exp_nat_mul]
  simp [decay]

private theorem curve37_linear_bound
    (hp : ∀ p k : ℕ, p.Prime → |((curve37 ℚ).LFunction (p^k) : ℝ)| ≤
      ((k:ℝ)+1)*Real.sqrt (p:ℝ)^k) (n : ℕ) :
    |((curve37 ℚ).LFunction n : ℝ)| ≤ 2*(n:ℝ) := by
  have hm := coefficients_multiplicative (curve37 ℚ)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h := normalized_hasse_bound _ hm hp (Nat.pos_of_ne_zero hn)
    rwa [abs_div,abs_of_pos hn',div_le_iff₀ hn'] at h

/-- The registered residue band for 37a1 follows from its modular Fourier
expansion and prime-power Hasse bounds, for any meromorphic continuation.
No central germ or gamma-factor hypothesis is needed. -/
theorem curve37_band_of_arithmetic_expansion (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = -1) (hself : P.g = P.f)
    (hp : ∀ p k : ℕ, p.Prime → |((curve37 ℚ).LFunction (p^k) : ℝ)| ≤
      ((k:ℝ)+1)*Real.sqrt (p:ℝ)^k)
    (hF : HasArithmeticExpansion P (curve37 ℚ).LFunction)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (curve37 ℚ) L) :
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ)-1)*logDeriv L (x : ℂ)).re - 1| ≤ 1/2 := by
  have ha := curve37_linear_bound hp
  apply curve37_band_of_fricke P hP hk hsign hself hp
    (fun t ht => shifted_expansion P _ hF (lt_trans zero_lt_one ht))
    ((differentiable_uncomplete.analyticAt 1).inv uncomplete_one) (inv_ne_zero uncomplete_one)
  filter_upwards [arithmetic_germ P hP _ hF ha hL 1] with s hs
  simpa [Pi.div_apply,div_eq_mul_inv] using hs

/-- The arithmetic Fourier series on the scaled imaginary axis, with the first
power of the exponential factored out to exhibit its rapid decay. -/
noncomputable def fourierAxis (a : ArithmeticFunction ℤ) (t : ℝ) : ℂ :=
  (∑' n : ℕ, (a (n+1) : ℂ) * (decay t : ℂ)^n) * (decay t : ℂ)

private noncomputable def majorant (t : ℝ) (n : ℕ) : ℝ := 2 * (((n:ℝ)+1) * decay t^n)

private theorem summable_majorant {t : ℝ} (ht : 0 < t) : Summable (majorant t) := by
  have hq : 0 < decay t := Real.exp_pos _
  have hq' : decay t < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos scale_positive ht))
  have hgeom := summable_geometric_of_lt_one hq.le hq'
  have hlin := summable_pow_mul_geometric_of_norm_lt_one 1 (r := decay t)
    (by rwa [Real.norm_eq_abs,abs_of_pos hq])
  unfold majorant
  simpa [add_mul] using (hlin.add hgeom).mul_left 2

private theorem fourier_term_bound (a : ArithmeticFunction ℤ)
    (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ 2*(n:ℝ)) {u t : ℝ} (hut : u ≤ t) (n : ℕ) :
    ‖(a (n+1):ℂ)*(decay t:ℂ)^n‖ ≤ majorant u n := by
  have hq : decay t ≤ decay u :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hut scale_positive.le))
  have hd : 0 ≤ decay t := (Real.exp_pos _).le
  rw [norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
  unfold majorant
  rw [← mul_assoc]
  exact mul_le_mul (by simpa using ha (n+1)) (pow_le_pow_left₀ hd hq n)
    (pow_nonneg hd n) (by positivity)

private theorem continuousOn_fourierAxis (a : ArithmeticFunction ℤ)
    (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ 2*(n:ℝ)) :
    ContinuousOn (fourierAxis a) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hc : ContinuousOn (fun u : ℝ => ∑' n : ℕ, (a (n+1):ℂ)*(decay u:ℂ)^n)
      (Ioi (t/2)) := continuousOn_tsum (fun n => by unfold decay; fun_prop)
        (summable_majorant (half_pos ht')) (fun n u hu => fourier_term_bound a ha (le_of_lt hu) n)
  have hon : Ioi (t/2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self ht')
  apply ContinuousAt.continuousWithinAt
  exact (hc.continuousAt hon).mul (by unfold decay; fun_prop)

open Asymptotics in
private theorem rapidly_decreasing_fourierAxis (a : ArithmeticFunction ℤ)
    (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ 2*(n:ℝ)) (r : ℝ) :
    fourierAxis a =O[atTop] (fun t : ℝ => t^r) := by
  have h : fourierAxis a =O[atTop] decay := by
    apply isBigO_iff.mpr
    refine ⟨∑' n, majorant 1 n, ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [fourierAxis,norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (tsum_of_norm_bounded
      (summable_majorant zero_lt_one).hasSum (fourier_term_bound a ha ht)) (norm_nonneg _)
  apply h.trans
  unfold decay
  simpa only [neg_mul] using (isLittleO_exp_neg_mul_rpow_atTop scale_positive r).isBigO

private theorem hasSum_fourierAxis (a : ArithmeticFunction ℤ)
    (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ 2*(n:ℝ)) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (a n : ℂ)*(Real.exp (-(scale*(n:ℝ))*t) : ℂ)) (fourierAxis a t) := by
  have h := ((summable_majorant ht).of_norm_bounded
    (fourier_term_bound a ha (le_refl t))).hasSum.mul_right (decay t : ℂ)
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,ArithmeticFunction.map_zero,Int.cast_zero,zero_mul,sub_zero]
  refine HasSum.congr_fun h (fun n => ?_)
  have harg : -(scale*((n+1:ℕ):ℝ))*t = (n:ℝ)*(-(scale*t)) + -(scale*t) := by
    push_cast
    ring
  rw [harg,Real.exp_add,Real.exp_nat_mul]
  simp [decay,mul_assoc]

/-- The explicit odd Fricke inversion on the arithmetic Fourier series and
the prime-power Hasse bounds suffice for the rank-one residue band of 37a1. -/
theorem curve37_band_of_inversion
    (hp : ∀ p k : ℕ, p.Prime → |((curve37 ℚ).LFunction (p^k) : ℝ)| ≤
      ((k:ℝ)+1)*Real.sqrt (p:ℝ)^k)
    (hW : ∀ t : ℝ, 0 < t → fourierAxis (curve37 ℚ).LFunction (1/t) =
      -(t:ℂ)^2 * fourierAxis (curve37 ℚ).LFunction t)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (curve37 ℚ) L) :
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ)-1)*logDeriv L (x : ℂ)).re - 1| ≤ 1/2 := by
  let a := (curve37 ℚ).LFunction
  have ha := curve37_linear_bound hp
  have hi : LocallyIntegrableOn (fourierAxis a) (Ioi 0) :=
    (continuousOn_fourierAxis a ha).locallyIntegrableOn measurableSet_Ioi
  let P : WeakFEPair ℂ :=
    { f := fourierAxis a, g := fourierAxis a, k := 2, ε := -1, f₀ := 0, g₀ := 0
      hf_int := hi, hg_int := hi, hk := by norm_num, hε := by norm_num
      h_feq := fun t ht => by simpa [smul_eq_mul] using hW t ht
      hf_top := fun r => by simpa using rapidly_decreasing_fourierAxis a ha r
      hg_top := fun r => by simpa using rapidly_decreasing_fourierAxis a ha r }
  exact curve37_band_of_arithmetic_expansion P ⟨rfl,rfl⟩ rfl rfl rfl hp
    (fun t ht => hasSum_fourierAxis a ha ht) hL

#print axioms curve37_band_of_inversion

#print axioms curve37_band_of_arithmetic_expansion
#print axioms arithmetic_germ
#print axioms mellin_recovers_LSeries

#print axioms curve37_band_of_fricke
#print axioms residue_band_of_fricke
#print axioms fricke_central_simple_zero

#print axioms log_moment_eq
#print axioms fricke_half_moment

#print axioms curve37_residue_band
#print axioms coefficients_multiplicative
#print axioms curve37_trace_two
#print axioms curve37_point_count_two
#print axioms curve37_discriminant
#print axioms normalized_hasse_bound
#print axioms divisor_count_bound
#print axioms residue_band_of_cremona

#print axioms integral_positive
#print axioms exponential_series_positive
#print axioms geometric_lower_bound
#print axioms conductor37_parameter
#print axioms conductor37_kernel_lower

end BSDConductor37
