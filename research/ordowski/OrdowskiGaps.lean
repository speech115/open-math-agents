import FormalConjecturesForMathlib.Data.Set.Density
import OMAReductions.R_OeisA40_conjecture_R1

/-! Pointwise certificates and bounds for exceptional indices in Ordowski's conjecture. -/

namespace OrdowskiGaps
open Real Finset

def Holds (n : ℕ) : Prop :=
  log (log (OeisA40.a (n+1) : ℝ)) - log (log (OeisA40.a n : ℝ)) < 1 / (n : ℝ)

private theorem one_lt_prime {n : ℕ} (hn : 0 < n) : 1 < (OeisA40.a n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact_mod_cast (Nat.prime_nth_prime k).one_lt

private theorem prime_step {n : ℕ} (hn : 0 < n) : (OeisA40.a n : ℝ) < OeisA40.a (n+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)

/-- A scaled power comparison sufficient for the precise strict inequality.
Equality in the input still gives a strict output. -/
theorem of_power_bound {n : ℕ} (hn : 0 < n)
    (h : OeisA40.a (n+1)^n ≤ OeisA40.a n^(n+1)) : Holds n := by
  let p : ℝ := OeisA40.a n
  let q : ℝ := OeisA40.a (n+1)
  have hp : 1 < p := one_lt_prime hn
  have hq : 1 < q := one_lt_prime (by omega : 0 < n+1)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : q^n ≤ p^(n+1) := by
    dsimp [q, p]
    exact_mod_cast h
  have hl := Real.log_le_log (pow_pos (by linarith : 0 < q) n) hc
  rw [Real.log_pow, Real.log_pow, Nat.cast_succ] at hl
  have hlp := Real.log_pos hp
  have hlq := Real.log_pos hq
  have hr : log q / log p ≤ 1 + 1 / n := by
    rw [div_le_iff₀ hlp]
    field_simp
    nlinarith
  have hpos : 0 < 1 / (n : ℝ) := by positivity
  have hs := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 1 / (n : ℝ))
    (by linarith : 1 + 1 / (n : ℝ) ≠ 1)
  change log (log q) - log (log p) < 1 / (n : ℝ)
  rw [← Real.log_div hlq.ne' hlp.ne']
  linarith [Real.log_le_log (div_pos hlq hlp) hr]

/-- A counterexample must have gap strictly larger than p log(p) / n. -/
theorem gap_of_failure {n : ℕ} (hn : 0 < n) (bad : ¬ Holds n) :
    (OeisA40.a n : ℝ) * log (OeisA40.a n : ℝ) <
      n * ((OeisA40.a (n+1) : ℝ) - OeisA40.a n) := by
  let p : ℝ := OeisA40.a n
  let q : ℝ := OeisA40.a (n+1)
  have hp : 1 < p := one_lt_prime hn
  have hpq : p < q := prime_step hn
  have hp' : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hlp := Real.log_pos hp
  have hlq := Real.log_pos (hp.trans hpq)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change ¬ log (log q) - log (log p) < 1 / (n : ℝ) at bad
  rw [← Real.log_div hlq.ne' hlp.ne', not_lt] at bad
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hlq hlp)
  have h₂ := Real.log_lt_sub_one_of_pos (div_pos hq hp') (ne_of_gt ((one_lt_div hp').mpr hpq))
  rw [Real.log_div hq.ne' hp'.ne'] at h₂
  have h₃ : log p / n ≤ log q - log p := by
    have hh := bad.trans h₁
    rw [le_sub_iff_add_le, le_div_iff₀ hlp] at hh
    rw [div_le_iff₀ hn']
    field_simp at hh
    nlinarith
  have step : (log p / n) < (q-p)/p := by
    have eq : q/p - 1 = (q-p)/p := by field_simp
    linarith
  rw [lt_div_iff₀ hp'] at step
  change p * log p < n * (q-p)
  field_simp at step
  nlinarith

theorem tail_of_power_bound (h : ∀ n : ℕ, 3000000 < n →
    OeisA40.a (n+1)^n ≤ OeisA40.a n^(n+1)) :
    OMA.R_OeisA40_conjecture_R1.H2 :=
  fun n hn => of_power_bound (by omega) (h n hn)

#print axioms of_power_bound
#print axioms gap_of_failure
#print axioms tail_of_power_bound

/-- Chebyshev normalization, adapted from the Erdős 968 R2 reduction by @yuka30240. -/
private theorem prime_le_mul_log {i : ℕ} (hi : 0 < i) :
    (OeisA40.a i : ℝ) ≤ 16 * log (OeisA40.a i : ℝ) * i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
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
  change (p : ℝ) ≤ 16 * log p * ((n + 1 : ℕ) : ℝ)
  push_cast
  nlinarith only [hc, ht, hlo, Real.log_two_lt_d9, hp]

theorem prime_le_fourth {n : ℕ} (hn : 32 ≤ n) : (OeisA40.a n : ℝ) ≤ (n : ℝ)^4 := by
  let p : ℝ := OeisA40.a n
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_trans zero_lt_one (one_lt_prime (by omega : 0 < n))
  have hs := Real.sqrt_pos.mpr hp
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hp.le] at hlog
  have h := prime_le_mul_log (by omega : 0 < n)
  change p ≤ 16 * log p * n at h
  have hs' : √p ≤ 32 * n := by
    apply (mul_le_mul_iff_left₀ hs).mp
    nlinarith only [Real.sq_sqrt hp.le, h, mul_le_mul_of_nonneg_right hlog (show (0:ℝ) ≤ n by positivity)]
  have hsq : √p ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show (0:ℝ) ≤ n by positivity)]
  nlinarith only [sq_le_sq' (by nlinarith [sq_nonneg (n : ℝ)] : -((n:ℝ)^2) ≤ √p) hsq, Real.sq_sqrt hp.le]

noncomputable def badWeight (n : ℕ) : ℝ := by
  classical
  exact if Holds n then 0 else 1 / (n : ℝ)

/-- The total reciprocal weight of exceptions telescopes against log log p. -/
theorem weight_sum_le (N : ℕ) :
    ∑ k ∈ range N, badWeight (k+1) ≤
      log (log (OeisA40.a (N+1) : ℝ)) - log (log 2) := by
  induction N with
  | zero => simp [OeisA40.a_1]
  | succ N ih =>
    rw [sum_range_succ]
    have step : badWeight (N+1) ≤ log (log (OeisA40.a (N+2) : ℝ)) -
        log (log (OeisA40.a (N+1) : ℝ)) := by
      classical
      by_cases h : Holds (N+1)
      · rw [badWeight, if_pos h]
        exact sub_nonneg.mpr (Real.log_le_log (Real.log_pos (one_lt_prime (by omega)))
          (Real.log_le_log (by linarith [one_lt_prime (show 0 < N+1 by omega)])
            (prime_step (by omega : 0 < N+1)).le))
      · simpa [badWeight, h] using (not_lt.mp (show ¬ Holds (N+1) from h))
    linarith

theorem weight_sum_explicit {N : ℕ} (hN : 32 ≤ N+1) :
    ∑ k ∈ range N, badWeight (k+1) ≤ log 4 + log (log ((N+1 : ℕ) : ℝ)) - log (log 2) := by
  let x : ℝ := ((N+1 : ℕ) : ℝ)
  have hx : 1 < x := by dsimp [x]; exact_mod_cast (show 1 < N+1 by omega)
  have hp := one_lt_prime (by omega : 0 < N+1)
  have H := Real.log_le_log (Real.log_pos hp) (Real.log_le_log (zero_lt_one.trans hp) (prime_le_fourth hN))
  change log (log (OeisA40.a (N+1) : ℝ)) ≤ log (log (x^4)) at H
  rw [log_pow, Real.log_mul (by norm_num) (Real.log_pos hx).ne'] at H
  exact (weight_sum_le N).trans (sub_le_sub_right H _)

#print axioms weight_sum_explicit

open Filter
open scoped Topology

/-- The set of all exceptions has logarithmic density zero, unconditionally. -/
theorem exceptions_log_density_zero :
    Tendsto (fun N : ℕ => (∑ k ∈ range N, badWeight (k+1)) / log ((N+1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  let x (N : ℕ) : ℝ := ((N+1 : ℕ) : ℝ)
  have hx : Tendsto x atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hl := Real.tendsto_log_atTop.comp hx
  have ha : Tendsto (fun N => (log 4 - log (log 2)) / log (x N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hb : Tendsto (fun N => log (log (x N)) / log (x N)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto _ _ (𝓝 (0 : ℝ)) from (zero_add (0 : ℝ)) ▸ (ha.add hb)) _ _
  · filter_upwards [eventually_ge_atTop 32] with N hN
    have hden : 0 ≤ log (x N) := Real.log_nonneg (by dsimp [x]; exact_mod_cast (show 1 ≤ N+1 by omega))
    apply div_nonneg _ hden
    apply sum_nonneg
    intro k _
    classical
    unfold badWeight
    split <;> positivity
  · filter_upwards [eventually_ge_atTop 32] with N hN
    have hden : 0 ≤ log (x N) := Real.log_nonneg (by dsimp [x]; exact_mod_cast (show 1 ≤ N+1 by omega))
    change _ ≤ (log 4 - log (log 2)) / log (x N) + log (log (x N)) / log (x N)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hden
    dsimp [x]
    linarith [weight_sum_explicit (by omega : 32 ≤ N+1)]

#print axioms exceptions_log_density_zero

/-- Number of exceptional indices in the half-open interval [m,m+k). -/
noncomputable def blockCount (m k : ℕ) : ℕ := by
  classical
  exact ((range k).filter (fun j => ¬ Holds (m+j))).card

theorem block_count_le {m B : ℕ} (hm : 0 < m) (k : ℕ) (hB : m+k ≤ B) :
    (blockCount m k : ℝ) ≤ B * (log (log (OeisA40.a (m+k) : ℝ)) -
      log (log (OeisA40.a m : ℝ))) := by
  classical
  induction k with
  | zero => simp [blockCount]
  | succ k ih =>
    have hd : 0 ≤ log (log (OeisA40.a (m+k+1) : ℝ)) - log (log (OeisA40.a (m+k) : ℝ)) :=
      sub_nonneg.mpr <| Real.log_le_log (Real.log_pos (one_lt_prime (by omega))) <|
        Real.log_le_log (zero_lt_one.trans (one_lt_prime (by omega))) (prime_step (by omega)).le
    have hprev := ih (by omega)
    have hr : (m+k : ℝ) ≤ B := by exact_mod_cast (show m+k ≤ B by omega)
    have hrpos : 0 < (m+k : ℝ) := by positivity
    have hb' : 0 ≤ (B : ℝ) := by positivity
    by_cases hh : Holds (m+k)
    · have hsame : blockCount m (k+1) = blockCount m k := by
        simp [blockCount, range_add_one, Finset.filter_insert, hh]
      rw [hsame, ← Nat.add_assoc]
      nlinarith only [hprev, mul_nonneg hb' hd]
    · have hnext : blockCount m (k+1) = blockCount m k + 1 := by
        simp [blockCount, range_add_one, Finset.filter_insert, hh]
      have hbad := not_lt.mp hh
      change 1 / ((m+k : ℕ) : ℝ) ≤ _ at hbad
      rw [Nat.cast_add, div_le_iff₀ hrpos] at hbad
      rw [hnext, Nat.cast_add_one, ← Nat.add_assoc]
      nlinarith only [hprev, hbad, mul_nonneg (sub_nonneg.mpr hr) hd]

/-- A bound linear in n log n, used to control block endpoints. -/
theorem prime_le_nlogn {n : ℕ} (hn : 32 ≤ n) :
    (OeisA40.a n : ℝ) ≤ 64 * n * log n := by
  have hp := one_lt_prime (by omega : 0 < n)
  have hl := Real.log_le_log (zero_lt_one.trans hp) (prime_le_fourth hn)
  rw [Real.log_pow] at hl
  norm_num at hl
  have hn' : (0 : ℝ) ≤ n := by positivity
  nlinarith only [prime_le_mul_log (by omega : 0 < n), mul_le_mul_of_nonneg_right hl hn']

#print axioms block_count_le
#print axioms prime_le_nlogn

private theorem blockCount_add (s a b : ℕ) :
    blockCount s (a+b) = blockCount s a + blockCount (s+a) b := by
  classical
  simp only [blockCount, card_eq_sum_ones, sum_filter, sum_range_add, Nat.add_assoc]

private theorem index_le_prime {n : ℕ} (hn : 0 < n) : n ≤ OeisA40.a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero => rw [OeisA40.a_1]; decide
  | succ k ih =>
    have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    change k+1 ≤ Nat.nth Nat.Prime k at ih
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

/-- Finite upper bound for the unweighted proportion, obtained by discarding
the first floor(N/K) indices and telescoping on the remaining interval. -/
theorem proportion_le {N K : ℕ} (hN : 32 ≤ N) (hk : 0 < K) (hsq : K^2 ≤ N) :
    (blockCount 1 N : ℝ) / N ≤ 1 / (K : ℝ) +
      4 * ((log (256 * (K : ℝ)) + log (log (N : ℝ))) / log (N : ℝ)) := by
  classical
  let d := N / K
  let m := 1+d
  let P : ℝ := OeisA40.a (N+1)
  let R : ℝ := OeisA40.a m
  have hdm : d ≤ N := Nat.div_le_self _ _
  have hm : m+(N-d) = N+1 := by dsimp [m]; omega
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkpos : (0:ℝ) < K := by exact_mod_cast hk
  have hx : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hl := log_pos hx
  have hmpos : 0 < m := by dsimp only [m]; positivity
  have hr : 1 < R := one_lt_prime (n := m) hmpos
  have hrlog := log_pos hr
  have hp : 1 < P := one_lt_prime (by omega : 0 < N+1)
  have hni : N < m*K := by
    dsimp only [m,d]; rw [Nat.add_mul, one_mul]
    have he := Nat.div_add_mod N K
    rw [Nat.mul_comm] at he
    have := Nat.mod_lt N hk
    omega
  have hkm : K ≤ m := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right K h.le]
  have hind : m ≤ OeisA40.a m := index_le_prime (by dsimp [m]; omega)
  have hKR : (N:ℝ) ≤ K*R := by
    dsimp only [R]
    exact_mod_cast (hni.le.trans ((Nat.mul_le_mul_right K hind).trans_eq (Nat.mul_comm _ _)))
  have hR2 : (N:ℝ) ≤ R^2 := by
    have h : (K:ℝ) ≤ R := by dsimp only [R]; exact_mod_cast hkm.trans hind
    nlinarith [mul_le_mul_of_nonneg_right h (zero_lt_one.trans hr).le]
  have hrcomp := log_le_log hpos hR2
  rw [log_pow] at hrcomp
  norm_num at hrcomp
  have hub := prime_le_nlogn (by omega : 32 ≤ N+1)
  have hnext : ((N+1 : ℕ):ℝ) ≤ (N:ℝ)^2 := by
    exact_mod_cast (show N+1 ≤ N^2 by nlinarith [Nat.mul_le_mul_right N hN])
  have hln := log_le_log (show (0:ℝ) < ((N+1 : ℕ):ℝ) by positivity) hnext
  rw [log_pow] at hln
  norm_num at hln
  have h2n : ((N+1 : ℕ):ℝ) ≤ 2*N := by push_cast; linarith
  have hc : P ≤ 256*N*log N := calc
    P ≤ _ := hub
    _ ≤ 64*(2*N)*(2*log N) := by gcongr; simpa only [Nat.cast_add_one] using hln
    _ = _ := by ring
  have hprod : P ≤ R * (256*(K:ℝ)) * log N := by
    nlinarith only [hc, mul_le_mul_of_nonneg_right hKR hl.le]
  have hlog := log_le_log (zero_lt_one.trans hp) hprod
  rw [log_mul (by positivity) hl.ne', log_mul (zero_lt_one.trans hr).ne' (by positivity)] at hlog
  let D := log (log P) - log (log R)
  have hnon : 0 ≤ D := by
    apply sub_nonneg.mpr (log_le_log hrlog (log_le_log (zero_lt_one.trans hr) ?_))
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    change (OeisA40.a (1+d) : ℝ) ≤ OeisA40.a (N+1)
    rw [Nat.add_comm 1 d]
    exact_mod_cast hmono.monotone hdm
  have hD : D * log R ≤ log P - log R := by
    dsimp [D]
    rw [← log_div (log_pos hp).ne' hrlog.ne']
    have h := log_le_sub_one_of_pos (div_pos (log_pos hp) hrlog)
    field_simp at h
    linarith
  have hDn : D*log N ≤ 2*(log (256*(K:ℝ)) + log (log (N:ℝ))) := by
    nlinarith only [mul_le_mul_of_nonneg_left hrcomp hnon, hD, hlog]
  have hblock := block_count_le (m := m) (B := N+1) (by dsimp [m]; omega) (N-d) hm.le
  rw [hm] at hblock
  change (blockCount m (N-d) : ℝ) ≤ ((N+1 : ℕ):ℝ)*D at hblock
  have hsplit := blockCount_add 1 d (N-d)
  rw [show d + (N-d) = N by omega] at hsplit
  have hinit : blockCount 1 d ≤ d := by simpa [blockCount] using
      (card_filter_le (range d) (fun j => ¬ Holds (1+j)))
  have hdK : (d:ℝ) * K ≤ N := by exact_mod_cast Nat.div_mul_le_self N K
  have hi : (d:ℝ) / N ≤ 1 / (K:ℝ) := (div_le_div_iff₀ hpos hkpos).mpr (by linarith)
  have hfinish : (blockCount m (N-d):ℝ) / N ≤ 2*D := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [hblock, mul_le_mul_of_nonneg_right h2n hnon]
  have hfinal := (le_div_iff₀ hl).mpr hDn
  rw [hsplit, Nat.cast_add, add_div]
  apply add_le_add (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hinit) hpos.le) hi)
  change (blockCount m (N-d):ℝ) / N ≤ _
  exact hfinish.trans (by linarith [show 2 * (log (256*(K:ℝ)) + log (log (N:ℝ))) / log N =
    2 * ((log (256*(K:ℝ)) + log (log (N:ℝ))) / log N) by ring])

#print axioms proportion_le

/-- Counting each index once, the proportion of failures among 1,...,N tends to zero. -/
theorem exceptions_natural_density_zero :
    Tendsto (fun N : ℕ => (blockCount 1 N : ℝ) / N) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => lt_of_lt_of_le ha (by positivity)
  · intro b hb
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hb)
    let K := k+1
    have hK : 0 < K := Nat.succ_pos _
    have hfrac : 1 / (K : ℝ) < b/2 := by simpa [K] using hk
    have hl : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun N : ℕ => log (256*(K:ℝ)) / log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hl
    have hh : Tendsto (fun N : ℕ => log (log (N:ℝ)) / log N) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
    have hlim : Tendsto (fun N : ℕ => 4*((log (256*(K:ℝ)) + log (log (N:ℝ))) / log N))
        atTop (𝓝 0) := by
      simpa only [add_div, add_zero, mul_zero] using (hc.add hh).const_mul 4
    filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop (K^2),
      hlim.eventually_lt_const (half_pos hb)] with N hN hsq hsmall
    exact (proportion_le hN hK hsq).trans_lt (by linarith)

#print axioms exceptions_natural_density_zero

open scoped Classical in
private theorem count_initial (P : ℕ → Prop) (N : ℕ) :
    ({n | P n} ∩ Set.Iio N).ncard = ((range N).filter P).card := by
  have he : {n | P n} ∩ Set.Iio N = ↑((range N).filter P) := by ext n; simp [and_comm]
  rw [he, Set.ncard_coe_finset]

theorem holds_hasDensity_one : {n | Holds n}.HasDensity 1 := by
  classical
  have hbad : Tendsto (fun N : ℕ => (blockCount 0 N : ℝ) / N) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => 1 / (N : ℝ) + (blockCount 1 N : ℝ) / N) atTop (𝓝 0) := by
      simpa only [zero_add] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add
        exceptions_natural_density_zero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall (fun _ => by positivity))
    apply Eventually.of_forall
    intro N
    have hmono : blockCount 0 N ≤ blockCount 0 (1+N) := by
      apply card_le_card
      exact filter_subset_filter _ (range_subset_range.mpr (by omega))
    have hfirst : blockCount 0 1 ≤ 1 := by simpa [blockCount] using
        (card_filter_le (range 1) (fun j => ¬ Holds (0+j)))
    rw [blockCount_add, zero_add] at hmono
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show blockCount 0 N ≤ 1 + blockCount 1 N by omega)
  have hmain := (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) by simpa using hmain).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat,
    count_initial, blockCount, zero_add]
  have he := card_filter_add_card_filter_not (s := range N) (p := Holds)
  rw [card_range] at he
  field_simp
  apply sub_eq_iff_eq_add.mpr
  exact_mod_cast he.symm

#print axioms holds_hasDensity_one
end OrdowskiGaps
