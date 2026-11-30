import Mathlib

namespace SuperperfectMersenne
open ArithmeticFunction ArithmeticFunction.sigma

/-- A Mersenne factor at least 3 is never a power of a residue -1 modulo 5. -/
theorem mersenne_ne_power (p a k : ℕ) (hp : (p : ZMod 5) = 4) :
    2^(a+2) ≠ p^k+1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  rcases Nat.even_or_odd k with ⟨t,ht⟩|hk
  · have h4 := congrArg (fun z : ℕ => (z : ZMod 4)) h
    push_cast at h4
    rw [ht,pow_add (p : ZMod 4),pow_add (2 : ZMod 4)] at h4
    have hz : (2 : ZMod 4)^2=0 := by decide
    rw [hz,mul_zero] at h4
    exact (by decide : ∀ x : ZMod 4, 0 ≠ x*x+1) _ h4
  · have h5 := congrArg (fun z : ℕ => (z : ZMod 5)) h
    push_cast at h5
    rw [hp,show (4 : ZMod 5) = -1 by decide,hk.neg_one_pow,neg_add_cancel] at h5
    exact (pow_ne_zero _ (by decide : (2 : ZMod 5) ≠ 0)) h5

private lemma sigma_two (a : ℕ) : σ 1 (2^a) + 1 = 2^(a+1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (a+1)]
    omega

/-- The even input produces a divisor which is odd and cannot divide any p-power. -/
theorem forced_mersenne (n p : ℕ) (hn : n ≠ 0) (he : 2 ∣ n) (hp : p.Prime)
    (h5 : (p : ZMod 5) = 4) :
    ∃ M : ℕ, M+1 = 2^(n.factorization 2+1) ∧ Odd M ∧ M ∣ σ 1 n ∧ ∀ e : ℕ, ¬ M ∣ p^e := by
  let a := n.factorization 2
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn he
  let M := σ 1 (2^a)
  have hM : M+1 = 2^(a+1) := sigma_two a
  refine ⟨M,hM,?_,?_,?_⟩
  · rw [pow_succ] at hM
    exact Nat.odd_iff.mpr (by omega)
  · have hf := Nat.ordProj_mul_ordCompl_eq_self n 2
    have hc := (Nat.coprime_ordCompl Nat.prime_two hn).pow_left a
    change 2^a * (n / 2^a) = n at hf
    conv_rhs => rw [← hf,isMultiplicative_sigma.map_mul_of_coprime hc]
    exact dvd_mul_right _ _
  · intro e hd
    obtain ⟨k,_,heq⟩ := (Nat.dvd_prime_pow hp).mp hd
    apply mersenne_ne_power p (a-1) k h5
    rw [show a-1+2 = a+1 by omega,←hM,heq]

theorem sigma_even_ne_two_prime_powers (n p e j : ℕ) (hn : n ≠ 0) (he : 2 ∣ n)
    (hp : p.Prime) (h5 : (p : ZMod 5) = 4) : σ 1 n ≠ p^e*2^j := by
  obtain ⟨M,_,ho,hd,hpwr⟩ := forced_mersenne n p hn he hp h5
  intro h
  rw [h] at hd
  exact hpwr e ((ho.coprime_two_right.pow_right j).dvd_of_dvd_mul_right hd)

private lemma pair_sum (p k : ℕ) : p+1 ∣ ∑ i ∈ Finset.range (2*k), p^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,pow_succ p (2*k)]
    rw [add_assoc, show p^(2*k) + p^(2*k)*p = p^(2*k)*(p+1) by ring]
    exact dvd_add ih (dvd_mul_left (p+1) (p^(2*k)))

private lemma stripped (p e : ℕ) (hp : p.Prime) (h5 : (p : ZMod 5) = 4)
    (he : 2 ∣ e+1) : ∃ k > 0, σ 1 (p^e)/5 = 2*k := by
  have hodd : Odd p := hp.odd_of_ne_two (by rintro rfl; exact (by decide : (2 : ZMod 5) ≠ 4) h5)
  have hdiv : p+1 ∣ σ 1 (p^e) := by
    obtain ⟨k,hk⟩ := he
    rw [sigma_one_apply_prime_pow hp,hk]
    exact pair_sum _ _
  have hp5 : 5 ∣ p+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [h5]
    decide
  have hp2 : 2 ∣ p+1 := by obtain ⟨t,ht⟩ := hodd; omega
  have hd : 10 ∣ σ 1 (p^e) := ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd hp2 hp5).trans hdiv
  obtain ⟨k,hk⟩ := hd
  have hk' : σ 1 (p^e)/5 = 2*k := by omega
  have hkpos : 0 < k := by have := sigma_pos 1 (p^e) (pow_ne_zero _ hp.ne_zero); omega
  exact ⟨k,hkpos,hk'⟩

theorem H2_two_power_cofactor (p e j : ℕ) (hp : p.Prime) (h5 : (p : ZMod 5) = 4)
    (he : 2 ∣ e+1) : σ 1 ((σ 1 (p^e) / 5) * σ 1 (2^j)) ≠ p^e * 2^j := by
  obtain ⟨k,hkpos,hk'⟩ := stripped p e hp h5 he
  have hu := sigma_pos 1 (2^j) (pow_ne_zero _ (by decide))
  rw [hk']
  apply sigma_even_ne_two_prime_powers _ p e j (by positivity) _ hp h5
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- Every remaining cofactor shares an odd prime with the specific Mersenne factor.
The order of two at this prime divides one more than the dyadic valuation of n. -/
theorem H2_forces_odd_prime (p e u : ℕ) (hp : p.Prime) (hc : p.Coprime u) (hu : 0 < u)
    (h5 : (p : ZMod 5) = 4) (he : 2 ∣ e+1) :
    let n := (σ 1 (p^e) / 5) * σ 1 u
    σ 1 n = p^e*u → ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ p ∧ q ∣ u ∧
      q ∣ 2^(n.factorization 2+1)-1 ∧ orderOf (2 : ZMod q) ∣ n.factorization 2+1 := by
  intro n h
  obtain ⟨k,hkpos,hk⟩ := stripped p e hp h5 he
  have hs := sigma_pos 1 u hu.ne'
  have hn : n = 2*k*σ 1 u := by simp only [n,hk]
  have hn0 : n ≠ 0 := by rw [hn]; positivity
  have hn2 : 2 ∣ n := hn ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨M,hm,ho,hd,hpw⟩ := forced_mersenne n p hn0 hn2 hp h5
  rw [h] at hd
  have bad : ¬ M.Coprime u := fun cop => hpw e (cop.dvd_of_dvd_mul_right hd)
  obtain ⟨q,hq,hqm,hqu⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have hq2 : q ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp ho; omega
  refine ⟨q,hq,hq2,fun eq => hp.coprime_iff_not_dvd.mp hc (eq ▸ hqu),hqu,?_,?_⟩
  · rwa [← hm,Nat.add_sub_cancel]
  · apply orderOf_dvd_of_pow_eq_one
    have hz := (ZMod.natCast_eq_zero_iff M q).mpr hqm
    have eq := congrArg (fun z : ℕ => (z : ZMod q)) hm.symm
    push_cast at eq
    simpa only [hz,zero_add] using eq

#print axioms mersenne_ne_power
#print axioms forced_mersenne
#print axioms sigma_even_ne_two_prime_powers
#print axioms H2_two_power_cofactor
#print axioms H2_forces_odd_prime
end SuperperfectMersenne
