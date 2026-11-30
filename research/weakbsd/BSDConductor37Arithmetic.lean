import BSDConductor37
import Conductor37HasseAnchor

/-!
# Rational Euler coefficients and the Fricke test for 37a1

This file imports the companion `BSDConductor37.lean` and the merged proof
from Left to Solve PR 143895 under the local module name `Conductor37HasseAnchor`.
To reproduce in the project's pinned Lean environment, compile the unmodified
registered proof as `Conductor37HasseAnchor.olean`, then compile the companion
as `BSDConductor37.olean` and put both modules on LEAN_PATH.

Pinned source (Git blob ad5dbbaac5326d87077e7b6bc9ec448ccf88b61a):
https://github.com/lefttosolve2/open-math-agents/blob/c9fa7b3e6376772822bd048083eaeb5debed11a0/proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H1.lean

The imported local Hasse bound is due to the contributors credited there.
The prime-power extraction below connects their local estimate to the
coefficients of Mathlib's rational elliptic-curve L-series.
-/

namespace BSDConductor37
open Filter Set ArithmeticFunction NumberField IsDedekindDomain
open scoped Topology

private theorem off_prime_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (F : PowerSeries ℤ) (hF : F.constantCoeff = 1) (k : ℕ) :
    ofPowerSeries q F (p^k) = (1 : ArithmeticFunction ℤ) (p^k) := by
  cases k with
  | zero => simp [hF]
  | succ k =>
    rw [ofPowerSeries_apply hq.one_lt, Function.extend_apply', Pi.zero_apply,
      one_apply_ne (ne_of_gt (one_lt_pow' hp.one_lt (Nat.succ_ne_zero _)))]
    rintro ⟨j,hj⟩
    cases j with
    | zero => exact (one_lt_pow' hp.one_lt (Nat.succ_ne_zero k)).ne (by simpa using hj)
    | succ j => exact hne (Nat.prime_eq_prime_of_dvd_pow hq hp
        (hj ▸ dvd_pow_self q (Nat.succ_ne_zero j)))

private theorem mul_prime_power_congr {p : ℕ} (hp : p.Prime) (f g h : ArithmeticFunction ℤ)
    (hg : ∀ j : ℕ, g (p^j) = h (p^j)) (k : ℕ) : (g*f) (p^k) = (h*f) (p^k) := by
  rw [mul_apply,mul_apply]
  apply Finset.sum_congr rfl
  intro ab hab
  obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow hp).mp
    (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hab))
  rw [he,hg]

/-- A prime-power coefficient of a formal Euler product receives a contribution
only from the factor indexed by that prime. -/
theorem eulerProduct_at_prime_power {ι : Type*} (prime : ι ≃ Nat.Primes)
    (F : ι → PowerSeries ℤ) (hF : ∀ i, (F i).constantCoeff = 1) (v : ι) (k : ℕ) :
    eulerProduct (fun i => ofPowerSeries (prime i).val (F i)) ((prime v).val^k) =
      (F v).coeff k := by
  classical
  let q := fun i => (prime i).val
  have hq : Function.Injective q := Subtype.val_injective.comp prime.injective
  let _ : Northcott q := ⟨fun b => (finite_Iic b).preimage hq.injOn⟩
  let f := fun i => ofPowerSeries (q i) (F i)
  have he (i : ι) (hi : i ≠ v) (j : ℕ) :
      f i (q v^j) = (1 : ArithmeticFunction ℤ) (q v^j) :=
    off_prime_power (prime v).property (prime i).property (fun h => hi (hq h)) _ (hF i) j
  have hprod (s : Finset ι) (hv : v ∉ s) :
      ∀ j : ℕ, (∏ i ∈ s, f i) (q v^j) = (1 : ArithmeticFunction ℤ) (q v^j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hvi : v ≠ i := fun h => hv (h ▸ Finset.mem_insert_self i s)
      have hvs : v ∉ s := fun h => hv (Finset.mem_insert_of_mem h)
      intro j
      rw [Finset.prod_insert hi,mul_prime_power_congr (prime v).property _ _ _ (he i hvi.symm) j,
        one_mul,ih hvs]
  have hlim := tendsTo_eulerProduct_ofPowerSeries q F hF (q v^k)
  obtain ⟨s,hs⟩ := (hlim.and (eventually_ge_atTop ({v} : Finset ι))).exists
  have hv : v ∈ s := hs.2 (Finset.mem_singleton_self v)
  change eulerProduct f (q v^k) = _
  rw [← hs.1, ← Finset.insert_erase hv,Finset.prod_insert (Finset.notMem_erase v s),mul_comm]
  rw [mul_prime_power_congr (prime v).property _ _ _ (hprod _ (Finset.notMem_erase v s)) k,
    one_mul]
  exact ofPowerSeries_apply_pow (prime v).property.one_lt _ _

abbrev RationalPlace := HeightOneSpectrum (𝓞 ℚ)
noncomputable abbrev ratPrimes : RationalPlace ≃ Nat.Primes :=
  Rat.HeightOneSpectrum.primesEquiv

theorem rational_residue_card (v : RationalPlace) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (ratPrimes v).val := by
  let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime := ⟨(ratPrimes v).property⟩
  let e := (IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
    PadicInt.residueField
  exact (Nat.card_congr e.toEquiv).trans (by simp)

noncomputable def rationalPlace (p : ℕ) (hp : p.Prime) : RationalPlace := ratPrimes.symm ⟨p,hp⟩

/-- Over the rationals, the actual arithmetic coefficient at p^k is the kth
coefficient of the local power series at the unique place above p. -/
theorem rational_coefficient_eq_local (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    E.LFunction (p^k) =
      ((E.baseChange ((rationalPlace p hp).adicCompletion ℚ)).localPowerSeries
        ((rationalPlace p hp).adicCompletionIntegers ℚ)).coeff k := by
  let F := fun v : RationalPlace =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have hF (v : RationalPlace) : (F v).constantCoeff = 1 := by
    simp [F,WeierstrassCurve.localPowerSeries]
  have h := eulerProduct_at_prime_power ratPrimes F hF (rationalPlace p hp) k
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  simp_rw [rational_residue_card]
  have hq : ratPrimes (rationalPlace p hp) = ⟨p,hp⟩ := ratPrimes.apply_symm_apply _
  rw [hq] at h
  exact h

/-- The sharp prime-power Hasse estimate for the actual global Dirichlet
coefficients, including bad primes and exponent zero. -/
theorem rational_coefficient_hasse (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    |(E.LFunction (p^k) : ℝ)| ≤ ((k:ℝ)+1)*Real.sqrt (p:ℝ)^k := by
  let v := rationalPlace p hp
  have hq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p :=
    (rational_residue_card v).trans (congrArg Subtype.val (ratPrimes.apply_symm_apply ⟨p,hp⟩))
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Nat.finite_of_card_ne_zero (hq ▸ hp.ne_zero)
  rw [rational_coefficient_eq_local E p k hp]
  simpa only [hq] using BSDResearch.local_coefficient_hasse
    (R := v.adicCompletionIntegers ℚ) (E.baseChange (v.adicCompletion ℚ)) k

/-- The odd Fricke identity for the arithmetic Fourier series is the only
extra input for the registered band in this particular curve. -/
theorem curve37_band_of_fricke_inversion
    (hW : ∀ t : ℝ, 0 < t → fourierAxis (curve37 ℚ).LFunction (1/t) =
      -(t:ℂ)^2 * fourierAxis (curve37 ℚ).LFunction t)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (curve37 ℚ) L) :
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ)-1)*logDeriv L (x : ℂ)).re - 1| ≤ 1/2 :=
  curve37_band_of_inversion (rational_coefficient_hasse (curve37 ℚ)) hW hL

#print axioms eulerProduct_at_prime_power
#print axioms rational_residue_card
#print axioms rational_coefficient_eq_local
#print axioms rational_coefficient_hasse
#print axioms curve37_band_of_fricke_inversion
end BSDConductor37
