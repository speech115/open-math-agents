import Mathlib

/-! Valuation costs along the 223 modulo 480 chains in Erdős problem 1052. -/
namespace Erdos1052ChainBudget
open scoped BigOperators
open Nat

def weight (p : ℕ) := (1+p).factorization 2

structure Chain (f : ℕ → ℕ) (L : ℕ) : Prop where
  prime : ∀ i ≤ L, (f i).Prime
  step : ∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)
  residue : ∀ i < L, f i % 480 = 223 ∧ f (i+1) % 480 = 223 ∧ weight (f i) % 4 = 3

variable {f : ℕ → ℕ} {L : ℕ}

theorem edge (h : Chain f L) {i : ℕ} (hi : i < L) :
    1+f i = 2^weight (f i) * f (i+1) ∧ 7 ≤ weight (f i) := by
  obtain ⟨hd, hc⟩ := h.step i hi
  have h5 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+f i ≠ 0)).mp
    (show 2^5 ∣ 1+f i from hd)
  have h3 := (h.residue i hi).2.2
  refine ⟨?_, by dsimp [weight] at *; omega⟩
  simpa only [← hc, weight] using (Nat.ordProj_mul_ordCompl_eq_self (1+f i) 2).symm

theorem decreases (h : Chain f L) {i : ℕ} (hi : i < L) : f (i+1) < f i := by
  obtain ⟨he, hk⟩ := edge h hi
  have hpow : 2^7 ≤ 2^weight (f i) := Nat.pow_le_pow_right (by decide) hk
  have hmul := Nat.mul_le_mul_right (f (i+1)) hpow
  have hp := (h.prime (i+1) (by omega)).two_le
  omega

theorem decreases_between (h : Chain f L) {i j : ℕ} (hij : i < j) (hj : j ≤ L) :
    f j < f i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := decreases h (show j < L by omega)
    by_cases he : i = j
    · simpa [he] using hstep
    · exact hstep.trans (ih (by omega) (by omega))

/-- If all exponents were divisible by seven, the 127 consecutive vertices
would visit every residue modulo 127. None of these primes can equal 127. -/
theorem escape_mod_127 (h : Chain f L) (t : ℕ) (ht : t+126 ≤ L) :
    ∃ i, t ≤ i ∧ i < t+126 ∧ ¬ 7 ∣ weight (f i) := by
  by_contra! hall
  have advance (j : ℕ) (lower : t ≤ j) (upper : j < t+126) :
      (1+f j) % 127 = f (j+1) % 127 := by
    obtain ⟨m, hm⟩ := hall j lower upper
    have hpow : 2^weight (f j) ≡ 1 [MOD 127] := by
      rw [hm, pow_mul]
      simpa using (show 2^7 ≡ 1 [MOD 127] by decide).pow m
    have hp := hpow.mul_right (f (j+1))
    change _ % 127 = _ % 127 at hp
    simpa only [← (edge h (show j < L by omega)).1, one_mul] using hp
  have walk (i : ℕ) (hi : i ≤ 126) : f (t+i)%127 = (f t+i)%127 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have k := ih (by omega)
      have e := advance (t+i) (by omega) (by omega)
      change f (t+i+1)%127 = (f t+i+1)%127
      have hs : 1 + f (t+i) ≡ 1 + (f t+i) [MOD 127] :=
        (show f (t+i) ≡ f t+i [MOD 127] from k).add_left 1
      exact e.symm.trans (hs.trans (by rw [Nat.add_comm 1]))
  let j := (127 - f t % 127) % 127
  have hj : j ≤ 126 := by dsimp [j]; omega
  have hw := walk j hj
  have hd : 127 ∣ f (t+j) := Nat.dvd_of_mod_eq_zero (by dsimp [j] at *; omega)
  have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 127)
    (h.prime (t+j) (by omega))).mp hd
  by_cases hj0 : j = 0
  · have hr := (h.residue t (by omega)).1
    simp [hj0] at he
    omega
  · have hr := (h.residue (t+j-1) (by omega)).2.1
    have heq : t+j-1+1 = t+j := by omega
    rw [heq] at hr
    omega

private def excess (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (weight (f i)-7)/4

private theorem excess_mono {a b : ℕ} (hab : a ≤ b) : excess f a ≤ excess f b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (by intros; omega)

theorem accumulated_excess (h : Chain f L) : L/126 ≤ excess f L := by
  have blocks (k : ℕ) (hk : 126*k ≤ L) : k ≤ excess f (126*k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have ht : 126*k+126 ≤ L := by omega
      obtain ⟨i,hi,hu,he⟩ := escape_mod_127 h (126*k) ht
      have hs := (edge h (show i < L by omega)).2
      have hr := (h.residue i (by omega)).2.2
      have hn7 : weight (f i) ≠ 7 := fun ht => he (ht ▸ dvd_rfl)
      have grow : 1 ≤ (weight (f i)-7)/4 := by omega
      have hl := ih (by omega)
      have h1 := excess_mono (f := f) hi
      have h2 := excess_mono (f := f) (show i+1 ≤ 126*(k+1) by omega)
      have h3 : excess f (i+1) = excess f i + (weight (f i)-7)/4 :=
        Finset.sum_range_succ _ _
      omega
  exact (blocks (L/126) (by omega)).trans (excess_mono (by omega))

theorem valuation_cost (h : Chain f L) :
    7*L + 4*(L/126) ≤ ∑ i ∈ Finset.range L, weight (f i) := by
  have hk := accumulated_excess h
  have heq : ∑ i ∈ Finset.range L, weight (f i) = 7*L + 4*excess f L := by
    calc
      _ = ∑ i ∈ Finset.range L, (7 + 4*((weight (f i)-7)/4)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hlt := Finset.mem_range.mp hi
        have hw := (edge h hlt).2
        have hm := (h.residue i hlt).2.2
        omega
      _ = _ := by simp [excess, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]
  omega

/-- The product identity gives an exact two-adic budget. This bound retains
the terminal vertex, whose successor-free weight is still at least five. -/
theorem budget_in_equation (h : Chain f L) (hL : 0 < L) {a c u : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hu : u ≠ 0) (hodd : ∀ p ∈ S, Odd p)
    (mem : ∀ i ≤ L, f i ∈ S)
    (eqn : u*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    u.factorization 2 + 7*L + 4*(L/126) + 5 ≤ a+1 := by
  have oddProd : Odd (∏ p ∈ S, p) :=
    S.prod_induction (fun p : ℕ => p) Odd (fun _ _ => Odd.mul) (by decide) hodd
  have oddrest := hc.mul oddProd
  let r := c*(∏ p ∈ S, p)
  have hr : r ≠ 0 := by intro hz; rw [show c*_=r from rfl, hz] at oddrest; exact Nat.not_odd_zero oddrest
  have hz : r.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro h2; obtain ⟨k,hk⟩ := oddrest; change r = _ at hk; omega)
  have he := congrArg (fun n : ℕ => n.factorization 2) eqn
  have rearr : 2*(2^a*c)*(∏ p ∈ S, p) = 2^(a+1)*r := by dsimp [r]; ring
  rw [rearr, Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr (by intros; omega)),
    Finsupp.add_apply, Nat.factorization_prod_apply (by intros; omega),
    Nat.factorization_mul (by positivity) hr, Finsupp.add_apply, hz,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at he
  have inj : Set.InjOn f (↑(Finset.range (L+1)) : Set ℕ) := by
    intro x hx y hy hxy
    change x ∈ Finset.range _ at hx
    change y ∈ Finset.range _ at hy
    rw [Finset.mem_range] at hx hy
    rcases lt_trichotomy x y with hlt | heq | hlt
    · have := decreases_between h hlt (by omega); omega
    · exact heq
    · have := decreases_between h hlt (by omega); omega
  have subset : (Finset.range (L+1)).image f ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact mem i (by have := Finset.mem_range.mp hi; omega)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := weight) subset (by intros; omega)
  rw [Finset.sum_image inj, Finset.sum_range_succ] at hs
  have hres := (h.residue (L-1) (by omega)).2.1
  rw [show L-1+1=L by omega] at hres
  have hd : 2^5 ∣ 1+f L := Nat.dvd_of_mod_eq_zero (by omega)
  have h5 : 5 ≤ weight (f L) := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
  have hv := valuation_cost h
  change u.factorization 2 + (∑ p ∈ S, weight p) = _ at he
  omega

theorem excludes_two_power {p : ℕ} (hp : p.Prime) (res : p % 8 = 7) (a : ℕ) :
    ¬ p ∣ 2^a+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (by omega)
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hd
  push_cast at hz
  have hpow : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hz
  have hneg := hs.pow a
  rw [hpow] at hneg
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hneg) (by omega)

/-- A chain head above the fixed odd-core contribution must receive its prime
from a larger member of S. Strict decrease puts that donor outside the chain. -/
theorem outside_donor (h : Chain f L) (hL : 0 < L) {a C D : ℕ} {S : Finset ℕ}
    (hC : C ≠ 0) (large : C < f 0) (mem : f 0 ∈ S) (primes : ∀ r ∈ S, r.Prime)
    (eqn : (1+2^a)*C*(∏ r ∈ S, (1+r)) = D*(∏ r ∈ S, r)) :
    ∃ r ∈ S, f 0 < r ∧ f 0 ∣ 1+r ∧ ∀ j ≤ L, r ≠ f j := by
  have hp := h.prime 0 (by omega)
  have rs := (h.residue 0 hL).1
  have n2 := excludes_two_power hp (by omega) a
  have nd : ¬ f 0 ∣ C := fun hd => (Nat.not_le_of_lt large) (Nat.le_of_dvd (by omega) hd)
  have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : ℕ => r) mem) D
  rw [← eqn] at hd
  rcases hp.dvd_mul.mp hd with hleft | hright
  · rcases hp.dvd_mul.mp hleft with hn | hn
    · exact (n2 (by simpa only [Nat.add_comm 1] using hn)).elim
    · exact (nd hn).elim
  obtain ⟨r,hr,hdiv⟩ := hp.prime.exists_mem_finset_dvd hright
  have hle := Nat.le_of_dvd (by omega : 0 < 1+r) hdiv
  have hgt : f 0 < r := by
    have ho := (primes r hr).eq_two_or_odd
    have hne : r ≠ f 0 := by
      intro hr0; rw [hr0] at hdiv
      have : f 0 ∣ 1 := by simpa using (Nat.dvd_add_left (dvd_refl (f 0))).mp hdiv
      have := Nat.le_of_dvd (by decide : 0 < 1) this
      omega
    omega
  refine ⟨r,hr,hgt,hdiv,?_⟩
  intro j hj
  by_cases hz : j = 0
  · rw [hz]; omega
  · have := decreases_between h (show 0 < j by omega) hj; omega

#print axioms budget_in_equation
#print axioms outside_donor

#print axioms escape_mod_127
#print axioms valuation_cost
end Erdos1052ChainBudget
