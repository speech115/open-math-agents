import OMAReductions.R_OeisA214560_conjecture_R1
import A202274Nagell

/-!
# Squares with at most two binary zeroes

Dependency: compile the unchanged upstream file `proofs/oeis-a202274.R1.H1.lean`
under the module name `A202274Nagell` in the pinned Left to Solve environment.
The source at upstream commit `c9fa7b3e6376772822bd048083eaeb5debed11a0`
has SHA-256 `ad5de093998b9409f042949ef368f45c30b5992e50826746829e9bab3bbf7b09`.
To reproduce from the configured formal-conjectures working directory:

```sh
lake build OMAReductions.R_oeis_a202274_R1 OMAReductions.R_OeisA214560_conjecture_R1
tmp=$(mktemp -d)
cp ../../proofs/oeis-a202274.R1.H1.lean "$tmp/A202274Nagell.lean"
lake env lean -R "$tmp" -o .lake/build/lib/lean/A202274Nagell.olean "$tmp/A202274Nagell.lean"
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false /path/to/SquareZeroGaps.lean
```

The first file supplies `OMArn202274H1.ramanujan_nagell`. The other import is the existing
A214560 reduction. All results below use the original sequence definition.
-/

namespace SquareZeroGaps

private theorem binary_complement (ds : List ℕ) (bits : ∀ b ∈ ds, b < 2) :
    (ds.count 0 = 0 → Nat.ofDigits 2 ds + 1 = 2 ^ ds.length) ∧
    (ds.count 0 = 1 → ∃ e < ds.length,
      Nat.ofDigits 2 ds + 1 + 2 ^ e = 2 ^ ds.length) := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
    obtain ⟨ih0, ih1⟩ := ih (fun x hx => bits x (List.mem_cons_of_mem _ hx))
    have hb := bits b List.mem_cons_self
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · simp only [List.count_cons_self, Nat.ofDigits_cons, zero_add, List.length_cons, pow_succ]
      constructor
      · omega
      · intro h
        have h0 := ih0 (by omega)
        exact ⟨0, by omega, by simp; omega⟩
    · simp only [List.count_cons, Nat.reduceBEq, Bool.false_eq_true,
        ↓reduceIte, Nat.ofDigits_cons, List.length_cons, pow_succ]
      constructor
      · intro h
        have := ih0 (by simpa using h)
        omega
      · intro h
        obtain ⟨e, he, hv⟩ := ih1 (by simpa using h)
        exact ⟨e + 1, by omega, by rw [pow_succ]; omega⟩

private theorem odd_suffix (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    n ^ 2 = 8 * (n ^ 2 / 8) + 1 ∧
    Nat.digits 2 (n ^ 2) = 1 :: 0 :: 0 :: Nat.digits 2 (n ^ 2 / 8) := by
  have hr : n ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  have hs : 9 ≤ n ^ 2 := by nlinarith
  refine ⟨by omega, ?_⟩
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < n ^ 2),
      Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < n ^ 2 / 2),
      Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < n ^ 2 / 2 / 2)]
  congr 1
  · omega
  congr 1
  · omega
  congr 1
  · omega
  · congr 1
    omega

theorem odd_square_cases (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    let L := (Nat.digits 2 (n ^ 2)).length
    2 ≤ OeisA214560.a n ∧
    (OeisA214560.a n = 2 → n ^ 2 + 7 = 2 ^ L) ∧
    (OeisA214560.a n = 3 → ∃ e, 3 ≤ e ∧ e < L ∧ n ^ 2 + 7 + 2 ^ e = 2 ^ L) := by
  obtain ⟨hnval, hdigits⟩ := odd_suffix n hn ho
  let ds := Nat.digits 2 (n ^ 2 / 8)
  have hcount : OeisA214560.a n = ds.count 0 + 2 := by
    simp [OeisA214560.a, show n ≠ 0 by omega, hdigits, ds, Nat.add_assoc]
  have hlen : (Nat.digits 2 (n ^ 2)).length = ds.length + 3 := by simp [hdigits, ds]
  have hval : Nat.ofDigits 2 ds = n ^ 2 / 8 := Nat.ofDigits_digits _ _
  obtain ⟨c0, c1⟩ := binary_complement ds (fun _ h => Nat.digits_lt_base (by decide) h)
  dsimp only
  rw [hlen, pow_add]
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have hv := c0 (by omega)
    rw [hval] at hv
    norm_num
    omega
  · intro h
    obtain ⟨e, he, hv⟩ := c1 (by omega)
    rw [hval] at hv
    refine ⟨e + 3, by omega, by omega, ?_⟩
    rw [pow_add]
    norm_num
    omega

theorem odd_two_zero_classification (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    OeisA214560.a n = 2 ↔ n = 3 ∨ n = 5 ∨ n = 11 ∨ n = 181 := by
  constructor
  · intro h
    have hpow := (odd_square_cases n hn ho).2.1 h
    have := OMArn202274H1.ramanujan_nagell n _ hpow
    omega
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem two_zero_cutoff (n : ℕ) (hmod : n % 4 = 3) :
    2 < OeisA214560.a n ↔ n ≠ 3 ∧ n ≠ 11 := by
  have hn : 3 ≤ n := by omega
  have ho : n % 2 = 1 := by omega
  have := (odd_square_cases n hn ho).1
  have := odd_two_zero_classification n hn ho
  omega

theorem all_at_most_two (n : ℕ) : OeisA214560.a n ≤ 2 ↔
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 11 ∨ n = 181 := by
  constructor
  · intro h
    by_cases hn : n < 3
    · omega
    by_cases ho : n % 2 = 1
    · have hmin := (odd_square_cases n (by omega) ho).1
      have := (odd_two_zero_classification n (by omega) ho).1 (by omega)
      omega
    · let m := n / 2
      have hm : 2 ≤ m := by dsimp [m]; omega
      have heq : n = 2 * m := by dsimp [m]; omega
      rw [heq, OMA.R_OeisA214560_conjecture_R1.a_two_mul m (by omega)] at h
      by_cases hmo : m % 2 = 1
      · have := (odd_square_cases m (by omega) hmo).1
        omega
      · have hm2 : m = 2 * (m / 2) := by omega
        have hpos : 0 < m / 2 := by omega
        conv at h => lhs; arg 1; rw [hm2]
        rw [OMA.R_OeisA214560_conjecture_R1.a_two_mul _ hpos] at h
        omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Exact global classification, including the even root 2. -/
theorem exactly_two (n : ℕ) : OeisA214560.a n = 2 ↔
    n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 11 ∨ n = 181 := by
  constructor
  · intro h
    have hn := (all_at_most_two n).1 (by omega)
    rcases hn with rfl | rfl | hn
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hn
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- The least admissible cutoff in H2 at x = 2 is 11. -/
theorem sharp_cutoff (i : ℕ) :
    (∀ n > i, n % 4 = 3 → 2 < OeisA214560.a n) ↔ 11 ≤ i := by
  constructor
  · intro h
    by_contra! hi
    exact absurd (h 11 hi (by decide)) (by decide)
  · intro hi n hn hmod
    exact (two_zero_cutoff n hmod).2 (by omega)

private theorem two_pow_mod_three (j : ℕ) :
    2 ^ j % 3 = if j % 2 = 0 then 1 else 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- The exponents have opposite parity, and the length is odd exactly when
the root is divisible by three. -/
theorem three_zero_parity (n L e : ℕ) (h : n ^ 2 + 7 + 2 ^ e = 2 ^ L) :
    L % 2 + e % 2 = 1 ∧ (n % 3 = 0 ↔ L % 2 = 1) := by
  have hr := congrArg (· % 3) h
  change (n ^ 2 + 7 + 2 ^ e) % 3 = 2 ^ L % 3 at hr
  rw [Nat.add_mod, Nat.add_mod (n ^ 2) 7, Nat.pow_mod, two_pow_mod_three,
      two_pow_mod_three] at hr
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hn | hn | hn <;>
    rw [hn] at hr <;> split_ifs at hr <;> norm_num at hr <;> omega

/-- For an even binary length 2k ≥ 8, the third zero lies strictly above
the midpoint. Quantitatively its position e satisfies 3k ≤ 2e+1. -/
theorem even_length_gap (n k e : ℕ) (hk : 4 ≤ k) (he : 3 ≤ e)
    (h : n ^ 2 + 7 + 2 ^ e = 2 ^ (2 * k)) : 3 * k ≤ 2 * e + 1 := by
  let M : ℕ := 2 ^ k
  let q : ℕ := 2 ^ e
  have hM : 16 ≤ M := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hq : 8 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hs : n ^ 2 + 7 + q = M ^ 2 := by
    simpa only [M, q, Nat.mul_comm 2 k, pow_mul] using h
  have hn : n < M := by nlinarith
  let d := M - n
  have hd : d + n = M := Nat.sub_add_cancel (by omega)
  have hdpos : 1 ≤ d := by dsimp [d]; omega
  have hfac : q + 7 = d * (M + n) := by
    rw [← hd] at hs ⊢
    nlinarith
  have hlarge : M < q := by
    have hp : M - 1 + 1 = M := by omega
    have hp2 := Nat.pow_le_pow_left (show n ≤ M - 1 by omega) 2
    have hs1 := congrArg (· ^ 2) hp
    nlinarith
  have hke : k + 1 ≤ e := by
    by_contra! hlt
    have : q ≤ M := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hdiv : 2 * M ∣ q := by
    simpa only [M, q, pow_succ, Nat.mul_comm] using
      (pow_dvd_pow (2 : ℕ) hke)
  have hsum : d ^ 2 + 7 + q = (2 * M) * d := by
    nlinarith [hfac, congrArg (d * ·) hd]
  have hdd : 2 * M ∣ d ^ 2 + 7 := (Nat.dvd_add_iff_left hdiv).2
    (hsum ▸ dvd_mul_right _ _)
  have hsize := Nat.le_of_dvd (by positivity : 0 < d ^ 2 + 7) hdd
  have hsq : M ≤ d ^ 2 := by omega
  have ht : M * d ≤ q + 7 := by nlinarith [hfac, Nat.zero_le (d * n)]
  have hbound : M ^ 3 ≤ (q + 7) ^ 2 := calc
    M ^ 3 = M ^ 2 * M := by ring
    _ ≤ M ^ 2 * d ^ 2 := Nat.mul_le_mul_left _ hsq
    _ = (M * d) ^ 2 := by ring
    _ ≤ (q + 7) ^ 2 := Nat.pow_le_pow_left ht 2
  have hlt : (q + 7) ^ 2 < (2 * q) ^ 2 := by
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  have hpow : (2 : ℕ) ^ (3 * k) < 2 ^ (2 * (e + 1)) := by
    calc
      2 ^ (3 * k) = M ^ 3 := by rw [Nat.mul_comm 3 k, pow_mul]
      _ < (2 * q) ^ 2 := lt_of_le_of_lt hbound hlt
      _ = 2 ^ (2 * (e + 1)) := by rw [Nat.mul_comm 2 (e + 1), pow_mul, pow_succ]; dsimp [q]; ring
  have : 3 * k < 2 * (e + 1) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hpow
  omega

#print axioms exactly_two
#print axioms sharp_cutoff
#print axioms three_zero_parity
#print axioms even_length_gap
#print axioms odd_square_cases
#print axioms odd_two_zero_classification
#print axioms two_zero_cutoff
#print axioms all_at_most_two

end SquareZeroGaps
