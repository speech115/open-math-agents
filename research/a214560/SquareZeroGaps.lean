import OMAReductions.R_OeisA214560_conjecture_R1
import A202274Nagell

/-!
# Squares with two or three binary zeroes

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

private theorem two_pow_mod_seven (e : ℕ) :
    2 ^ e % 7 = if e % 3 = 0 then 1 else if e % 3 = 1 then 2 else 4 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- A squarefree factor of b^2*t in a square C*(b^2*t) must divide C. -/
private theorem squarefree_part_dvd (C b t n : ℕ) (hb : 0 < b) (ht : Squarefree t)
    (h : n ^ 2 = C * (b ^ 2 * t)) : t ∣ C := by
  have hb2 : b ^ 2 ∣ n ^ 2 := ⟨C * t, by rw [h]; ring⟩
  obtain ⟨u, hu⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hb2
  have hc : u ^ 2 = C * t := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hb 2)
    calc
      b ^ 2 * u ^ 2 = n ^ 2 := by rw [hu, mul_pow]
      _ = b ^ 2 * (C * t) := by rw [h]; ring
  obtain ⟨v, hv⟩ := ht.isRadical 2 u (hc ▸ dvd_mul_left t C)
  refine ⟨v ^ 2, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht.ne_zero)
  calc
    t * C = u ^ 2 := by rw [hc, mul_comm]
    _ = t * (t * v ^ 2) := by rw [hv]; ring

/-- If 8 divides a>0, then 7*(a^3-1) cannot be a square. -/
theorem seven_cube_obstruction (a n : ℕ) (ha : 0 < a) (h8 : 8 ∣ a) :
    n ^ 2 + 7 ≠ 7 * a ^ 3 := by
  intro h
  let B := a ^ 2 + a + 1
  let C := 7 * (a - 1)
  have hsub : a - 1 + 1 = a := by omega
  have hC : C + 7 = 7 * a := by dsimp [C]; omega
  have hBC : n ^ 2 = C * B := by
    dsimp [B]
    nlinarith [congrArg (· * (a ^ 2 + a + 1)) hC]
  obtain ⟨t, b, ht, hb, hBt, hsf⟩ := Nat.sq_mul_squarefree_of_pos (n := B) (by dsimp [B]; omega)
  have htC := squarefree_part_dvd C b t n hb hsf (by rwa [hBt])
  have htB : t ∣ B := ⟨b ^ 2, by rw [← hBt]; ring⟩
  have hres : C * (a + 2) + 21 = 7 * B := by
    dsimp [B]
    nlinarith [congrArg (· * (a + 2)) hC]
  have ht21 : t ∣ 21 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left htC (a + 2))).2
    (hres ▸ dvd_mul_of_dvd_right htB 7)
  have hdivs : ∀ j ∈ (21 : ℕ).divisors, j = 1 ∨ j = 3 ∨ j = 7 ∨ j = 21 := by decide
  have hcases := hdivs t (Nat.mem_divisors.mpr ⟨ht21, by decide⟩)
  have hBmod : B % 8 = 1 := by
    dsimp [B]
    have hm := Nat.mod_eq_zero_of_dvd h8
    simp [Nat.add_mod, Nat.pow_mod a 2 8, hm]
  have htest : ∀ t' ∈ ([1, 3, 7, 21] : List ℕ), ∀ r : Fin 8,
      (r.val ^ 2 * t') % 8 = 1 → t' = 1 := by decide
  have ht1 := htest t (by simpa only [List.mem_cons, List.mem_nil_iff, or_false] using hcases)
    ⟨b % 8, Nat.mod_lt _ (by decide)⟩ (by
      change ((b % 8) ^ 2 * t) % 8 = 1
      calc
        _ = (b ^ 2 * t) % 8 := ((Nat.mod_modEq b 8).pow 2).mul_right t
        _ = 1 := by rw [hBt, hBmod])
  have hb2 : b ^ 2 = a ^ 2 + a + 1 := by simpa [ht1, B] using hBt
  rcases le_or_gt b a with hba | hab
  · nlinarith [Nat.pow_le_pow_left hba 2]
  · nlinarith [Nat.pow_le_pow_left (show a + 1 ≤ b by omega) 2]

/-- The three-zero equation with its extra zero third from the left has exactly
the roots 7 and 21. Their extra zero positions (counted from the right at 0)
are 3 and 6 respectively. -/
theorem third_from_left (n e : ℕ) (he : 3 ≤ e) :
    n ^ 2 + 7 + 2 ^ e = 2 ^ (e + 3) ↔ (n = 7 ∧ e = 3) ∨ (n = 21 ∧ e = 6) := by
  constructor
  · intro h
    rw [pow_add] at h
    have heq : n ^ 2 + 7 = 7 * 2 ^ e := by norm_num at h; omega
    have hd : 7 ∣ n ^ 2 := (Nat.dvd_add_iff_left (dvd_refl 7)).2
      (heq ▸ dvd_mul_right _ _)
    obtain ⟨r, hr⟩ := (show Nat.Prime 7 by decide).dvd_of_dvd_pow hd
    have h7 : 7 * r ^ 2 + 1 = 2 ^ e := by rw [hr] at heq; nlinarith
    have hm : 2 ^ e % 7 = 1 := by omega
    rw [two_pow_mod_seven] at hm
    split_ifs at hm <;> try contradiction
    rename_i hm0
    let m := e / 3
    have hem : e = m * 3 := by dsimp [m]; omega
    have hm2 : m < 3 := by
      by_contra! hm3
      have h8 : 8 ∣ 2 ^ m := pow_dvd_pow 2 hm3
      apply seven_cube_obstruction (2 ^ m) n (by positivity) h8
      rwa [hem, pow_mul] at heq
    have hecases : e = 3 ∨ e = 6 := by omega
    rcases hecases with rfl | rfl <;> norm_num at heq
    · left
      exact ⟨by nlinarith, rfl⟩
    · right
      exact ⟨by nlinarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Every odd divisor of n^2+7 has a square residue modulo 7. -/
theorem odd_divisor_residue (n D : ℕ) (hOdd : Odd D) (hd : D ∣ n ^ 2 + 7) :
    D % 7 = 0 ∨ D % 7 = 1 ∨ D % 7 = 2 ∨ D % 7 = 4 := by
  have hrec : jacobiSym (-7) D = jacobiSym (D : ℤ) 7 := by
    rw [jacobiSym.neg 7 hOdd]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hOdd) with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four' (a := 7) (by decide) h1
    · rw [ZMod.χ₄_nat_three_mod_four h3, neg_one_mul]
      have h := jacobiSym.quadratic_reciprocity_three_mod_four (a := 7) (by decide) h3
      change jacobiSym 7 D = -jacobiSym (D : ℤ) 7 at h
      rw [h, neg_neg]
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hs : IsSquare ((-7 : ℤ) : ZMod D) := by
    refine ⟨(n : ZMod D), ?_⟩
    push_cast
    linear_combination -hz
  have hgood : jacobiSym (D : ℤ) 7 ≠ -1 := fun hbad =>
    ZMod.nonsquare_of_jacobiSym_eq_neg_one (hrec.trans hbad) hs
  rw [jacobiSym.mod_left] at hgood
  have hr : (D : ℤ) % 7 = (D % 7 : ℕ) := by omega
  rw [show ((7 : ℕ) : ℤ) = 7 by rfl, hr] at hgood
  have h7 := Nat.mod_lt D (by decide : 0 < 7)
  interval_cases hD : D % 7 <;> simp_all <;> norm_num at hgood

private theorem mersenne_dvd (n e s : ℕ) (h : n ^ 2 + 7 + 2 ^ e = 2 ^ (e + s)) :
    2 ^ s - 1 ∣ n ^ 2 + 7 := by
  refine ⟨2 ^ e, ?_⟩
  rw [pow_add] at h
  have hp : 2 ^ s - 1 + 1 = 2 ^ s := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  nlinarith [congrArg (· * 2 ^ e) hp]

/-- Any divisor t of the gap between the leading length and the third zero
must avoid 2 modulo 3. This includes divisors arbitrarily far below the gap. -/
theorem gap_divisor_sieve (n e s : ℕ) (h : n ^ 2 + 7 + 2 ^ e = 2 ^ (e + s)) :
    ∀ t : ℕ, t ∣ s → t % 3 ≠ 2 := by
  intro t hts ht
  have ht2 : 2 ≤ t := by omega
  have htp := two_pow_mod_seven t
  simp [ht] at htp
  have hone : 2 ^ t - 1 + 1 = 2 ^ t := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have heven : 2 ∣ 2 ^ t := dvd_pow_self _ (by omega)
  have hodd : Odd (2 ^ t - 1) := Nat.odd_iff.mpr (by omega)
  have hd := (Nat.pow_sub_one_dvd_pow_sub_one 2 hts).trans (mersenne_dvd n e s h)
  have := odd_divisor_residue n _ hodd hd
  omega

private def octalRepunit : ℕ → ℕ
  | 0 => 0
  | u + 1 => 8 * octalRepunit u + 1

private theorem octal_repunit_properties (u : ℕ) :
    2 ^ (3 * u) = 7 * octalRepunit u + 1 ∧ octalRepunit u % 7 = u % 7 := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [Nat.mul_succ, pow_add, octalRepunit]
    constructor
    · rw [ih.1]
      ring
    · omega

private theorem seven_sq_not_dvd (n : ℕ) : ¬49 ∣ n ^ 2 + 7 := by
  intro h
  have hr := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.pow_mod] at hr
  have h49 : ∀ r : Fin 49, (r.val ^ 2 % 49 + 7 % 49) % 49 ≠ 0 := by decide
  exact h49 ⟨n % 49, Nat.mod_lt _ (by decide)⟩ hr

/-- When 3u divides the gap, u is a nonzero quadratic residue modulo seven.
For instance this eliminates every multiple of 9 or 21. -/
theorem triple_gap_divisor_sieve (n e s : ℕ) (h : n ^ 2 + 7 + 2 ^ e = 2 ^ (e + s))
    (u : ℕ) (hu : 0 < u) (hus : 3 * u ∣ s) : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4 := by
  obtain ⟨hpow, hmod⟩ := octal_repunit_properties u
  have hd := (Nat.pow_sub_one_dvd_pow_sub_one 2 hus).trans (mersenne_dvd n e s h)
  rw [hpow, Nat.add_sub_cancel] at hd
  have hud := (dvd_mul_left (octalRepunit u) 7).trans hd
  have hodd : Odd (octalRepunit u) := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    exact Nat.odd_iff.mpr (by rw [octalRepunit]; omega)
  have hclasses := odd_divisor_residue n _ hodd hud
  have hnonzero : octalRepunit u % 7 ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero h0
    apply seven_sq_not_dvd n
    apply dvd_trans _ hd
    exact ⟨v, by rw [hv]; ring⟩
  omega

/-- On the assigned residue class, every three-zero square other than 7^2
must have its extra zero at least seventh from the left. -/
theorem gap_at_least_seven (n : ℕ) (hn : n % 4 = 3) (h7 : 7 < n)
    (ha : OeisA214560.a n = 3) :
    let L := (Nat.digits 2 (n ^ 2)).length
    ∃ e, 3 ≤ e ∧ e + 7 ≤ L ∧ n ^ 2 + 7 + 2 ^ e = 2 ^ L := by
  obtain ⟨e, he, hlen, h⟩ := (odd_square_cases n (by omega) (by omega)).2.2 ha
  let L := (Nat.digits 2 (n ^ 2)).length
  let s := L - e
  have hs : e + s = L := by dsimp [s, L]; omega
  have heq : n ^ 2 + 7 + 2 ^ e = 2 ^ (e + s) := hs ▸ h
  have hpos : 0 < s := by dsimp [s, L]; omega
  have hsodd := three_zero_parity n (e + s) e heq
  have hex5 := gap_divisor_sieve n e s heq 5
  have hex3 : s ≠ 3 := by
    intro heq3
    rw [heq3] at heq
    have := (third_from_left n e he).1 heq
    omega
  have hex1 : s ≠ 1 := by
    intro heq1
    rw [heq1, pow_succ 2 e] at heq
    have hc := OMArn202274H1.ramanujan_nagell n e (by omega)
    have h11 : n = 11 := by omega
    subst n
    exact absurd ha (by decide)
  refine ⟨e, he, ?_, h⟩
  change e + 7 ≤ L
  by_contra! hlt
  have h5 : s = 5 := by omega
  exact hex5 (by rw [h5]) (by decide)

private theorem odd_of_three_zeroes (n : ℕ) (h : OeisA214560.a n = 3) : n % 2 = 1 := by
  by_contra! hn
  have hnpos : n ≠ 0 := by rintro rfl; exact absurd h (by decide)
  let m := n / 2
  have hm : n = 2 * m := by dsimp [m]; omega
  have hmp : 0 < m := by omega
  rw [hm, OMA.R_OeisA214560_conjecture_R1.a_two_mul m hmp] at h
  have hsmall := (all_at_most_two m).1 (by omega)
  have h1 : m ≠ 1 := by
    intro heq
    rw [heq] at h
    exact absurd h (by decide)
  have ht : OeisA214560.a m = 2 := (exactly_two m).2 (by omega)
  omega

/-- Exactly two squares with three binary zeroes start with the three bits 110.
The quotient discards all bits to the right of the leading three. -/
theorem prefix_110 (n : ℕ) :
    (OeisA214560.a n = 3 ∧ n ^ 2 / 2 ^ ((Nat.digits 2 (n ^ 2)).length - 3) = 6) ↔
      n = 7 ∨ n = 21 := by
  constructor
  · rintro ⟨ha, hprefix⟩
    have hn : 3 ≤ n := by
      by_contra! h
      interval_cases n <;> exact absurd ha (by decide)
    obtain ⟨e, he, hlt, h⟩ := (odd_square_cases n hn (odd_of_three_zeroes n ha)).2.2 ha
    let L := (Nat.digits 2 (n ^ 2)).length
    let k := L - 3
    let P : ℕ := 2 ^ k
    have hL : k + 3 = L := by dsimp [k, L]; omega
    change n ^ 2 / P = 6 at hprefix
    change n ^ 2 + 7 + 2 ^ e = 2 ^ L at h
    have hc : n ^ 2 + 7 + 2 ^ e = P * 8 := by
      rwa [← hL, pow_add] at h
    have hp : 0 < P := pow_pos (by decide) k
    have hlo := (Nat.le_div_iff_mul_le hp).1 hprefix.ge
    have hhi := (Nat.div_lt_iff_lt_mul hp).1 (show n ^ 2 / P < 7 by omega)
    have he8 : 8 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    have hek : e = k := by
      rcases lt_trichotomy e k with hsmall | heq | hbig
      · have hbound : 2 ^ (e + 1) ≤ P := Nat.pow_le_pow_right (by decide : 0 < 2) hsmall
        rw [pow_succ] at hbound
        omega
      · exact heq
      · have hbound := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ e by omega)
        change P * 2 ≤ 2 ^ e at hbound
        omega
    have hel : L = e + 3 := by omega
    rw [hel] at h
    have hroots := (third_from_left n e he).1 h
    omega
  · rintro (rfl | rfl) <;> decide

/-- Descending integer Newton iteration. The correctness of the certificate
uses only the final strict inequalities between successive squares. -/
private def lowerBracket (v : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | fuel + 1, g =>
    let next := (g + v / g) / 2
    if next < g then lowerBracket v fuel next else g

private def possibleThree (root : ℕ) : Prop := root = 7 ∨ root = 21 ∨ root = 45

private def pairChecked (L e : ℕ) : Bool :=
  let v := 2 ^ L - 2 ^ e - 7
  let g := lowerBracket v 9 (2 ^ ((L + 1) / 2))
  decide (v = 49 ∨ v = 441 ∨ v = 2025 ∨ (g ^ 2 < v ∧ v < (g + 1) ^ 2))

private theorem checked_pair_sound (n L e : ℕ)
    (h : n ^ 2 + 7 + 2 ^ e = 2 ^ L) (ok : pairChecked L e = true) : possibleThree n := by
  have hv : 2 ^ L - 2 ^ e - 7 = n ^ 2 := by omega
  unfold pairChecked at ok
  rw [hv] at ok
  rcases of_decide_eq_true ok with h7 | h21 | h45 | ⟨hlo, hhi⟩
  · left; nlinarith
  · right; left; nlinarith
  · right; right; nlinarith
  · let g := lowerBracket (n ^ 2) 9 (2 ^ ((L + 1) / 2))
    change g ^ 2 < n ^ 2 at hlo
    change n ^ 2 < (g + 1) ^ 2 at hhi
    rcases le_or_gt n g with hn | hn
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hn 2) hlo).elim
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hn 2) hhi).elim

private def checkedLength (L : ℕ) : Bool :=
  (List.range (L - 4)).all fun j => pairChecked L (j + 3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem verified_lengths : (List.range 257).all checkedLength = true := by decide +kernel

/-- Complete three-zero classification for every square below 2^256. -/
theorem three_zero_window (n : ℕ) (hn : n ^ 2 < 2 ^ 256) :
    OeisA214560.a n = 3 ↔ n = 7 ∨ n = 21 ∨ n = 45 := by
  constructor
  · intro h
    have hn3 : 3 ≤ n := by
      by_contra! hn3
      interval_cases n <;> exact absurd h (by decide)
    let L := (Nat.digits 2 (n ^ 2)).length
    obtain ⟨e, he, hlen, heq⟩ := (odd_square_cases n hn3 (odd_of_three_zeroes n h)).2.2 h
    change e < L at hlen
    change n ^ 2 + 7 + 2 ^ e = 2 ^ L at heq
    have hL : L ≤ 256 := (Nat.digits_length_le_iff (by decide : 1 < 2) _).mpr hn
    have htop := Nat.base_pow_length_digits_le 2 (n ^ 2) (by decide) (by positivity)
    change 2 ^ L ≤ 2 * n ^ 2 at htop
    have he2 : e + 1 < L := by
      by_contra! hc
      have heL : L = e + 1 := by omega
      rw [heL, pow_succ 2 e] at heq htop
      omega
    have hrow := List.all_eq_true.mp verified_lengths L (List.mem_range.mpr (by omega))
    have hcell := List.all_eq_true.mp hrow (e - 3) (List.mem_range.mpr (by omega))
    exact checked_pair_sound n L e heq (by simpa [Nat.sub_add_cancel he] using hcell)
  · rintro (rfl | rfl | rfl) <;> decide

/-- Split j modulo three in n²+D=A*2^j. With c=A*2^(j%3), the integral
point (X,Y)=(c*2^(j/3),c*n) lies on Y²=X³-D*c². -/
theorem mordell_point (n D A j : ℕ) (h : n ^ 2 + D = A * 2 ^ j) :
    let c := A * 2 ^ (j % 3)
    (c * n) ^ 2 + D * c ^ 2 = (c * 2 ^ (j / 3)) ^ 3 := by
  have hj : j = j % 3 + (j / 3) * 3 := by omega
  have hp : 2 ^ j = 2 ^ (j % 3) * (2 ^ (j / 3)) ^ 3 := by
    conv_lhs => rw [hj, pow_add, pow_mul]
  rw [hp] at h
  dsimp only
  linear_combination (A * 2 ^ (j % 3)) ^ 2 * h

/-
The next two propositions isolate the external inputs from Bennett and
Ghadermarzi, *Mordell's equation: a classical approach* (2015).
Their table lists all integral points for 0 < |k| ≤ 10^7. Negative ordinates
are redundant for our natural-number coordinates. These propositions are
explicit hypotheses in the transfer lemmas below.

Source index: https://personal.math.ubc.ca/~bennett/BeGa-data.html .
For k=-112903 the first negative-k PDF skips the row on p. 144. For
k=-451612, p. 471 gives (508,±11430). For k=-1806448 the second negative-k
PDF skips the row on p. 1226.

For the low-zero coefficients k=-(2^e+7)*4^r, the largest |Y| at r=0,1,2
respectively is shown here. A dash means the table lists no point.

| e | r=0 | r=1 | r=2 |
|---|---:|---:|---:|
| 4 | 2 | — | 47577 |
| 6 | 21 | 38 | 940 |
| 8 | — | 26 | — |
| 10 | 331 | — | — |
| 12 | 2394 | — | 404780 |
| 14 | 103 | 40122 | — |
| 16 | — | — | 15893 |
| 18 | — | — | — |
-/
def SeventhGapPoints : Prop :=
  (∀ X Y : ℕ, Y ^ 2 + 112903 ≠ X ^ 3) ∧
  (∀ X Y : ℕ, Y ^ 2 + 451612 = X ^ 3 → Y = 11430) ∧
  (∀ X Y : ℕ, Y ^ 2 + 1806448 ≠ X ^ 3)

def SmallEvenPointBound : Prop :=
  ∀ e r X Y : ℕ, 4 ≤ e → e ≤ 18 → e % 2 = 0 → r < 3 →
    Y ^ 2 + (2 ^ e + 7) * (2 ^ r) ^ 2 = X ^ 3 → Y ≤ 404780

theorem seventh_gap_from_points (points : SeventhGapPoints) (n e : ℕ) :
    n ^ 2 + 7 + 2 ^ e = 2 ^ (e + 7) ↔ n = 45 ∧ e = 4 := by
  constructor
  · intro h
    rw [pow_add] at h
    have hn : n ^ 2 + 7 = 127 * 2 ^ e := by norm_num at h; omega
    have hp := mordell_point n 7 127 e hn
    dsimp only at hp
    obtain ⟨no0, row1, no2⟩ := points
    have hr := Nat.mod_lt e (by decide : 0 < 3)
    interval_cases hr' : e % 3
    · norm_num [hr'] at hp
      exact (no0 _ _ hp).elim
    · norm_num [hr'] at hp
      have hy := row1 _ _ hp
      have hn45 : n = 45 := by omega
      have hv : 2 ^ e = (2 : ℕ) ^ 4 := by rw [hn45] at hn; norm_num at hn ⊢; omega
      exact ⟨hn45, (Nat.pow_right_injective (by decide : 2 ≤ 2)) hv⟩
    · norm_num [hr'] at hp
      exact (no2 _ _ hp).elim
  · rintro ⟨rfl, rfl⟩; decide

theorem outside_window (n : ℕ) (hm : n % 4 = 3) (hn : 7 < n) (ha : OeisA214560.a n = 3) :
    2 ^ 128 ≤ n ∧ 256 < (Nat.digits 2 (n ^ 2)).length := by
  have hbound : 2 ^ 256 ≤ n ^ 2 := by
    by_contra! hsmall
    have := (three_zero_window n hsmall).1 ha
    omega
  constructor
  · by_contra! hlt
    have hs := Nat.pow_lt_pow_left hlt (by decide : 0 < 2).ne'
    have hpow : ((2 : ℕ) ^ 128) ^ 2 = 2 ^ 256 := by rw [← pow_mul]
    omega
  · exact (Nat.lt_digits_length_iff (by decide : 1 < 2) _).2 hbound

/-- The elementary even-length bound is independent of the Mordell tables. -/
theorem even_length_outside_window (n e L : ℕ) (hL : 256 < L) (he : 3 ≤ e)
    (h : n ^ 2 + 7 + 2 ^ e = 2 ^ L) (hEven : L % 2 = 0) : 193 ≤ e := by
  have hEq : L = 2 * (L / 2) := by omega
  have h' := even_length_gap n (L / 2) e (by omega) he (hEq ▸ h)
  omega

/-- In the residue class 3 modulo 4, any further three-zero square has at
least twelve leading ones, and its extra zero is at index 20 or higher. -/
theorem remaining_positions (points : SeventhGapPoints) (small : SmallEvenPointBound)
    (n : ℕ) (hn : n % 4 = 3) (h7 : 7 < n) (ha : OeisA214560.a n = 3) :
    let L := (Nat.digits 2 (n ^ 2)).length
    ∃ e, 20 ≤ e ∧ e + 13 ≤ L ∧ (L % 2 = 0 → 193 ≤ e) ∧ n ^ 2 + 7 + 2 ^ e = 2 ^ L := by
  let L := (Nat.digits 2 (n ^ 2)).length
  obtain ⟨hnBig, hL⟩ := outside_window n hn h7 ha
  change 256 < L at hL
  obtain ⟨e, he, hs7, heq⟩ := gap_at_least_seven n hn h7 ha
  change e + 7 ≤ L at hs7
  change n ^ 2 + 7 + 2 ^ e = 2 ^ L at heq
  have h193 := even_length_outside_window n e L hL he heq
  have he20 : 20 ≤ e := by
    by_contra! heSmall
    have hpar := (three_zero_parity n L e heq).1
    have heEven : e % 2 = 0 := by omega
    have hval : n ^ 2 + (2 ^ e + 7) = 1 * 2 ^ L := by omega
    have hpoint := mordell_point n (2 ^ e + 7) 1 L hval
    simp only [one_mul] at hpoint
    have hy := small e (L % 3) _ _ (by omega) (by omega) heEven (by omega) hpoint
    have hc : 1 ≤ 2 ^ (L % 3) := Nat.one_le_pow _ _ (by decide)
    have hle : n ≤ 2 ^ (L % 3) * n := by simpa using Nat.mul_le_mul_right n hc
    omega
  let s := L - e
  have hsplit : e + s = L := by dsimp [s]; omega
  have hgap : n ^ 2 + 7 + 2 ^ e = 2 ^ (e + s) := hsplit ▸ heq
  have h13 : 13 ≤ s := by
    by_contra! hlt
    have hpar := (three_zero_parity n (e + s) e hgap).1
    have hs7' : 7 ≤ s := by omega
    have hcases : s = 7 ∨ s = 9 ∨ s = 11 := by omega
    rcases hcases with hcase | hcase | hcase
    · rw [hcase] at hgap
      have := (seventh_gap_from_points points n e).1 hgap
      omega
    · have := triple_gap_divisor_sieve n e s hgap 3 (by decide) (by rw [hcase])
      omega
    · exact gap_divisor_sieve n e s hgap 11 (by rw [hcase]) (by decide)
  exact ⟨e, he20, by omega, h193, heq⟩

#print axioms mordell_point
#print axioms seventh_gap_from_points
#print axioms outside_window
#print axioms even_length_outside_window
#print axioms remaining_positions

#print axioms three_zero_window

#print axioms prefix_110

#print axioms triple_gap_divisor_sieve
#print axioms gap_at_least_seven

#print axioms odd_divisor_residue
#print axioms gap_divisor_sieve
#print axioms seven_cube_obstruction
#print axioms third_from_left

#print axioms exactly_two
#print axioms sharp_cutoff
#print axioms three_zero_parity
#print axioms even_length_gap
#print axioms odd_square_cases
#print axioms odd_two_zero_classification
#print axioms two_zero_cutoff
#print axioms all_at_most_two

end SquareZeroGaps
