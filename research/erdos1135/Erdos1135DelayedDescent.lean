import FormalConjectures.Wikipedia.CollatzConjecture

/-! Arbitrarily delayed but certified descent in the Collatz H2 residue 255 modulo 256. -/

open CollatzConjecture Function

namespace Erdos1135DelayedDescent

private theorem odd_step (b : ℕ) (hb : 0 < b) :
    collatzStep (2*b-1) = 2*(3*b-1) := by
  simp only [collatzStep, Nat.even_iff]
  split <;> omega

private theorem even_step (b : ℕ) : collatzStep (2*b) = b := by
  simp [collatzStep]

/-- Each odd/even pair removes one factor of two from n+1 and
replaces it by a factor of three. No intermediate value drops below n. -/
theorem odd_pairs (j a : ℕ) (ha : 0 < a) :
    let n := 2^j*a-1
    collatzStep^[2*j] n = 3^j*a-1 ∧ ∀ i ≤ 2*j, n ≤ collatzStep^[i] n := by
  dsimp only
  induction j generalizing a with
  | zero => simp; omega
  | succ j ih =>
    let b := 2^j*a
    have hb : 0 < b := by dsimp [b]; positivity
    have start : 2^(j+1)*a-1 = 2*b-1 := by dsimp [b]; ring_nf
    have next : collatzStep^[2] (2*b-1) = 3*b-1 := by
      change collatzStep (collatzStep _) = _
      rw [odd_step b hb, even_step]
    obtain ⟨last, stays⟩ := ih (3*a) (by omega)
    rw [show 2^j*(3*a) = 3*b by dsimp [b]; ring] at last stays
    rw [start]
    constructor
    · rw [show 2*(j+1) = 2*j+2 by omega, iterate_add_apply, next, last]
      rw [pow_succ]; congr 1; ring
    · intro i hi
      rcases i with _ | _ | i
      · exact le_rfl
      · change 2*b-1 ≤ collatzStep (2*b-1)
        rw [odd_step b hb]; omega
      · rw [show i+1+1 = i+2 by omega, iterate_add_apply, next]
        exact le_trans (by omega : 2*b-1 ≤ 3*b-1) (stays i (by omega))

private theorem halvings (j q : ℕ) : collatzStep^[j] (2^j*q) = q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply, show 2^(j+1)*q = 2*(2^j*q) by ring, even_step, ih]

/-- During the halving block, the first strict descent is controlled entirely
by the two powers: the additive correction cannot change the comparison. -/
theorem descent_at_iff (j a h : ℕ) (hh : h ≤ j) (ha : 2^j ≤ a)
    (hdiv : 2^j ∣ 3^j*a-1) :
    collatzStep^[2*j+h] (2^j*a-1) < 2^j*a-1 ↔ 3^j < 2^h*2^j := by
  have hp : 0 < (2:ℕ)^j := by positivity
  have ha0 : 0 < a := by omega
  have hpH : 0 < (2:ℕ)^h := by positivity
  have hHa : 2^h ≤ a := (Nat.pow_le_pow_right (by decide) hh).trans ha
  obtain ⟨q,hq⟩ := (pow_dvd_pow 2 hh).trans hdiv
  rw [add_comm (2*j) h, iterate_add_apply, (odd_pairs j a ha0).1, hq, halvings,
    ← Nat.mul_lt_mul_left hpH]
  have hs : 0 < 2^j*a := by positivity
  have ht : 0 < 3^j*a := by positivity
  have he : 2^h*(2^j*a-1) + 2^h = 2^h*(2^j*a) := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
  rw [← hq]
  constructor
  · intro hlt
    by_contra! hle
    have := Nat.mul_le_mul_right a hle
    nlinarith [Nat.sub_add_cancel ht]
  · intro hlt
    have := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hlt)
    nlinarith [Nat.sub_add_cancel ht]

theorem descent (j a : ℕ) (hj : 0 < j) (ha : 2^j ≤ a)
    (hdiv : 2^j ∣ 3^j*a-1) : collatzStep^[3*j] (2^j*a-1) < 2^j*a-1 := by
  rw [show 3*j = 2*j+j by omega, descent_at_iff j a j le_rfl ha hdiv, ← mul_pow]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

/-- The CRT produces one progression of multipliers a, hence infinitely many
seeds for each run length. Its slope is 9 times 2^j. -/
theorem progression (j : ℕ) (hj : 8 ≤ j) :
    ∃ base : ℕ, ∀ t : ℕ,
      let a := base + 9*2^j*t
      let n := 2^j*a-1
      1 < n ∧ n%9 = 5 ∧ n%256 = 255 ∧
      (∀ i ≤ 2*j, n ≤ collatzStep^[i] n) ∧ collatzStep^[3*j] n < n := by
  let m := 2^j
  have hm : 256 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have cp : m.Coprime 9 := (by decide : Nat.Coprime 2 9).pow_left j
  obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_of_coprime 1
    (((by decide : Nat.Coprime 3 2).pow_left j).pow_right j) (by positivity : 2^j ≠ 0)
  obtain ⟨v, _, hv⟩ := Nat.exists_mul_mod_eq_of_coprime 6 cp (by decide)
  let r := Nat.chineseRemainder cp u v
  refine ⟨r.val+9*m, fun t => ?_⟩
  dsimp only
  let a := r.val + 9*m + 9*m*t
  have ha : m ≤ a := by dsimp [a]; omega
  have h1 : a ≡ u [MOD m] := by
    change r.val+9*m+9*m*t ≡ u [MOD m]
    rw [show r.val+9*m+9*m*t = r.val+m*(9+9*t) by ring, Nat.add_modulus_mul_modEq_iff]
    exact r.property.1
  have h2 : a ≡ v [MOD 9] := by
    change r.val+9*m+9*m*t ≡ v [MOD 9]
    rw [show r.val+9*m+9*m*t = r.val+9*(m+m*t) by ring, Nat.add_modulus_mul_modEq_iff]
    exact r.property.2
  have h3 := (h1.mul_left (3^j)).trans (show 3^j*u ≡ 1 [MOD m] from hu)
  have h9 := (h2.mul_left m).trans (show m*v ≡ 6 [MOD 9] from hv)
  have ha0 : 0 < a := by omega
  have hpos : 1 ≤ 3^j*a := Nat.mul_pos (pow_pos (by decide) _) ha0
  have hd : m ∣ 3^j*a-1 := (Nat.modEq_iff_dvd' hpos).mp h3.symm
  have h256 : 256 ∣ m*a := dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) a
  have hzero := Nat.mod_eq_zero_of_dvd h256
  change m*a % 9 = 6 % 9 at h9
  change 1 < m*a-1 ∧ (m*a-1)%9 = 5 ∧ (m*a-1)%256 = 255 ∧ _ ∧ _
  have large : 256 ≤ m*a := le_trans hm (Nat.le_mul_of_pos_right m (by omega))
  exact ⟨by omega, by omega, by omega, (odd_pairs j a (by omega)).2, descent j a (by omega) ha hd⟩

/-- No fixed number of ordinary iterations certifies all of H2, even
when restricted to seeds for which a later strict descent is proved. -/
theorem beyond_every_window (window lower : ℕ) :
    ∃ n > lower, 1 < n ∧ n%9 = 5 ∧ n%256 = 255 ∧
      (∀ i ≤ window, n ≤ collatzStep^[i] n) ∧ ∃ k, collatzStep^[k] n < n := by
  let j := 8+window
  obtain ⟨base, all⟩ := progression j (by dsimp [j]; omega)
  let m := 2^j
  have hm : 0 < m := by dsimp [m]; positivity
  let t := lower+2
  let a := base+9*m*t
  have ht : t ≤ 9*m*t := Nat.le_mul_of_pos_left t (by positivity)
  have hbig : a ≤ m*a := Nat.le_mul_of_pos_left a hm
  obtain ⟨hn,h9,h256,early,late⟩ := all t
  exact ⟨m*a-1, by dsimp [a,t] at *; omega, hn, h9, h256,
    fun i hi => early i (by dsimp [j]; omega), 3*j, late⟩

#print axioms beyond_every_window
#print axioms odd_pairs
#print axioms descent_at_iff
#print axioms descent
#print axioms progression
end Erdos1135DelayedDescent
