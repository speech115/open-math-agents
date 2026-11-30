import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic

/-! Finite sieves for the translates of the Fermat tower in Erdős 1209(iii)(c). -/
namespace FermatTowerCoverings

def tower (k : ℕ) := 2 ^ (2 ^ k)

theorem tower_succ (k : ℕ) : tower (k+1) = tower k ^ 2 := by
  simp only [tower, pow_succ (2 : ℕ) k, pow_mul]

/-- An endpoint congruence certifies periodicity of the entire tail. -/
theorem period_tail {a t m : ℕ} (h : tower (a+t) ≡ tower a [MOD m]) (j : ℕ) :
    tower (a+t+j) ≡ tower (a+j) [MOD m] := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simpa only [Nat.add_succ, tower_succ] using ih.pow 2

theorem tower_phase (q : ℕ) :
    tower (2+2*q) ≡ 16 [MOD 91] ∧ tower (3+2*q) ≡ 74 [MOD 91] := by
  induction q with
  | zero => decide
  | succ q ih =>
    constructor
    · rw [show 2+2*(q+1) = 2+2+2*q by omega]
      exact (period_tail (a:=2) (t:=2) (m:=91) (by decide) (2*q)).trans ih.1
    · rw [show 3+2*(q+1) = 3+2+2*q by omega]
      exact (period_tail (a:=3) (t:=2) (m:=91) (by decide) (2*q)).trans ih.2

def caught (n x : ℕ) : Prop := 7 ∣ n+x ∨ 13 ∣ n+x

private lemma caught_mod {n x y : ℕ} (h : x ≡ y [MOD 91]) :
    caught n x ↔ caught (n%91) y := by
  change x%91 = y%91 at h
  simp only [caught, Nat.dvd_iff_mod_eq_zero]
  omega

private theorem residues (r : Fin 91) :
    (caught r 16 ∧ caught r 74) ↔ r.val = 10 ∨ r.val = 82 := by
  revert r
  unfold caught
  decide +kernel

/-- Exactly two offset classes are eliminated by the two primes on the whole tail. -/
theorem cover_iff (n : ℕ) :
    (∀ k ≥ 2, caught n (tower k)) ↔ n%91 = 10 ∨ n%91 = 82 := by
  have hc := residues ⟨n%91, Nat.mod_lt _ (by decide)⟩
  constructor
  · intro h
    exact hc.mp ⟨(caught_mod (tower_phase 0).1).mp (h 2 (by decide)),
      (caught_mod (tower_phase 0).2).mp (h 3 (by decide))⟩
  · intro h k hk
    obtain ⟨he,ho⟩ := hc.mpr h
    let q := (k-2)/2
    have hp : k = 2+2*q ∨ k = 3+2*q := by dsimp [q]; omega
    rcases hp with h | h <;> rw [h]
    · exact (caught_mod (tower_phase _).1).mpr he
    · exact (caught_mod (tower_phase _).2).mpr ho

/-- For every other offset there are arbitrarily large indices escaping both primes. -/
theorem escape_iff (n : ℕ) :
    (∀ K, ∃ k ≥ max K 2, ¬ caught n (tower k)) ↔ n%91 ≠ 10 ∧ n%91 ≠ 82 := by
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := h 2
    have := (cover_iff n).mpr
    constructor <;> intro e
    · exact he (this (Or.inl e) k (by omega))
    · exact he (this (Or.inr e) k (by omega))
  · intro h K
    have hn : ¬ (caught (n%91) 16 ∧ caught (n%91) 74) := by
      intro hc
      exact ((residues ⟨n%91, Nat.mod_lt _ (by decide)⟩).mp hc).elim h.1 h.2
    by_cases he : caught (n%91) 16
    · exact ⟨3+2*K, by omega, fun hc => hn ⟨he,(caught_mod (tower_phase K).2).mp hc⟩⟩
    · exact ⟨2+2*K, by omega, fun hc => he ((caught_mod (tower_phase K).1).mp hc)⟩

/-- The offset one passes even a growing cutoff: every prime divisor exceeds 2^(k+2). -/
theorem one_escapes_growing_cutoff {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hd : p ∣ 1+tower k) : 2^(k+2) < p := by
  have hf : p ∣ Nat.fermatNumber k := by simpa [Nat.fermatNumber,tower,Nat.add_comm] using hd
  obtain ⟨j,hj⟩ := Nat.fermat_primeFactors_one_lt k p hk hp hf
  cases j with
  | zero => simp at hj; exact (hp.ne_one hj).elim
  | succ j => rw [Nat.succ_mul] at hj; omega

/-- The trial-division witness condition in the parent problem excludes both
classes: by index three, the squares of both possible divisors fit. -/
theorem witness_excludes_cover (n : ℕ)
    (h : ∀ K, ∃ k ≥ max K 2, ∀ p : ℕ, p.Prime → 7 ≤ p →
      p^2 ≤ n+tower k → ¬ p ∣ n+tower k) : n%91 ≠ 10 ∧ n%91 ≠ 82 := by
  obtain ⟨k,hk,hs⟩ := h 3
  have hm := Nat.fermatNumber_mono (show 3 ≤ k by omega)
  change 256+1 ≤ tower k+1 at hm
  have hn : ¬ caught n (tower k) := by
    rintro (h7 | h13)
    · exact hs 7 (by decide) (by decide) (by norm_num; omega) h7
    · exact hs 13 (by decide) (by decide) (by norm_num; omega) h13
  have := fun (hc : n%91 = 10 ∨ n%91 = 82) => hn ((cover_iff n).mpr hc k (by omega))
  exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩

/-- Every offset congruent to 1 modulo B! eventually escapes every prime ≤ B.
The same threshold works for every offset in that progression. -/
theorem progression_passes_sieve (B k n : ℕ) (hk : 2 ≤ k) (hB : B ≤ 2^(k+2))
    (hc : n ≡ 1 [MOD B.factorial]) (p : ℕ) (hp : p.Prime) (hle : p ≤ B) :
    ¬ p ∣ n+tower k := by
  have hm := hc.of_dvd (Nat.dvd_factorial hp.pos hle)
  intro hd
  have hzero : n+tower k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hd
  have he : 1+tower k ≡ 0 [MOD p] := (hm.add_right _).symm.trans hzero
  have := one_escapes_growing_cutoff hk hp (Nat.modEq_zero_iff_dvd.mp he)
  omega

#print axioms progression_passes_sieve
#print axioms witness_excludes_cover
#print axioms cover_iff
#print axioms escape_iff
#print axioms one_escapes_growing_cutoff
end FermatTowerCoverings
