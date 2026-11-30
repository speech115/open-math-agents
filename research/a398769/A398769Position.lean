import Mathlib

/-! The second digit 5 in the two-five branch of OEIS A398769 is uniquely
determined at logarithmic seven-adic precision. The quotient recurrence and
the injective low-residue index justify the finite verification in search.cpp.
The decimal encoding is also given in Left to Solve PR 117940. -/
namespace A398769Position

theorem phase {n j : ℕ} (hn : 3 ≤ n)
    (hit : 7*10^n ≡ 25+18*10^j [MOD 7^(n-2)]) : j%6=3 := by
  have h7 := hit.of_dvd (dvd_pow_self 7 (by omega : n-2≠0))
  have period : 10^j ≡ 10^(j%6) [MOD 7] := by
    conv_lhs => rw [← Nat.mod_add_div j 6, pow_add,pow_mul]
    simpa using ((show 10^6 ≡ 1 [MOD 7] by decide).pow (j/6)).mul_left (10^(j%6))
  have h := h7.trans ((period.mul_left 18).add_left 25)
  have table : ∀ i : Fin 6, (25+18*10^i.val)%7=0 → i.val=3 := by decide
  apply table ⟨j%6,Nat.mod_lt _ (by decide)⟩
  change _ %7 = _ %7 at h
  simpa using h.symm

private theorem lift_distinct {d s : ℕ} (hd : 0<d)
    (hit : 1 ≡ (10^6)^d [MOD 7^(s+1)]) : 7^s ≤ d := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpos : 1 < ((10:ℕ)^6)^d := Nat.one_lt_pow (by omega) (by decide)
  have dvd := (Nat.modEq_iff_dvd' hpos.le).mp hit
  have lv := (Nat.pow_dvd_iff_le_padicValNat (by decide : 7 ≠ 1) (by omega : (10^6)^d-1≠0)).mp dvd
  have hLTE := padicValNat.pow_sub_pow (p := 7) (by decide : Odd 7)
    (x := 10^6) (y := 1) (by decide) (by decide) (by decide) (n := d) (by omega)
  have hbase : padicValNat 7 (10^6-1) = 1 := by decide +kernel
  simp only [one_pow, hbase] at hLTE
  exact Nat.le_of_dvd hd ((Nat.pow_dvd_iff_le_padicValNat (by decide : 7 ≠ 1)
    (by omega : d≠0)).mpr (by omega))

/-- At precision 7^(s+1), different positions 6b+3 in a block of
7^s successive b-values have different right-hand residues. -/
theorem distinguish {b c s : ℕ} (lt : b < c)
    (h : 25+18*10^(6*b+3) ≡ 25+18*10^(6*c+3) [MOD 7^(s+1)]) : 7^s ≤ c-b := by
  have strip := Nat.ModEq.add_left_cancel' 25 h
  have exp (i : ℕ) : 18*10^(6*i+3) = 18000*(10^6)^i := by rw [pow_add,pow_mul]; ring
  rw [exp,exp] at strip
  have cop := (show Nat.Coprime 7 18000 by decide).pow_left (s+1)
  have hh := Nat.ModEq.cancel_left_of_coprime cop strip
  have hh' : ((10^6)^b)*1 ≡ ((10^6)^b)*((10^6)^(c-b)) [MOD 7^(s+1)] := by
    simpa only [mul_one, ← pow_add, Nat.add_sub_of_le lt.le] using hh
  have cop' := ((show Nat.Coprime 7 (10^6) by decide).pow_left (s+1)).pow_right b
  exact lift_distinct (by omega) (Nat.ModEq.cancel_left_of_coprime cop' hh')

private theorem find_unique {l : List ℕ} {p : ℕ → Bool} {b : ℕ}
    (hm : b ∈ l) (good : p b) (unique : ∀ c ∈ l, p c → c=b) : l.find? p = some b := by
  cases hx : l.find? p with
  | none => exact (List.find?_eq_none.mp hx b hm good).elim
  | some c => rw [unique c (List.mem_of_find?_eq_some hx) (List.find?_some hx)]

theorem recover {n j : ℕ} (hn : 10001 ≤ n) (hj : j<n)
    (hit : 7*10^n ≡ 25+18*10^j [MOD 7^(n-2)]) :
    j=6*(j/6)+3 ∧
    (List.range ((n+2)/6)).find? (fun b => decide
      (7*10^n ≡ 25+18*10^(6*b+3) [MOD 7^min (n-2) (Nat.log 7 n+2)]))=some (j/6) := by
  have hp := phase (by omega) hit
  have form : j=6*(j/6)+3 := by omega
  have small (k : ℕ) : k+4<7^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ _ (k+1)]; omega
  have e := small (n-4)
  rw [show n-4+1=n-3 by omega, show n-4+4=n by omega] at e
  have lg := Nat.log_lt_of_lt_pow (by omega : n≠0) e
  have hmin : min (n-2) (Nat.log 7 n+2) = Nat.log 7 n+2 := min_eq_right (by omega)
  have mod := hit.of_dvd (pow_dvd_pow 7 (show Nat.log 7 n+2 ≤ n-2 by omega))
  have m0 : 7*10^n ≡ 25+18*10^(6*(j/6)+3) [MOD 7^(Nat.log 7 n+2)] := by
    rwa [← form]
  refine ⟨form,?_⟩
  rw [hmin]
  apply find_unique (List.mem_range.mpr (by omega)) (decide_eq_true m0)
  intro c hc ok
  have hm := of_decide_eq_true ok
  have cr := List.mem_range.mp hc
  have size := Nat.lt_pow_succ_log_self (by decide : 1<7) n
  rcases lt_trichotomy c (j/6) with a | a | a
  · have far := distinguish a (hm.symm.trans m0); omega
  · exact a
  · have far := distinguish a (m0.symm.trans hm); omega

/-- After writing the interior position as 6b+3 the right side is divisible
by seven. Indexing these quotients uses all seven-adic digits efficiently. -/
def quotient (b : ℕ) := (25+18*10^(6*b+3))/7

theorem quotient_spec (b : ℕ) : 7*quotient b = 25+18*10^(6*b+3) := by
  have cycle := (show 10^6 ≡ 1 [MOD 7] by decide).pow b
  have hm : 10^(6*b+3) ≡ 10^3 [MOD 7] := by
    rw [pow_add,pow_mul]; simpa only [one_pow, one_mul] using cycle.mul_right (10^3 : ℕ)
  have h := (hm.mul_left 18).add_left 25
  have zero : 25+18*10^(6*b+3) ≡ 0 [MOD 7] := h.trans (by decide)
  exact Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp zero)

theorem quotient_step (b : ℕ) : quotient (b+1) + 3571425 = 1000000*quotient b := by
  have ha := quotient_spec b
  have hb := quotient_spec (b+1)
  rw [show 6*(b+1)+3 = (6*b+3)+6 by omega,pow_add] at hb
  omega

theorem quotient_start : quotient 0 = 2575 := by decide

theorem index_injective {b c s : ℕ} (hb : b < 7^s) (hc : c < 7^s)
    (eq : quotient b ≡ quotient c [MOD 7^s]) : b=c := by
  have both := eq.mul_left' 7
  rw [quotient_spec,quotient_spec,← pow_succ'] at both
  rcases lt_trichotomy b c with h | h | h
  · have far := distinguish h both; omega
  · exact h
  · have far := distinguish h both.symm; omega

/-- This is the exact necessary condition used by the larger finite search. -/
theorem large_search_condition {n j : ℕ} (hn : 25 ≤ n) (hj : j<n)
    (hit : 7*10^n ≡ 25+18*10^j [MOD 7^(n-2)]) :
    ∃ b, j=6*b+3 ∧ 6*b+3<n ∧ 10^n ≡ quotient b [MOD 7^22] := by
  have hp := phase (by omega) hit
  have form : j=6*(j/6)+3 := by omega
  have h := hit.of_dvd (pow_dvd_pow 7 (show 23 ≤ n-2 by omega))
  change 7*10^n ≡ 25+18*10^j [MOD 7*7^22] at h
  conv at h => rhs; rw [form, ← quotient_spec]
  exact ⟨j/6,form,by omega,Nat.ModEq.mul_left_cancel' (by decide : 7 ≠ 0) h⟩

#print axioms recover
#print axioms quotient_start
#print axioms quotient_step
#print axioms index_injective
#print axioms large_search_condition
end A398769Position
