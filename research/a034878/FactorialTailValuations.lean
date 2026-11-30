import OMAReductions.R_oeis_a034878_R1
import Mathlib

/-! # Obstructions for even terms of OEIS A034878

A prime occurring e times in a product of factorials forces the whole
factorial of that prime to its e-th power to divide the product.
-/

namespace FactorialTails

open OMA.S_oeis_a034878

/-- Remove disjoint blocks of p consecutive integers. In the last block the
last element contributes p*(b+1), and the other elements supply (p-1)!. -/
theorem blocks {p : ℕ} (hp : 0 < p) (b : ℕ) :
    p.factorial^b * b.factorial ∣ (p*b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := Nat.factorial_mul_factorial_dvd_factorial_add (p-1) (p*b)
    have h1 := mul_dvd_mul_left (p*(b+1)) h
    have he : p*(b+1) = (p-1+p*b)+1 := by rw [Nat.mul_add,Nat.mul_one]; omega
    have step : (p*b).factorial * (p.factorial*(b+1)) ∣ (p*(b+1)).factorial := by
      calc
        _ = (p*(b+1))*((p-1).factorial*(p*b).factorial) := by
          rw [← Nat.mul_factorial_pred hp.ne']; ring
        _ ∣ (p*(b+1))*(p-1+p*b).factorial := h1
        _ = (p*(b+1)).factorial := by conv_rhs => rw [he,Nat.factorial_succ,← he]
    calc
      _ = (p.factorial^b*b.factorial)*(p.factorial*(b+1)) := by
        rw [pow_succ,Nat.factorial_succ]; ring
      _ ∣ _ := (mul_dvd_mul_right ih _).trans step

theorem prime_factorial_power {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p.factorial^(n.factorial.factorization p) ∣ n.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn]
    have hb := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)
    have he : n.factorial.factorization p = (n/p).factorial.factorization p+n/p := by
      simp only [Nat.factorization_def _ hp]
      rw [← padicValNat_mul_div_factorial (p := p) n,padicValNat_factorial_mul]
    rw [he,pow_add,mul_comm]
    exact ((mul_dvd_mul_left _ hb).trans (blocks hp.pos (n/p))).trans
      (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))

private theorem prod_pos (l : List ℕ) : 0 < (l.map Nat.factorial).prod := by
  induction l with
  | nil => decide
  | cons m l ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

/-- A multiplicity-sensitive obstruction for every Jordan–Pólya number. -/
theorem prime_budget {N p : ℕ} (h : IsJordanPolya N) (hp : p.Prime) :
    p.factorial^(N.factorization p) ∣ N := by
  obtain ⟨l,rfl⟩ := h
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.prod_cons,Nat.factorization_mul (Nat.factorial_ne_zero _)
      (prod_pos l).ne',Finsupp.add_apply,pow_add]
    exact Nat.mul_dvd_mul (prime_factorial_power hp m) ih

/-- The valuation budget is inherited by every divisor of a factorial product. -/
theorem divisor_budget {N x p q : ℕ} (h : IsJordanPolya N) (hx : x ∣ N) (hp : p.Prime) :
    x.factorization p*p.factorial.factorization q ≤ N.factorization q := by
  have hn : N ≠ 0 := by obtain ⟨l,rfl⟩ := h; exact (prod_pos l).ne'
  have hx0 : x ≠ 0 := by rintro rfl; exact hn (by simpa using hx)
  have vx := (Nat.factorization_le_iff_dvd hx0 hn).mpr hx p
  have hd := (Nat.pow_dvd_pow p.factorial vx).trans (prime_budget h hp)
  have hq := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.factorial_ne_zero _)) hn).mpr hd q
  simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using hq

/-- Product of the possible odd prime powers when the 3-adic budget is eight.
The respective exponents at 3,5,7,11,13,17,19 are 8,8,4,2,1,1,1. -/
private def oddBudget : ℕ := 3126464324968359375

private theorem bounded_divisor {N x c : ℕ} (h : IsJordanPolya N) (hx : x ∣ N)
    (h3 : N.factorization 3 ≤ 8) (h2 : x.factorization 2 ≤ c) :
    x ∣ 2^c * oddBudget := by
  have hn : N ≠ 0 := by obtain ⟨l,rfl⟩ := h; exact (prod_pos l).ne'
  have hx0 : x ≠ 0 := by rintro rfl; exact hn (by simpa using hx)
  have hD : 2^c * oddBudget ≠ 0 := mul_ne_zero (by positivity) (by decide)
  apply (Nat.factorization_le_iff_dvd hx0 hD).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  by_cases he : p = 2
  · subst p
    exact h2.trans ((Nat.prime_two.pow_dvd_iff_le_factorization hD).mp (dvd_mul_right _ _))
  by_cases hz : x.factorization p = 0
  · simp [hz]
  have cost := divisor_budget (p := p) (q := 3) h hx hp
  have hlt : p < 21 := by
    by_contra! hge
    have hd := (show 3^9 ∣ (21 : ℕ).factorial by decide).trans (Nat.factorial_dvd_factorial hge)
    have hc := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero p)).mp hd
    have he1 : 1 ≤ x.factorization p := by omega
    have hh := Nat.mul_le_mul he1 hc
    omega
  have bound (v e : ℕ) (hv : 3^v ∣ p.factorial) (he : 8 < (e+1)*v)
      (hd : p^e ∣ oddBudget) : x.factorization p ≤ (2^c*oddBudget).factorization p := by
    apply le_trans _ ((hp.pow_dvd_iff_le_factorization hD).mp (hd.trans (dvd_mul_left _ _)))
    by_contra! hlarge
    have hc := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero p)).mp hv
    have hh := Nat.mul_le_mul (show e+1 ≤ x.factorization p by omega) hc
    omega
  have small : ∀ i : Fin 21, i.val.Prime → i.val ≠ 2 →
      i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide
  rcases small ⟨p,hlt⟩ hp he with h|h|h|h|h|h|h <;> change p = _ at h <;> subst p
  · exact bound 1 8 (by decide) (by decide) (by decide)
  · exact bound 1 8 (by decide) (by decide) (by decide)
  · exact bound 2 4 (by decide) (by decide) (by decide)
  · exact bound 4 2 (by decide) (by decide) (by decide)
  · exact bound 5 1 (by decide) (by decide) (by decide)
  · exact bound 6 1 (by decide) (by decide) (by decide)
  · exact bound 8 1 (by decide) (by decide) (by decide)

private def factors : List (ℕ × ℕ) := [(3,8),(5,8),(7,4),(11,2),(13,1),(17,1),(19,1)]

private def mass (fs : List (ℕ × ℕ)) : ℕ := (fs.map (fun pe => pe.1^pe.2)).prod

private def visit (test : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], a => test a
  | (p,e)::fs, a => (List.range (e+1)).all (fun i => visit test fs (a*p^i))

private theorem visit_sound (test : ℕ → Bool) (fs : List (ℕ × ℕ))
    (hp : ∀ pe ∈ fs, pe.1.Prime) (a : ℕ) (h : visit test fs a = true)
    {s : ℕ} (hs : s ∣ mass fs) : test (a*s) = true := by
  induction fs generalizing a s with
  | nil =>
    have he : s = 1 := Nat.eq_one_of_dvd_one hs
    simpa [he,visit] using h
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    change s ∣ p^e * mass fs at hs
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hs
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (hp _ List.mem_cons_self)).mp hu
    have hh := List.all_eq_true.mp h i (List.mem_range.mpr (show i < e+1 by omega))
    simpa only [Nat.mul_assoc] using ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ hh hv

private def known : List ℕ := [4,6,8,10,12,16,36,64,96,120,144,256,4096,14400]

private theorem known_sound {k : ℕ} (h : k ∈ known) : IsJordanPolya k ∨ k=10 := by
  simp only [known,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k
  · exact Or.inl ⟨[2,2],by decide⟩
  · exact Or.inl ⟨[3],by decide⟩
  · exact Or.inl ⟨[2,2,2],by decide⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨[2,3],by decide⟩
  · exact Or.inl ⟨List.replicate 4 2,by decide⟩
  · exact Or.inl ⟨[3,3],by decide⟩
  · exact Or.inl ⟨List.replicate 6 2,by decide⟩
  · exact Or.inl ⟨[2,2,2,2,3],by decide⟩
  · exact Or.inl ⟨[5],by decide⟩
  · exact Or.inl ⟨[2,2,3,3],by decide⟩
  · exact Or.inl ⟨List.replicate 8 2,by decide⟩
  · exact Or.inl ⟨List.replicate 12 2,by decide⟩
  · exact Or.inl ⟨[5,5],by decide⟩

private def primeCheck (N : ℕ) : Bool :=
  factors.all (fun pe => (List.range 9).all
    (fun e => decide (pe.1^e ∣ N → pe.1.factorial^e ∣ N)))

private theorem check_true {N : ℕ} (h : IsJordanPolya N) : primeCheck N = true := by
  apply List.all_eq_true.mpr
  intro pe hpe
  have primes : factors.all (fun pe => decide pe.1.Prime) = true := by decide
  have hp : pe.1.Prime := of_decide_eq_true (List.all_eq_true.mp primes pe hpe)
  have hn : N ≠ 0 := by obtain ⟨l,rfl⟩ := h; exact (prod_pos l).ne'
  apply List.all_eq_true.mpr
  intro e _
  apply decide_eq_true
  intro hd
  exact (Nat.pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hn).mp hd)).trans (prime_budget h hp)

private def endpoint (s : ℕ) : Bool :=
  let k := s+1
  decide (k < 3) || decide (¬ k*s ∣ 2^128*oddBudget) || known.contains k ||
    (List.range 21).all (fun d =>
      decide (d < 2 ∨ k ≤ 2*d) || decide (¬ k.descFactorial d ∣ 2^1300*oddBudget) ||
        !(primeCheck (k.descFactorial d)))

private theorem certified : visit endpoint factors 1 = true := by
  change (List.range 9).all _ = true
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  interval_cases i <;> decide +kernel

private theorem prefix_dvd (k : ℕ) {a b : ℕ} (h : a ≤ b) : k.descFactorial a ∣ k.descFactorial b := by
  induction b, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ b _ ih => exact ih.trans (dvd_mul_left _ _)

private theorem two_bound {z u : ℕ} (hz : 0 < z) (hu : z ≤ 2^u) : z.factorization 2 ≤ u := by
  by_contra! h
  have hd := (Nat.pow_dvd_pow 2 (show u+1 ≤ z.factorization 2 by omega)).trans (Nat.ordProj_dvd z 2)
  have hle := Nat.le_of_dvd hz hd
  rw [pow_succ] at hle
  have := Nat.two_pow_pos u
  omega

set_option maxRecDepth 8000 in
/-- No size cutoff on k. For any even k and any suffix of length at least two
strictly less than k/2, a factorial product with at most eight factors of
three can only end at a Jordan–Pólya number or at ten. -/
theorem low_three_tail {k d : ℕ} (hk : 3 ≤ k) (he : 2 ∣ k) (hd : 2 ≤ d)
    (hshort : 2*d < k) (h : IsJordanPolya (k.descFactorial d))
    (hv : (k.descFactorial d).factorization 3 ≤ 8) : IsJordanPolya k ∨ k=10 := by
  let N := k.descFactorial d
  have hn : 0 < N := by dsimp only [N]; obtain ⟨l,hl⟩ := h; rw [← hl]; exact prod_pos l
  have hpair : k*(k-1) ∣ N := by
    simpa [N,Nat.descFactorial,Nat.mul_comm] using prefix_dvd k hd
  have hodd : ¬ 2 ∣ k-1 := by omega
  have hs : k-1 ∣ oddBudget := by
    have hh := bounded_divisor (c := 0) h ((dvd_mul_left (k-1) k).trans hpair) hv
      (by simp [Nat.factorization_eq_zero_of_not_dvd hodd])
    simpa using hh
  have hK : k ≤ 2^62 := by
    have := Nat.le_of_dvd (by decide : 0 < oddBudget) hs
    have : oddBudget+1 ≤ 2^62 := by decide
    omega
  have hd20 : d < 21 := by
    by_contra! hge
    have hh := ((show 3^9 ∣ (21 : ℕ).factorial by decide).trans
      (Nat.factorial_dvd_factorial hge)).trans (Nat.factorial_dvd_descFactorial k d)
    have hh' : 9 ≤ (k.descFactorial d).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp hh
    omega
  have hpairBound : k*(k-1) ≤ 2^128 :=
    (Nat.mul_le_mul hK (show k-1 ≤ 2^62 by omega)).trans (by decide)
  have hNBound : N ≤ 2^1300 := calc
    N ≤ k^d := Nat.descFactorial_le_pow _ _
    _ ≤ (2^62)^d := Nat.pow_le_pow_left hK _
    _ ≤ (2^62)^20 := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have bPair := bounded_divisor h hpair hv (two_bound (Nat.mul_pos (by omega) (by omega)) hpairBound)
  have bTail := bounded_divisor h (dvd_refl N) hv (two_bound hn hNBound)
  have primes : factors.all (fun pe => decide pe.1.Prime) = true := by decide
  have ok := visit_sound endpoint factors (fun pe hp => of_decide_eq_true (List.all_eq_true.mp primes pe hp))
    1 certified (show k-1 ∣ mass factors by rwa [show mass factors = oddBudget by decide])
  rw [one_mul] at ok
  simp only [endpoint,show k-1+1=k by omega,Bool.or_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at ok
  rcases ok with ((hsmall|hfail)|hknown)|hall
  · omega
  · exact (hfail bPair).elim
  · exact known_sound hknown
  · have hh := List.all_eq_true.mp hall d (List.mem_range.mpr hd20)
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hh
    rcases hh with ((hbad|hbad)|hbad)|hbad
    · omega
    · omega
    · exact (hbad bTail).elim
    · simp [check_true h] at hbad

/-- If a prime lies close enough below k that the suffix after it contains
at most eight factors of three, the even converse is settled at k. The
largest-prime cancellation is the argument of OMA reduction R2, retaining
the upper bound on the length of the residual suffix. -/
theorem even_after_prime {k p : ℕ} (hk : 3 ≤ k) (he : 2 ∣ k)
    (hp : p.Prime) (hpk : p ≤ k) (h3 : ¬ 19683 ∣ k.descFactorial (k-p))
    (hs : InA034878 k) : IsJordanPolya k ∨ k=10 := by
  obtain ⟨l,hlt,hprod⟩ := hs
  let P := Nat.findGreatest Nat.Prime k
  have hP : P.Prime := Nat.findGreatest_spec hpk hp
  have hpP : p ≤ P := Nat.le_findGreatest hpk hp
  obtain ⟨b,hb,hhalf,hup⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  have hbP : b ≤ P := Nat.le_findGreatest (show b ≤ k by omega) hb
  have hdiv : P ∣ (l.map Nat.factorial).prod := by
    rw [hprod]; exact Nat.dvd_factorial hP.pos (Nat.findGreatest_le k)
  have split (w : List ℕ) (hw : P ∣ (w.map Nat.factorial).prod) :
      ∃ m ∈ w, P ≤ m ∧ ∃ rest : List ℕ,
        (w.map Nat.factorial).prod = m.factorial*(rest.map Nat.factorial).prod := by
    induction w with
    | nil => exact (hP.not_dvd_one (by simpa using hw)).elim
    | cons a t ih =>
      rw [List.map_cons,List.prod_cons] at hw
      rcases hP.dvd_mul.mp hw with ha|ht
      · exact ⟨a,List.mem_cons_self,hP.dvd_factorial.mp ha,t,rfl⟩
      · obtain ⟨m,hm,hmP,v,hv⟩ := ih ht
        exact ⟨m,List.mem_cons_of_mem _ hm,hmP,a::v,by simp only [List.map_cons,List.prod_cons,hv]; ring⟩
  obtain ⟨m,hm,hpm,w,hw⟩ := split l hdiv
  have hmk := hlt m hm
  let d := k-m
  have hf := Nat.factorial_mul_descFactorial (show d ≤ k by dsimp [d]; omega)
  rw [show k-d=m by dsimp [d]; omega] at hf
  rw [hprod,← hf] at hw
  have ht : IsJordanPolya (k.descFactorial d) :=
    ⟨w,(Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) hw).symm⟩
  by_cases one : d=1
  · exact Or.inl (by simpa [one] using ht)
  · apply low_three_tail hk he (by dsimp [d] at *; omega) (by dsimp [d] at *; omega) ht
    by_contra! hh
    have hd := (Nat.pow_dvd_pow 3 (show 9 ≤ (k.descFactorial d).factorization 3 by omega)).trans
      (Nat.ordProj_dvd _ 3)
    exact h3 (hd.trans (prefix_dvd k (show d ≤ k-p by dsimp [d]; omega)))

end FactorialTails

#print axioms FactorialTails.prime_budget
#print axioms FactorialTails.low_three_tail
#print axioms FactorialTails.even_after_prime
