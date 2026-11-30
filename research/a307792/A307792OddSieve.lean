import Mathlib

/-!
A uniform bound on odd-index solutions of OEIS A307792 in blocks of exponents.
For n = 3^v 7^w, every digit of T(n) at a solution lies in {1,3,7,9}.
Within a single phase v = A+4i, LTE for 81^e-1 distinguishes i modulo
5^d by the residue of n modulo 5^(d+1). The triangular map is injective
on the relevant residue class: the singular residue n = 2 mod 5 forces
the forbidden final digit 8. Thus distinct hits in the block give distinct
suffixes of at most d+1 digits. Four letters yield a bound of order 4^d
in a block of length 5^d, uniformly in A and w.

The finite count includes short triangular numbers (no leading-zero convention).
Problem source: https://oeis.org/A307792 (equality conjecture in Comments).
Related work: PR 112901 in lefttosolve2/open-math-agents treats obstructions
modulo 200. The counting argument here uses arbitrarily many decimal places.
Credit: @speech115.
-/
namespace A307792OddSieve

def tri (n : ℕ) := n*(n+1)/2
def hit (n : ℕ) : Prop := (Nat.digits 10 (tri n)).prod = n
instance (n : ℕ) : Decidable (hit n) := inferInstanceAs (Decidable (_ = _))

private def alphabet : Finset ℕ := {1,3,7,9}
private def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | d+1 => insert [] (Finset.image₂ List.cons alphabet (words d))

private lemma word_count (d : ℕ) : 3*(words d).card+1 ≤ 4^(d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hs := Finset.card_insert_le ([] : List ℕ) (Finset.image₂ List.cons alphabet (words d))
    have ht := Finset.card_image₂_le List.cons alphabet (words d)
    rw [show alphabet.card = 4 by decide] at ht
    rw [words, pow_succ (4:ℕ) (d+1)]
    omega

private lemma take_mem (d : ℕ) (L : List ℕ) (h : ∀ x ∈ L, x ∈ alphabet) :
    L.take d ∈ words d := by
  induction d generalizing L with
  | zero => simp [words]
  | succ d ih =>
    cases L with
    | nil => simp [words]
    | cons a l =>
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image₂.mpr ⟨a,h a (by simp),l.take d,ih l (by grind),rfl⟩

private lemma allowed {n : ℕ} (hc : n.Coprime 10) (hh : hit n) :
    ∀ x ∈ Nat.digits 10 (tri n), x ∈ alphabet := by
  intro x hx
  have h := List.dvd_prod hx
  rw [show (Nat.digits 10 (tri n)).prod = n from hh] at h
  have hcop := Nat.Coprime.of_dvd_left h hc
  have hlt := Nat.digits_lt_base (by decide : 1 < 10) hx
  have finite : ∀ y : Fin 10, y.val.Coprime 10 → y.val ∈ alphabet := by decide
  exact finite ⟨x,hlt⟩ hcop

private lemma pow_mod20 (a : ℕ) (h : a%20 ∈ ([1,3,7,9] : List ℕ)) (v : ℕ) :
    a^v%20 ∈ ([1,3,7,9] : List ℕ) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    rcases h with h|h|h|h <;> rcases ih with hi|hi|hi|hi <;> rw [h,hi] <;> decide

private lemma regular (v w : ℕ) (hh : hit (3^v*7^w)) : (3^v*7^w)%5 ≠ 2 := by
  let n := 3^v*7^w
  have h20 : n%20 ∈ ([1,3,7,9] : List ℕ) := by
    have h := pow_mod20 3 (by decide) v
    have g := pow_mod20 7 (by decide) w
    dsimp [n]; rw [Nat.mul_mod]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    rcases h with h|h|h|h <;> rcases g with g|g|g|g <;> rw [h,g] <;> decide
  have hc : n.Coprime 10 := Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 10).pow_left _) ((by decide : Nat.Coprime 7 10).pow_left _)
  change n%5 ≠ 2
  intro he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h20
  have hn : n%20 = 7 := by omega
  have ht : 2*tri n = n*(n+1) := by
    rw [tri, Nat.mul_comm 2, Nat.div_mul_cancel (Nat.two_dvd_mul_add_one _)]
  have hs : n*(n+1)%20 = 16 := by
    rw [Nat.mul_mod, Nat.add_mod, hn]
  have hd : tri n % 10 = 8 := by omega
  have hm : tri n % 10 ∈ Nat.digits 10 (tri n) := by
    rw [Nat.digits_def' (by decide) (show 0 < tri n by omega)]
    simp
  have ha := allowed hc hh _ hm
  rw [hd] at ha
  exact (by decide : 8 ∉ alphabet) ha

private lemma cancel_tri {m a b : ℕ} (hc : m.Coprime (a+b+1))
    (h : tri a ≡ tri b [MOD m]) : a ≡ b [MOD m] := by
  have ht (x : ℕ) : 2*tri x = x*(x+1) := by
    rw [tri, Nat.mul_comm 2, Nat.div_mul_cancel (Nat.two_dvd_mul_add_one _)]
  have he := h.mul_left 2
  rw [ht,ht] at he
  have h' := he.add_right (a*b)
  apply Nat.ModEq.cancel_left_of_coprime hc
  convert h' using 1 <;> ring

/-- LTE makes the powers of 81 distinct modulo 5^(d+1) on a block of length 5^d. -/
private lemma inject_pow {d i j : ℕ} (hi : i < 5^d) (hj : j < 5^d)
    (h : 81^i ≡ 81^j [MOD 5^(d+1)]) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hle
  by_contra hn
  have he : e ≠ 0 := by omega
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc := ((by decide : Nat.Coprime 5 81).pow_left (d+1)).pow_right i
  rw [pow_add 81 i e] at h
  have ho : 1 ≡ 81^e [MOD 5^(d+1)] := Nat.ModEq.cancel_left_of_coprime hc (by simpa using h)
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp ho
  have hpos : 1 < (81:ℕ)^e := one_lt_pow₀ (by decide) he
  have hv := (padicValNat_dvd_iff_le (by omega : 81^e-1 ≠ 0)).mp hd
  have hl := padicValNat.pow_sub_pow (p:=5) (x:=81) (y:=1) (by decide) (by decide) (by decide) (by decide) he
  simp only [one_pow] at hl
  have h2 : ¬ 2 ≤ padicValNat 5 (81-1) := fun hl => (by decide : ¬ 5^2 ∣ 81-1) ((padicValNat_dvd_iff_le (by decide)).mpr hl)
  rw [hl] at hv
  have hdiv : 5^d ∣ e := (padicValNat_dvd_iff_le he).mpr (by omega)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero he) hdiv
  omega

def block (A w d : ℕ) := (Finset.range (5^d)).filter fun i => hit (3^(A+4*i)*7^w)

/-- Uniform bound in both the starting exponent A and the exponent w of seven.
Allowing suffixes of any length up to d+1 includes the exceptional small indices. -/
theorem block_bound (A w d : ℕ) : 3*(block A w d).card+1 ≤ 4^(d+2) := by
  let C := 3^A*7^w
  let N := fun i : ℕ => 3^(A+4*i)*7^w
  have hN (i : ℕ) : N i = C*81^i := by simp only [N,C,pow_add,pow_mul]; ring
  have hc : Nat.Coprime 5 C := Nat.Coprime.mul_right ((by decide : Nat.Coprime 5 3).pow_right _) ((by decide : Nat.Coprime 5 7).pow_right _)
  have hm (i : ℕ) : N i % 5 = C % 5 := by
    have h : (81:ℕ)^i ≡ 1^i [MOD 5] := (show 81 ≡ 1 [MOD 5] by decide).pow i
    simpa only [hN, Nat.ModEq,one_pow,mul_one] using h.mul_left C
  let f := fun i => (Nat.digits 10 (tri (N i))).take (d+1)
  have hcard : (block A w d).card ≤ (words (d+1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hhit := (Finset.mem_filter.mp hi).2
      apply take_mem
      apply allowed _ hhit
      exact Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 10).pow_left _) ((by decide : Nat.Coprime 7 10).pow_left _)
    · intro i hi j hj he
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      have hs : tri (N i) ≡ tri (N j) [MOD 10^(d+1)] := by
        unfold Nat.ModEq
        rw [Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide),Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide)]
        exact congrArg (Nat.ofDigits 10) he
      have hr := regular (A+4*i) w hi'.2
      change N i % 5 ≠ 2 at hr
      have hprime : Nat.Coprime 5 (N i + N j + 1) := by
        apply (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
        rw [Nat.dvd_iff_mod_eq_zero]
        have := hm i
        have := hm j
        omega
      have hn := cancel_tri (hprime.pow_left (d+1)) (hs.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _))
      rw [hN,hN] at hn
      exact inject_pow (Finset.mem_range.mp hi'.1) (Finset.mem_range.mp hj'.1)
        (Nat.ModEq.cancel_left_of_coprime (hc.pow_left _) hn)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hcard) 1).trans (word_count (d+1))

def window (A w M : ℕ) := (Finset.range M).filter fun i => hit (3^(A+i)*7^w)

/-- A bound for consecutive exponents, including all four phases. -/
theorem window_bound (A w M d : ℕ) (hM : M ≤ 4*5^d) :
    (window A w M).card ≤ 4*4^(d+2) := by
  let code (i : ℕ) : (Σ _ : ℕ, ℕ) := ⟨i%4,i/4⟩
  have h : (window A w M).card ≤
      ((Finset.range 4).sigma fun r => block (A+r) w d).card := by
    apply Finset.card_le_card_of_injOn code
    · intro i hi
      obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
      have hlt := Finset.mem_range.mp hi
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),Finset.mem_filter.mpr ⟨?_,?_⟩⟩
      · exact Finset.mem_range.mpr (show i/4 < 5^d by omega)
      · change hit (3^(A+i%4+4*(i/4))*7^w)
        rwa [show A+i%4+4*(i/4)=A+i by omega]
    · intro i _ j _ he
      have hf := congrArg Sigma.fst he
      have hs := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) he
      change i%4=j%4 at hf
      change i/4=j/4 at hs
      omega
  rw [Finset.card_sigma] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ _r ∈ Finset.range 4, 4^(d+2) := Finset.sum_le_sum (fun r _ => by
      have := block_bound (A+r) w d
      omega)
    _ = _ := by simp

/-- Uniform zero upper density of the admissible exponents of 3. Both the
initial exponent and the exponent of 7 can vary with the window length. -/
theorem uniform_zero_density (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ A w : ℕ, ((window A w M).card : ℝ) < ε*M := by
  obtain ⟨D,hD⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 256 by positivity)
    (by norm_num : (4/5:ℝ) < 1)
  refine ⟨5^D,fun M hM A w => ?_⟩
  let d := Nat.log 5 M
  have hp : M ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide) _) hM).ne'
  have hd : D ≤ d := (Nat.le_log_iff_pow_le (by decide) hp).mpr hM
  have hm : M < 5^(d+1) := Nat.lt_pow_succ_log_self (by decide) M
  have hg : (window A w M).card ≤ 256*4^d := by
    have := window_bound A w M (d+1) (by omega)
    convert this using 1
    ring
  have hs : (4/5:ℝ)^d < ε/256 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) hD
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)] at hs
  have hz : (5:ℝ)^d ≤ (M:ℝ) := by exact_mod_cast Nat.pow_log_le_self 5 hp
  calc
    _ ≤ 256*(4:ℝ)^d := by exact_mod_cast hg
    _ < ε*5^d := by linarith
    _ ≤ ε*M := mul_le_mul_of_nonneg_left hz hε.le

/-- The multiplicities and the decimal digit-sum test impose a second,
independent constraint on every odd-index solution. -/
theorem digit_counts (v w : ℕ) (hh : hit (3^v*7^w)) :
    let T := tri (3^v*7^w)
    let L := Nat.digits 10 T
    L.count 7 = w ∧ L.count 3 + 2*L.count 9 = v ∧
      T ≡ L.length + 2*v + 6*w + 4*L.count 9 [MOD 9] := by
  let T := tri (3^v*7^w)
  let L := Nat.digits 10 T
  have hall := allowed (n:=3^v*7^w)
    (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 10).pow_left _)
      ((by decide : Nat.Coprime 7 10).pow_left _)) hh
  have identities (l : List ℕ) (ha : ∀ x ∈ l, x ∈ alphabet) :
      l.prod = 3^(l.count 3+2*l.count 9)*7^(l.count 7) ∧
      l.sum = l.length+2*(l.count 3+2*l.count 9)+6*l.count 7+4*l.count 9 := by
    induction l with
    | nil => simp
    | cons a t ih =>
      obtain ⟨hp,hs⟩ := ih (fun x hx => ha x (by simp [hx]))
      have hm := ha a (by simp)
      simp only [alphabet,Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl <;> constructor <;>
        simp [hp,hs,pow_add,Nat.mul_add] <;> ring
  obtain ⟨hp,hs⟩ := identities L hall
  have he : 3^v*7^w = 3^(L.count 3+2*L.count 9)*7^(L.count 7) :=
    (show L.prod = 3^v*7^w from hh).symm.trans hp
  have factors (a b : ℕ) :
      (3^a*7^b).factorization 3 = a ∧ (3^a*7^b).factorization 7 = b := by
    simp [Nat.factorization_mul (by positivity : (3:ℕ)^a ≠ 0) (by positivity : (7:ℕ)^b ≠ 0),
      Nat.factorization_pow, Nat.Prime.factorization (by decide : Nat.Prime 3),
      Nat.Prime.factorization (by decide : Nat.Prime 7)]
  have hv := (factors v w).1.symm.trans ((congrArg (fun n : ℕ => n.factorization 3) he).trans (factors _ _).1)
  have hw := (factors v w).2.symm.trans ((congrArg (fun n : ℕ => n.factorization 7) he).trans (factors _ _).2)
  refine ⟨hw.symm,hv.symm,?_⟩
  have hm : T ≡ L.sum [MOD 9] := Nat.modEq_digits_sum 9 10 (by decide) T
  rwa [hs,← hv,← hw] at hm

#print axioms digit_counts
#print axioms block_bound
#print axioms uniform_zero_density
end A307792OddSieve
