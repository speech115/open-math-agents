import Mathlib

/-!
# A decimal sieve for powers of nine (OEIS A240945)

A width always counts leading zeroes *within the suffix*. The condition on
ordinary decimal expansions is connected separately, so a short power is never
discarded just because of padding.
-/
namespace NineZeroSieve
open Finset

def digit (d n : ℕ) := n / 10^d % 10
def clean : ℕ → ℕ → Bool
  | 0, _ => true
  | d+1, n => clean d n && decide (digit d n ≠ 0)

private lemma digit_congr {d x y : ℕ} (h : x ≡ y [MOD 10^(d+1)]) :
    digit d x = digit d y := by
  unfold digit
  rw [←Nat.mod_mul_right_div_self x,←Nat.mod_mul_right_div_self y]
  exact congrArg (·/10^d) (show x%(10^d*10)=y%(10^d*10) by simpa only [Nat.ModEq,pow_succ] using h)

lemma clean_congr {d x y : ℕ} (h : x ≡ y [MOD 10^d]) : clean d x = clean d y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [clean,clean,ih (h.of_dvd (pow_dvd_pow 10 (Nat.le_succ d))),digit_congr h]

private lemma first_order (x k : ℕ) : ∃ z : ℕ, (1+x)^k=1+x*k+x^2*z := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨k+z+x*z,by rw [pow_succ,hz]; ring⟩

set_option exponentiation.threshold 3000 in
set_option maxRecDepth 6000 in
/-- Each tenfold increase in the period preserves the leading coefficient
of the increment modulo ten. -/
lemma period_step (j : ℕ) :
    ∃ w : ℕ, 9^(2500*10^j)=1+10^(5+j)*(1+10*w) := by
  induction j with
  | zero =>
    refine ⟨9^2500/1000000,?_⟩
    have base : (9:ℕ)^2500%1000000=100001 := by decide +kernel
    have div := Nat.mod_add_div ((9:ℕ)^2500) 1000000
    simp only [pow_zero,Nat.mul_one,Nat.add_zero]
    omega
  | succ j ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨z,hz⟩ := first_order (10^(5+j)*(1+10*w)) 10
    refine ⟨w+10^(3+j)*(1+10*w)^2*z,?_⟩
    rw [pow_succ 10 j,←Nat.mul_assoc,pow_mul,hw,hz]
    rw [show 5+(j+1)=5+j+1 by omega,pow_succ 10 (5+j)]
    rw [show 5+j=(3+j)+2 by omega,pow_add]
    ring

/-- The old suffix stays fixed and the new digit advances by i times the
units digit of the power. -/
theorem lift_digit (j k i : ℕ) :
    9^(k+2500*10^j*i) ≡ 9^k [MOD 10^(5+j)] ∧
    digit (5+j) (9^(k+2500*10^j*i)) = (digit (5+j) (9^k)+(9^k%10)*i)%10 := by
  obtain ⟨w,hw⟩ := period_step j
  let q := 10^(5+j)
  let x := 9^k
  obtain ⟨z,hz⟩ := first_order (q*(1+10*w)) i
  let gain := x*((1+10*w)*i+q*(1+10*w)^2*z)
  have eq : 9^(k+2500*10^j*i)=x+q*gain := by
    rw [pow_add,pow_mul,hw]
    change x*(1+q*(1+10*w))^i=_
    rw [hz]; dsimp [gain]; ring
  have dq : q%10=0 := by
    change 10^(5+j)%10=0
    rw [pow_add]; simp [Nat.mul_mod]
  refine ⟨?_,?_⟩
  · change 9^(k+2500*10^j*i)%q=x%q
    rw [eq]; simp
  · rw [eq]
    change (x+q*gain)/q%10=(x/q%10+x%10*i)%10
    rw [Nat.add_mul_div_left _ _ (by dsimp [q]; positivity)]
    have mg : gain%10=(x%10*i)%10 := by
      dsimp [gain]
      simp [Nat.add_mod,Nat.mul_mod,dq]
    calc
      _ = (x/q%10+gain%10)%10 := Nat.add_mod _ _ _
      _ = _ := by rw [mg,Nat.add_mod_mod]

private lemma units (k : ℕ) : 9^k%10=1 ∨ 9^k%10=9 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private lemma count_rotations (u v : ℕ) (hu : u<10) (hv : v=1 ∨ v=9) :
    (∑ i ∈ range 10, if (u+v*i)%10≠0 then 1 else 0) = 9 := by
  rcases hv with rfl|rfl <;> interval_cases u <;> decide

/-- The count is over one complete period of exponents in a fixed class
modulo 500. -/
def survivors (r j : ℕ) := ∑ t ∈ range (5*10^j),
  if clean (5+j) (9^(r+500*t)) then 1 else 0

private lemma regroup (f : ℕ → ℕ) (m n : ℕ) :
    ∑ t ∈ range (m*n), f t = ∑ t ∈ range m, ∑ i ∈ range n, f (t+m*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro t _
    rw [Nat.add_comm]

theorem sieve_count (r j : ℕ) : survivors r j = survivors r 0 * 9^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : survivors r (j+1) = 9*survivors r j := by
      unfold survivors
      rw [pow_succ,←Nat.mul_assoc,regroup,Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      let k := r+500*t
      let f (i : ℕ) := if clean (5+j) (9^k) &&
        decide ((digit (5+j) (9^k)+(9^k%10)*i)%10≠0) then 1 else 0
      have same (i : ℕ) :
          (if clean (5+(j+1)) (9^(r+500*(t+5*10^j*i))) then 1 else 0)=f i := by
        have eq : r+500*(t+5*10^j*i)=k+2500*10^j*i := by dsimp [k]; ring
        rw [eq,show 5+(j+1)=5+j+1 by omega,clean,clean_congr (lift_digit j k i).1,(lift_digit j k i).2]
      rw [sum_congr rfl (fun i _ => same i)]
      change _=9*(if clean (5+j) (9^k) then 1 else 0)
      cases h : clean (5+j) (9^k) with
      | false => simp [f,h]
      | true => simpa [f,h] using count_rotations (digit (5+j) (9^k)) (9^k%10) (Nat.mod_lt _ (by decide)) (units k)
    rw [step,ih,pow_succ]; ring


/-- The 81 residues in the hypothesis oeis-a240945.R1.H2. -/
def deskResidues : List ℕ :=
  [128, 129, 132, 133, 134, 135, 136, 137, 138, 139, 142, 143, 144, 145, 147, 149, 153, 154, 156, 157, 158, 159, 162, 163, 165, 166, 168, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 192, 193, 194, 195, 197, 198, 203, 204, 206, 207, 208, 209, 212, 214, 215, 216, 217, 218, 223, 224, 225, 227, 228, 229, 232, 233, 234, 235, 237, 238, 239, 242, 243, 244, 245, 247, 248, 249]

def deskSum (j : ℕ) :=
  ∑ r ∈ range 500, if r ∈ deskResidues then survivors r j else 0

set_option maxRecDepth 10000 in
/-- The 81 classes contribute 371 candidates per 2500 exponents at width
five. 47 classes have five survivors and 34 classes have four. -/
theorem initial_profile :
    deskResidues.length=81 ∧
    (deskResidues.filter (fun r => survivors r 0 == 5)).length=47 ∧
    (deskResidues.filter (fun r => survivors r 0 == 4)).length=34 ∧
    (∀ r ∈ deskResidues, survivors r 0 = (if (9^r / 10000)%2 = 1 then 5 else 4)) ∧
    deskSum 0=371 := by decide +kernel

theorem desk_count (j : ℕ) : deskSum j=371*9^j := by
  rw [←initial_profile.2.2.2.2]
  unfold deskSum
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  split_ifs
  · exact sieve_count r j
  · simp

/-- Membership in a genuine digit expansion implies the padded suffix test
once the power has at least the requested width. -/
private lemma digit_in_expansion (i n : ℕ) (hn : 10^(i+1)≤n) :
    digit i n ∈ Nat.digits 10 n := by
  induction i generalizing n with
  | zero =>
    have pos : 0<n := by omega
    rw [Nat.digits_eq_cons_digits_div (by decide) pos.ne']
    simp [digit]
  | succ i ih =>
    have pos : 0<n := lt_of_lt_of_le (by positivity) hn
    rw [Nat.digits_eq_cons_digits_div (by decide) pos.ne']
    apply List.mem_cons_of_mem
    have hdiv : 10^(i+1)≤n/10 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [pow_succ] using hn)
    simpa only [digit,Nat.div_div_eq_div_mul,←pow_succ'] using ih (n/10) hdiv

lemma clean_of_zero_free {n : ℕ} (hn : 0 ∉ Nat.digits 10 n) (w : ℕ) (large : 10^w≤n) :
    clean w n=true := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h := digit_in_expansion w n large
    have nonzero : digit w n≠0 := fun eq => hn (eq ▸ h)
    have small : 10^w≤n := (Nat.pow_le_pow_right (by decide : 0<10) (Nat.le_succ w)).trans large
    simp [clean,ih small,nonzero]

def candidates (N : ℕ) := (range N).filter fun k => k%500 ∈ deskResidues ∧ 0 ∉ Nat.digits 10 (9^k)

/-- Count the candidates passing a full-width suffix test by splitting k
into its remainder and quotient modulo 500. -/
theorem padded_count (j : ℕ) :
    ((range (2500*10^j)).filter fun k =>
      k%500 ∈ deskResidues ∧ clean (5+j) (9^k)=true).card = 371*9^j := by
  rw [←desk_count]
  have count := sum_boole (R:=ℕ) (fun k : ℕ => k%500 ∈ deskResidues ∧ clean (5+j) (9^k)=true) (range (2500*10^j))
  simp only [Nat.cast_id] at count
  rw [←count]
  rw [show 2500*10^j=500*(5*10^j) by ring,regroup]
  unfold deskSum
  apply sum_congr rfl
  intro r hr
  have hsmall := mem_range.mp hr
  by_cases mem : r ∈ deskResidues
  · simp [Nat.mod_eq_of_lt hsmall,mem,survivors]
  · simp [Nat.mod_eq_of_lt hsmall,mem]

lemma count_le_at_scale (N j : ℕ) (bound : N≤2500*10^j) :
    (candidates N).card ≤ 2*(5+j)+371*9^j := by
  let w := 5+j
  let passed := (range (2500*10^j)).filter fun k => k%500 ∈ deskResidues ∧ clean w (9^k)=true
  have sub : candidates N ⊆ range (2*w) ∪ passed := by
    intro k hk
    obtain ⟨hlt,hr,hn⟩ := mem_filter.mp hk
    by_cases early : k<2*w
    · exact mem_union_left _ (mem_range.mpr early)
    have large : 10^w ≤ 9^k := calc
      10^w ≤ (9^2)^w := Nat.pow_le_pow_left (by decide) _
      _ = 9^(2*w) := (pow_mul ..).symm
      _ ≤ 9^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hlt).trans_le bound),
      hr,clean_of_zero_free hn w large⟩)
  have eq : passed.card=371*9^j := padded_count j
  simpa only [card_range,eq,w] using (card_le_card sub).trans (card_union_le _ _)

theorem power_saving (N : ℕ) : (candidates N).card ≤ 381*9^(Nat.log 10 N) := by
  let j := Nat.log 10 N
  have cap : N<10^(j+1) := Nat.lt_pow_succ_log_self (by decide) N
  rw [pow_succ] at cap
  have h := count_le_at_scale N j (by omega)
  have grow : 5+j ≤ 5*9^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]; omega
  change (candidates N).card ≤ 381*9^j
  omega


private lemma next_digit (u v y : ℕ) (hu : u<10) (hv : v=1 ∨ v=9) (hy : y<10) :
    ∃ i ∈ range 10, (u+v*i)%10=y := by
  have finite : ∀ a b : Fin 10, ∀ s ∈ ([1,9] : List ℕ),
      ∃ i ∈ range 10, (a.val+s*i)%10=b.val := by decide +kernel
  exact finite ⟨u,hu⟩ ⟨y,hy⟩ v (by simpa using hv)

private lemma fifth_digit (r n : ℕ) (hn : n<100000) (same : n%20000=9^r%20000) :
    ∃ t<5, 9^(r+500*t)%100000=n := by
  let x := 9^r
  have base : 9^500 ≡ 20001 [MOD 100000] := by decide +kernel
  have unit5 : x%5=1 ∨ x%5=4 := by
    have trunc := Nat.mod_mod_of_dvd x (by decide : 5∣10)
    rcases units r with hr|hr <;> change x%10=_ at hr <;> rw [hr] at trunc <;> omega
  have small : ∀ a b : Fin 5, ∀ s ∈ ([1,4] : List ℕ),
      ∃ t ∈ range 5, (a.val+s*t)%5=b.val := by decide +kernel
  have yb : n/20000<5 := by omega
  obtain ⟨t,ht,eq⟩ := small ⟨x/20000%5,Nat.mod_lt _ (by decide)⟩ ⟨n/20000,yb⟩ (x%5)
    (by simpa using unit5)
  refine ⟨t,mem_range.mp ht,?_⟩
  have approx : 20001^t ≡ 1+20000*t [MOD 100000] := by
    obtain ⟨z,hz⟩ := first_order 20000 t
    change 20001^t%100000=(1+20000*t)%100000
    rw [show 20001^t=1+20000*t+100000*(4000*z) by simpa only [show 1+20000=(20001:ℕ) by decide] using (hz.trans (by ring))]
    simp
  have period := ((base.pow t).trans approx).mul_left x
  rw [pow_add,pow_mul]
  change (x*(9^500)^t)%100000=n
  refine Eq.trans period ?_
  rw [show x*(1+20000*t)=x+20000*(x*t) by ring]
  change (x+20000*(x*t))%(20000*5)=n
  rw [Nat.mod_mul,Nat.add_mul_div_left _ _ (by decide),Nat.add_mul_mod_self_left]
  change (x/20000%5+x%5*t)%5 = n/20000 at eq
  have hi : (x/20000+x*t)%5=n/20000 := by simpa [Nat.add_mod,Nat.mul_mod] using eq
  rw [hi,←same,Nat.mod_add_div]

/-- Every padded suffix in the prescribed residue class is actually visited
during one period. The modulus 20000 fixes the four units digits and the
parity of the next digit. -/
theorem full_orbit (r j n : ℕ) (hn : n<10^(5+j)) (same : n%20000=9^r%20000) :
    ∃ t<5*10^j, 9^(r+500*t)%10^(5+j)=n := by
  induction j generalizing n with
  | zero => simpa using fifth_digit r n (by simpa using hn) same
  | succ j ih =>
    let q := 10^(5+j)
    have dq : 20000∣q := by
      dsimp [q]; rw [pow_add]
      exact dvd_mul_of_dvd_left (by decide : 20000∣10^5) _
    obtain ⟨t,ht,low⟩ := ih (n%q) (Nat.mod_lt _ (by dsimp [q]; positivity))
      ((Nat.mod_mod_of_dvd n dq).trans same)
    let k := r+500*t
    obtain ⟨i,hi,next⟩ := next_digit (digit (5+j) (9^k)) (9^k%10) (digit (5+j) n)
      (Nat.mod_lt _ (by decide)) (units k) (Nat.mod_lt _ (by decide))
    let t' := t+5*10^j*i
    have eq : r+500*t'=k+2500*10^j*i := by dsimp [t',k]; ring
    have ilt := mem_range.mp hi
    refine ⟨t',?_,?_⟩
    · dsimp [t']; rw [pow_succ]; nlinarith only [ht,Nat.mul_le_mul_left (5*10^j) (show i≤9 by omega)]
    · rw [eq]
      have old := Eq.trans (lift_digit j k i).1 low
      have new := ((lift_digit j k i).2).trans next
      have width : 10^(5+(j+1))=q*10 := by dsimp [q]; rw [←pow_succ, Nat.add_assoc]
      rw [width,Nat.mod_mul,old]
      change _/q%10=n/q%10 at new
      rw [new,←Nat.mod_mul,Nat.mod_eq_of_lt (by rwa [←width])]

theorem base_residue (r t : ℕ) : 9^(r+500*t) ≡ 9^r [MOD 20000] := by
  have one : 9^500 ≡ 1 [MOD 20000] := by decide +kernel
  rw [pow_add,pow_mul]
  simpa only [one_pow, Nat.mul_one] using (one.pow t).mul_left (9^r)

/-- In each task class exponents passing any fixed suffix test are unbounded. -/
theorem unbounded_survivors (r : ℕ) (hr : r ∈ deskResidues) (j K : ℕ) :
    ∃ k ≥ K, k%500=r ∧ clean (5+j) (9^k)=true := by
  have pos : 0 < survivors r j := by
    rw [sieve_count,initial_profile.2.2.2.1 r hr]
    split_ifs <;> positivity
  have hit : ∃ t ∈ range (5*10^j), clean (5+j) (9^(r+500*t))=true := by
    by_contra! none
    have zero : survivors r j = 0 := by
      unfold survivors
      exact sum_eq_zero (fun t ht => by simp [none t ht])
    omega
  obtain ⟨t,_,good⟩ := hit
  let k := r+500*t
  have rlt : r<500 := (show ∀ a ∈ deskResidues, a<500 by decide +kernel) r hr
  have periodPos : 0 < 2500*10^j := by positivity
  refine ⟨k+2500*10^j*K,?_,?_,(clean_congr (lift_digit j k K).1).trans good⟩
  · exact (Nat.le_mul_of_pos_left K periodPos).trans (Nat.le_add_left _ _)
  · change (r+500*t+2500*10^j*K)%500=r
    rw [show r+500*t+2500*10^j*K=r+500*(t+5*10^j*K) by ring]
    simp [Nat.mod_eq_of_lt rlt]

/-- A bound for the number of genuine exceptions, uniform in the cutoff. -/
theorem real_power_bound {N : ℕ} (hN : 0<N) :
    ((candidates N).card : ℝ) ≤ 381*(N:ℝ)^(Real.logb 10 9) := by
  let a := Real.logb 10 9
  let j := Nat.log 10 N
  have ha : 0<a := Real.logb_pos (by norm_num) (by norm_num)
  have ident : (10:ℝ)^a=9 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have le : (10:ℝ)^j ≤ (N:ℝ) := by exact_mod_cast Nat.pow_log_le_self 10 hN.ne'
  have eq : (9:ℝ)^j=((10:ℝ)^j)^a := by
    rw [←ident,←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (by norm_num),
      ←Real.rpow_mul (by norm_num),mul_comm a]
  calc
    ((candidates N).card : ℝ) ≤ 381*(9:ℝ)^j := by exact_mod_cast power_saving N
    _ ≤ 381*(N:ℝ)^a := by rw [eq]; gcongr

open Filter Topology in
/-- The genuine exceptions in the 81 classes have natural density zero. -/
theorem density_zero :
    Tendsto (fun N : ℕ => ((candidates N).card : ℝ)/N) atTop (𝓝 0) := by
  let a := Real.logb 10 9
  have ha : a < 1 := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).2
    norm_num
  have decay := (tendsto_rpow_neg_atTop (show 0 < 1-a by linarith)).comp tendsto_natCast_atTop_atTop
  have cap : Tendsto (fun N : ℕ => 381*(N:ℝ)^(a-1)) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_sub] using decay.const_mul 381
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap
  · filter_upwards with N using by positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have pos : (0:ℝ)<N := by exact_mod_cast hN
    rw [Real.rpow_sub pos,Real.rpow_one,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (real_power_bound hN) pos.le

#print axioms density_zero
#print axioms real_power_bound
#print axioms lift_digit
#print axioms sieve_count
#print axioms initial_profile
#print axioms padded_count
#print axioms power_saving
#print axioms full_orbit
#print axioms base_residue
#print axioms unbounded_survivors
end NineZeroSieve
