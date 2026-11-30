import Mathlib

/-!
# Decimal suffixes of consecutive powers

For any base greater than one and coprime to ten, inverse residues yield
arbitrarily large drops in trailing digit sums. On these suffixes, multiplication
carries exactly b-1 into the remaining digits (`exact_compensation`).

`oscillation_on_progression` fixes any exponent progression and the trailing
digits of any accessible pair of consecutive powers. At a larger common width,
changes of both signs and any prescribed size recur. `desk_unit_branch` applies
this to bases ending in 1 in mo-211283.R1.H2. The full digit sums also depend
on the digits above the chosen width.
-/
namespace PowerDigitSuffix

def digitSum (n : ℕ) := (Nat.digits 10 n).sum

private lemma digit_step {x : ℕ} (hx : x < 10) (y : ℕ) :
    digitSum (x+10*y) = x+digitSum y := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · simp [digitSum,Nat.digits_add 10 (by decide) x y hx h]
  · push Not at h
    simp [h.1,h.2,digitSum]

lemma append_block {x : ℕ} (d y : ℕ) (hx : x<10^d) :
    digitSum (x+10^d*y) = digitSum x+digitSum y := by
  induction d generalizing x with
  | zero =>
    have : x=0 := by simpa using hx
    simp [this,digitSum]
  | succ d ih =>
    have bound : x/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hx)
    have repr := Nat.mod_add_div x 10
    have eq : x + 10^(d+1)*y = x%10 + 10*(x/10+10^d*y) := by
      rw [pow_succ']
      nlinarith only [repr]
    rw [eq,digit_step (Nat.mod_lt _ (by decide)),ih bound,←Nat.add_assoc]
    exact congrArg (·+digitSum y) ((digit_step (Nat.mod_lt _ (by decide)) (x/10)).symm.trans
      (congrArg digitSum repr))

lemma split_digits (n d : ℕ) :
    digitSum n = digitSum (n%10^d)+digitSum (n/10^d) := by
  simpa only [Nat.mod_add_div] using
    (append_block d (n/10^d) (Nat.mod_lt n (by positivity : 0<10^d)))

private lemma digitSum_pos {n : ℕ} (hn : 0<n) : 0<digitSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq := digit_step (Nat.mod_lt n (by decide : 0<10)) (n/10)
    rw [Nat.mod_add_div] at eq
    by_cases small : n<10
    · rw [Nat.mod_eq_of_lt small] at eq
      omega
    · have := ih (n/10) (Nat.div_lt_self hn (by decide)) (by omega)
      omega

/-- A width and a nonzero digit block that will repeat in inverse residues. -/
private lemma period_block {b : ℕ} (hb : 1<b) (hc : b.Coprime 10) :
    ∃ d u : ℕ, 0<d ∧ 0<u ∧ 10^d = b*u+1 := by
  let d := b.totient
  have hd : 0<d := Nat.totient_pos.mpr (by omega)
  have ht : 1<(10:ℕ)^d := one_lt_pow' (by decide) hd.ne'
  have hm := Nat.ModEq.pow_totient hc.symm
  have dv := (Nat.modEq_iff_dvd' ht.le).mp hm.symm
  obtain ⟨u,hu⟩ := dv
  refine ⟨d,u,hd,?_,?_⟩
  · by_contra! hz
    have hzero : u=0 := by omega
    rw [hzero,Nat.mul_zero] at hu
    change 10^d-1=0 at hu
    omega
  · change 10^d-1=b*u at hu
    omega

/-- Appending copies of the block (b-1)u produces the least inverse of b
modulo successively wider powers of ten, with an exact digit sum. -/
lemma inverse_blocks {b d u : ℕ} (hb : 1<b) (hu : 0<u) (ht : 10^d=b*u+1) (j : ℕ) :
    ∃ r : ℕ, r<10^(d*(j+1)) ∧ b*r=(b-1)*10^(d*(j+1))+1 ∧
      digitSum r = digitSum ((b-1)*u+1) + j*digitSum ((b-1)*u) := by
  have hb' : b-1+1=b := by omega
  have hblock : (b-1)*u+u=b*u := by nlinarith only [congrArg (·*u) hb']
  induction j with
  | zero =>
    refine ⟨(b-1)*u+1,?_,?_,?_⟩
    · simpa only [Nat.zero_add,Nat.mul_one,ht] using (show (b-1)*u+1<b*u+1 by omega)
    · simp only [Nat.zero_add,Nat.mul_one,ht]
      nlinarith only [hb', congrArg (·*((b-1)*u)) hb']
    · simp
  | succ j ih =>
    obtain ⟨r,hr,inv,sum⟩ := ih
    let q := 10^(d*(j+1))
    change r<q at hr
    change b*r=(b-1)*q+1 at inv
    have scale : 10^(d*(j+1+1)) = q*10^d := by rw [Nat.mul_add,pow_add,Nat.mul_one]
    refine ⟨r + q*((b-1)*u),?_,?_,?_⟩
    · rw [scale,ht]
      have hle : (b-1)*u+1≤b*u+1 := by omega
      have := Nat.mul_le_mul_left q hle
      nlinarith
    · rw [scale,ht,Nat.mul_add,inv]
      ring
    · rw [append_block (d*(j+1)) _ hr,sum,Nat.succ_mul,Nat.add_assoc]

/-- For each chosen width, all exponents k with totient(10^width) dividing
k+1 have the same two suffixes. -/
lemma suffix_on_progression {b m r k : ℕ} (hc : b.Coprime 10) (hm : 0 < m)
    (hr : r<10^m) (inv : b*r=(b-1)*10^m+1) (period : (10^m : ℕ).totient ∣ k+1) :
    b^k % 10^m=r ∧ b^(k+1) % 10^m = 1 := by
  let q := 10^m
  have qbig : 1<q := one_lt_pow' (by decide : 1<10) hm.ne'
  have cop : b.Coprime q := hc.pow_right m
  obtain ⟨t,ht⟩ := period
  have nxt : b^(k+1) ≡ 1 [MOD q] := by
    rw [ht,pow_mul]
    simpa using (Nat.ModEq.pow_totient cop).pow t
  have rinv : b*r ≡ 1 [MOD q] := by
    change (b*r)%q=1%q
    rw [inv]
    simp [q,Nat.add_mod]
  have prev : b^k ≡ r [MOD q] := calc
    b^k ≡ b^k*(b*r) [MOD q] := by simpa using rinv.symm.mul_left (b^k)
    _ = b^(k+1)*r := by rw [pow_succ]; ring
    _ ≡ r [MOD q] := by simpa using nxt.mul_right r
  exact ⟨Eq.trans prev (Nat.mod_eq_of_lt hr),Eq.trans nxt (Nat.mod_eq_of_lt qbig)⟩

/-- For each requested loss and every lower bound on the exponent there
is a pair of consecutive powers displaying that suffix loss. -/
theorem unbounded_suffix_loss {b : ℕ} (hb : 1<b) (hc : b.Coprime 10) (L : ℕ) :
    ∃ m r : ℕ, 0 < m ∧ r < 10^m ∧ b*r=(b-1)*10^m+1 ∧ L+1 ≤ digitSum r ∧
      ∀ K : ℕ, ∃ k ≥ K, b^k % 10^m = r ∧ b^(k+1) % 10^m = 1 := by
  obtain ⟨d,u,hd,hu,ht⟩ := period_block hb hc
  obtain ⟨r,hr,inv,ds⟩ := inverse_blocks hb hu ht L
  let m := d*(L+1)
  have hm : 0 < m := Nat.mul_pos hd (by omega)
  have pos := digitSum_pos (Nat.mul_pos (show 0<b-1 by omega) hu)
  have pos' := digitSum_pos (show 0<(b-1)*u+1 by omega)
  refine ⟨m,r,hm,hr,inv,?_,?_⟩
  · nlinarith [Nat.mul_le_mul_left L pos]
  · intro K
    let p := (10^m : ℕ).totient
    have hp : 0<p := Nat.totient_pos.mpr (by positivity)
    let k := p*(K+1)-1
    have eq : k+1=p*(K+1) := Nat.sub_add_cancel (Nat.mul_pos hp (by omega))
    exact ⟨k,by nlinarith [Nat.mul_le_mul_right (K+1) hp],
      suffix_on_progression hc hm hr inv ⟨K+1,eq⟩⟩

/-- Multiplication by b crosses the suffix boundary with carry exactly b-1. -/
theorem exact_compensation {b m r n : ℕ} (hm : 0 < m)
    (hr : n % 10^m = r) (inv : b*r=(b-1)*10^m+1) :
    digitSum (b*n) < digitSum n ↔
      digitSum (b*(n/10^m)+(b-1))+1 < digitSum (n/10^m)+digitSum r := by
  let q := 10^m
  have qbig : 1<q := one_lt_pow' (by decide : 1<10) hm.ne'
  have repr : r+q*(n/q)=n := by simpa only [←hr] using Nat.mod_add_div n q
  have next : b*n = 1+q*(b*(n/q)+(b-1)) := calc
    b*n = b*(r+q*(n/q)) := congrArg (b*·) repr.symm
    _ = 1+q*(b*(n/q)+(b-1)) := by rw [Nat.mul_add,inv]; dsimp [q]; ring
  rw [next,append_block m _ qbig,split_digits n m,hr]
  have ds1 : digitSum 1=1 := by decide
  dsimp [q]
  omega

/-- Shifting and adding single digits makes multiplication by b increase the
digit sum by a prescribed amount when the digits of b sum to at least two. -/
private lemma large_high_gain {b d : ℕ} (ht : b<10^d) (hs : 2≤digitSum b) (j : ℕ) :
    ∃ h : ℕ, digitSum h+j ≤ digitSum (b*h+(b-1)) := by
  have hb : 0<b := by
    by_contra! hz
    simp [show b=0 by omega,digitSum] at hs
  have ones (i : ℕ) : ∃ v : ℕ, digitSum v=i ∧ digitSum (b*v)=i*digitSum b := by
    induction i with
    | zero => exact ⟨0,by simp [digitSum],by simp [digitSum]⟩
    | succ i ih =>
      obtain ⟨v,hv,hbv⟩ := ih
      refine ⟨1+10^d*v,?_,?_⟩
      · rw [append_block d _ (by omega : 1<10^d),hv,show digitSum 1=1 by decide]
        omega
      · rw [show b*(1+10^d*v)=b+10^d*(b*v) by ring,append_block d _ ht,hbv,Nat.succ_mul]
        omega
  obtain ⟨v,hv,hbv⟩ := ones j
  refine ⟨10^d*v,?_⟩
  have left := append_block (x:=0) d v (by positivity)
  have right := append_block (x:=b-1) d (b*v) (by omega)
  rw [show b*(10^d*v)+(b-1)=(b-1)+10^d*(b*v) by ring,right,hbv]
  simp only [zero_add,show digitSum 0=0 by decide] at left
  rw [left,hv]
  nlinarith [Nat.mul_le_mul_left j hs]

/-- Repeating the block (10^d-1)/b gives long quotients whose multiplication
by b, including the incoming carry b-1, has bounded digit sum. -/
private lemma large_high_loss {b d u : ℕ} (hb : 1<b) (hu : 0<u) (ht : 10^d=b*u+1) (j : ℕ) :
    ∃ h : ℕ, digitSum (b*h+(b-1))+j ≤ digitSum h := by
  have hbu : b ≤ b*u := by nlinarith only [Nat.mul_le_mul_left b hu]
  have hut : u < 10^d := by nlinarith [Nat.mul_le_mul_right u hb.le]
  have blocks (i : ℕ) : ∃ h : ℕ, b*h+1=10^(d*i) ∧ digitSum h=i*digitSum u := by
    induction i with
    | zero => exact ⟨0,by simp,by simp [digitSum]⟩
    | succ i ih =>
      obtain ⟨h,inv,ds⟩ := ih
      refine ⟨u+10^d*h,?_,?_⟩
      · rw [Nat.mul_add d i 1,Nat.mul_one,pow_add,←inv]
        nlinarith only [ht]
      · rw [append_block d _ hut,ds,Nat.succ_mul,Nat.add_comm]
  let i := digitSum (b-2)+j+1
  obtain ⟨h,inv,ds⟩ := blocks i
  have large : b-2<10^(d*i) := calc
    b-2 < 10^d := by omega
    _ ≤ 10^(d*i) := Nat.pow_le_pow_right (by decide)
      (by dsimp [i]; nlinarith only [Nat.mul_le_mul_left d (by omega : 1 ≤ digitSum (b-2)+j+1)])
  have eq : b*h+(b-1)=(b-2)+10^(d*i)*1 := by rw [←inv]; omega
  refine ⟨h,?_⟩
  rw [eq,append_block (d*i) 1 large,ds,show digitSum 1=1 by decide]
  have lower := Nat.mul_le_mul_left i (digitSum_pos hu)
  dsimp [i] at *
  omega

/-- Within the same residue class as the powers, the high digits can change
the full sum in either direction by any prescribed amount. The witnesses
here are unrestricted integers; the progression theorem above uses powers. -/
theorem both_signs_in_residue_class {b m r : ℕ} (hb : 1<b) (hc : b.Coprime 10)
    (hs : 2≤digitSum b) (hm : 0 < m) (hr : r<10^m) (inv : b*r=(b-1)*10^m+1) (L : ℕ) :
    (∃ n : ℕ, n%10^m=r ∧ (b*n)%10^m=1 ∧ digitSum n+L≤digitSum (b*n)) ∧
    (∃ n : ℕ, n%10^m=r ∧ (b*n)%10^m=1 ∧ digitSum (b*n)+L≤digitSum n) := by
  obtain ⟨d,u,_,hu,ht⟩ := period_block hb hc
  have small : b<10^d := by nlinarith [Nat.mul_le_mul_left b hu]
  have qbig : 1<10^m := one_lt_pow' (by decide : 1<10) hm.ne'
  let n (h : ℕ) := r+10^m*h
  have describe (h : ℕ) : n h%10^m=r ∧ (b*n h)%10^m=1 ∧
      digitSum (n h)=digitSum r+digitSum h ∧
      digitSum (b*n h)=1+digitSum (b*h+(b-1)) := by
    have eq : b*n h=1+10^m*(b*h+(b-1)) := by dsimp [n]; rw [Nat.mul_add,inv]; ring
    refine ⟨?_,?_,append_block m _ hr,?_⟩
    · simp [n,Nat.mod_eq_of_lt hr]
    · simp [eq,Nat.mod_eq_of_lt qbig]
    · rw [eq,append_block m _ qbig,show digitSum 1=1 by decide]
  constructor
  · obtain ⟨h,high⟩ := large_high_gain small hs (L+digitSum r)
    obtain ⟨pre,post,before,after⟩ := describe h
    exact ⟨n h,pre,post,by omega⟩
  · obtain ⟨h,high⟩ := large_high_loss hb hu ht (L+1)
    obtain ⟨pre,post,before,after⟩ := describe h
    exact ⟨n h,pre,post,by omega⟩

private lemma first_order (x k : ℕ) :
    ∃ z : ℕ, (1+x)^k=1+x*k+x^2*z := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨k+z+x*z,by rw [pow_succ,hz]; ring⟩

private lemma decimal_step {A : ℕ} (hA : 100 ∣ A) (j : ℕ) :
    ∃ w : ℕ, (1+A)^(10^j)=1+A*10^j*(1+10*w) := by
  obtain ⟨a,rfl⟩ := hA
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨z,hz⟩ := first_order (100*a*10^j*(1+10*w)) 10
    refine ⟨w+a*10^j*(1+10*w)^2*z,?_⟩
    rw [pow_succ 10 j,pow_mul,hw,hz]
    ring

/-- In units of A the powers of 1+A run through every class modulo 10^j.
The argument lifts one decimal digit at a time and does not require
the valuations of A at 2 and 5 to be equal. -/
lemma lift_decimal {A : ℕ} (hA : 100 ∣ A) (j t : ℕ) :
    ∃ e v : ℕ, (1+A)^e=1+A*v ∧ v ≡ t [MOD 10^j] := by
  induction j with
  | zero => exact ⟨0,0,by simp,by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ j ih =>
    obtain ⟨e,v,he,hv⟩ := ih
    obtain ⟨w,hw⟩ := decimal_step hA j
    let q := 10^j
    let z := t/q+9*(v/q)
    have adjust : v+q*z=t+10*q*(v/q) := by
      have l := Nat.mod_add_div v q
      have r := Nat.mod_add_div t q
      change v%q=t%q at hv
      rw [hv] at l
      dsimp [z]
      nlinarith only [l,r]
    obtain ⟨f,hf⟩ := first_order (A*q*(1+10*w)) z
    obtain ⟨a,ha⟩ := hA
    let g := z*w+10*a*q*(1+10*w)^2*f+
      10*a*v*((1+10*w)*z+A*q*(1+10*w)^2*f)
    refine ⟨e+10^j*z,v+q*z+10*q*g,?_,?_⟩
    · rw [pow_add,pow_mul,he,hw]
      change (1+A*v)*(1+A*q*(1+10*w))^z=_
      rw [hf]
      dsimp [g]; rw [ha]; ring
    · change (v+q*z+10*q*g)%(10^(j+1))=t%(10^(j+1))
      rw [pow_succ',adjust]
      change (t+10*q*(v/q)+10*q*g)%(10*q)=t%(10*q)
      simp

private lemma stable_gcd {A : ℕ} (hA : 0<A) :
    ∃ s : ℕ, ∀ D : ℕ, A.gcd (10^D) ∣ 10^s := by
  classical
  let f (i : ℕ) := A.gcd (10^i)
  let P (a : ℕ) := ∃ i, a=f i
  have bound (i : ℕ) : f i≤A := Nat.le_of_dvd hA (Nat.gcd_dvd_left ..)
  obtain ⟨s,hs⟩ := Nat.findGreatest_spec (P:=P) (bound 0) (show P (f 0) from ⟨0,rfl⟩)
  refine ⟨s,fun D => ?_⟩
  let z := max s D
  have div (i : ℕ) (hi : i≤z) : f i ∣ f z :=
    Nat.gcd_dvd_gcd_of_dvd_right A (pow_dvd_pow 10 hi)
  have lo : f s≤f z := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hA) (div s (le_max_left ..))
  have hi : f z≤f s := hs ▸ Nat.le_findGreatest (P:=P) (bound z) (show P (f z) from ⟨z,rfl⟩)
  exact ((le_antisymm hi lo) ▸ div D (le_max_right ..)).trans (Nat.gcd_dvd_right A (10^s))

/-- Every invertible decimal base greater than one generates all residues
sufficiently close to 1, to any finite decimal precision. Each compatible
residue is visited at arbitrarily late exponents. -/
theorem nearby_residues {b : ℕ} (hb : 1<b) (hc : b.Coprime 10) :
    ∃ s : ℕ, ∀ D y K : ℕ, y ≡ 1 [MOD 10^s] →
      ∃ k ≥ K, b^k ≡ y [MOD 10^D] := by
  have cop : b.Coprime 100 := by simpa using hc.pow_right 2
  let T := Nat.totient 100
  have hT : 0<T := Nat.totient_pos.mpr (by decide)
  have big : 1<b^T := one_lt_pow' hb hT.ne'
  let A := b^T-1
  have base : b^T=1+A := by dsimp [A]; omega
  have mul : 100∣A := (Nat.modEq_iff_dvd' big.le).mp (Nat.ModEq.pow_totient cop).symm
  obtain ⟨s,hs⟩ := stable_gcd (A:=A) (by dsimp [A]; omega)
  refine ⟨s,?_⟩
  intro D y K hy
  obtain ⟨x,hx,hy'⟩ := Nat.chineseRemainder' (hy.symm.of_dvd (hs D))
  have Agt : 1<A := by
    have pos : 0<A := by dsimp [A]; omega
    have := Nat.le_of_dvd pos mul
    omega
  have xpos : 1≤x := by
    by_contra! h
    rw [show x=0 by omega] at hx
    change 0%A=1%A at hx
    rw [Nat.zero_mod,Nat.mod_eq_of_lt Agt] at hx
    omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' xpos).mp hx.symm
  obtain ⟨e,v,ev,vt⟩ := lift_decimal mul D t
  have visit : b^(T*e) ≡ y [MOD 10^D] := calc
    b^(T*e) = 1+A*v := by rw [pow_mul,base,ev]
    _ ≡ 1+A*t [MOD 10^D] := (vt.mul_left A).add_left 1
    _ = x := by omega
    _ ≡ y [MOD 10^D] := hy'
  let p := (10^D : ℕ).totient
  have pp : 0<p := Nat.totient_pos.mpr (by positivity)
  refine ⟨T*e+p*K,by nlinarith [Nat.mul_le_mul_right K pp],?_⟩
  rw [pow_add,pow_mul b p K]
  have per := (Nat.ModEq.pow_totient (hc.pow_right D)).pow K
  simpa [p] using visit.mul per

/-- Cosets of the open subgroup supplied by nearby_residues. -/
private lemma coset_visit {B c s : ℕ} (hc : c.Coprime 10)
    (visit : ∀ D y K : ℕ, y ≡ 1 [MOD 10^s] → ∃ e ≥ K, B^e ≡ y [MOD 10^D])
    {D n : ℕ} (hs : s≤D) (hn : n ≡ c [MOD 10^s]) (K : ℕ) :
    ∃ e ≥ K, c*B^e ≡ n [MOD 10^D] := by
  let p := (10^D : ℕ).totient
  let u := c^(p-1)
  have hp : 0<p := Nat.totient_pos.mpr (by positivity)
  have inv : c*u ≡ 1 [MOD 10^D] := by
    dsimp [u]
    rw [←pow_succ',Nat.sub_add_cancel hp]
    exact Nat.ModEq.pow_totient (hc.pow_right D)
  have near := (hn.mul_right u).trans (inv.of_dvd (pow_dvd_pow 10 hs))
  obtain ⟨e,he,hit⟩ := visit D (n*u) K near
  refine ⟨e,he,(hit.mul_left c).trans ?_⟩
  rw [show c*(n*u)=(c*u)*n by ring]
  simpa using inv.mul_right n

/-- For any starting exponent, any arithmetic progression through it and any
fixed inner width, there is one finite outer width at which changes of both
signs and any requested size recur. The lower digits of BOTH powers remain
those of the original pair. -/
theorem oscillation_on_progression {b : ℕ} (hb : 1<b) (hc : b.Coprime 10)
    (hsum : 2≤digitSum b) (a : ℕ) {P : ℕ} (hP : 0<P) (m L : ℕ) :
    ∃ D > m, ∀ K : ℕ,
      (∃ k ≥ K, k ≡ a [MOD P] ∧ b^k ≡ b^a [MOD 10^m] ∧ b^(k+1) ≡ b^(a+1) [MOD 10^m] ∧
        digitSum (b^k % 10^D)+L ≤ digitSum (b^(k+1) % 10^D)) ∧
      (∃ k ≥ K, k ≡ a [MOD P] ∧ b^k ≡ b^a [MOD 10^m] ∧ b^(k+1) ≡ b^(a+1) [MOD 10^m] ∧
        digitSum (b^(k+1) % 10^D)+L ≤ digitSum (b^k % 10^D)) := by
  let c := b^a
  obtain ⟨s,visit⟩ := nearby_residues (one_lt_pow' hb hP.ne') (hc.pow_left P)
  let w := s+m+c+b*c+1
  have width : w<10^w := Nat.lt_pow_self (by decide)
  have C : c<10^w := lt_trans (by dsimp [w]; omega : c<w) width
  have BC : b*c<10^w := lt_trans (by dsimp [w]; omega : b*c<w) width
  obtain ⟨z,r,hm,hr,inv,_,_⟩ := unbounded_suffix_loss hb hc 0
  obtain ⟨⟨x,_,_,up⟩,⟨y,_,_,down⟩⟩ :=
    both_signs_in_residue_class hb hc hsum hm hr inv (L+digitSum c+digitSum (b*c))
  let n (v : ℕ) := c+10^w*v
  let D := w+n x+n y+b*n x+b*n y+1
  have big : D<10^D := Nat.lt_pow_self (by decide)
  have sw : s≤w := by dsimp [w]; omega
  have mw : m≤w := by dsimp [w]; omega
  have wD : w<D := by dsimp [D]; omega
  have realize (v K : ℕ) (nD : n v<10^D) (bnD : b*n v<10^D) :
      ∃ k ≥ K, k ≡ a [MOD P] ∧ b^k ≡ c [MOD 10^m] ∧ b^(k+1) ≡ b^(a+1) [MOD 10^m] ∧
      digitSum (b^k%10^D)=digitSum c+digitSum v ∧
      digitSum (b^(k+1)%10^D)=digitSum (b*c)+digitSum (b*v) := by
    have near : n v ≡ c [MOD 10^w] := by simp [n,Nat.ModEq]
    obtain ⟨e,he,h⟩ := coset_visit (hc.pow_left a) visit (sw.trans wD.le)
      (near.of_dvd (pow_dvd_pow 10 sw)) K
    let k := a+P*e
    have before : b^k ≡ n v [MOD 10^D] := by simpa only [k,pow_add,pow_mul,c] using h
    have after := before.mul_left b
    have lo := (before.of_dvd (pow_dvd_pow 10 (mw.trans wD.le))).trans
      (near.of_dvd (pow_dvd_pow 10 mw))
    refine ⟨k,by dsimp [k]; nlinarith [Nat.mul_le_mul_right e hP],
      by simp [k,Nat.ModEq],lo,by simpa only [pow_succ',c] using lo.mul_left b,?_,?_⟩
    · rw [show b^k % 10^D=n v from Eq.trans before (Nat.mod_eq_of_lt nD)]
      exact append_block w _ C
    · rw [pow_succ',show (b*b^k)%10^D=b*n v from Eq.trans after (Nat.mod_eq_of_lt bnD)]
      rw [show b*n v=b*c+10^w*(b*v) by dsimp [n]; ring]
      exact append_block w _ BC
  refine ⟨D,mw.trans_lt wD,fun K => ?_⟩
  constructor
  · obtain ⟨k,hk,time,lo,hi,before,after⟩ := realize x K
        (by refine lt_trans ?_ big; dsimp [D]; omega) (by refine lt_trans ?_ big; dsimp [D]; omega)
    exact ⟨k,hk,time,lo,hi,by omega⟩
  · obtain ⟨k,hk,time,lo,hi,before,after⟩ := realize y K
        (by refine lt_trans ?_ big; dsimp [D]; omega) (by refine lt_trans ?_ big; dsimp [D]; omega)
    exact ⟨k,hk,time,lo,hi,by omega⟩

/-- Both signs of change at one common outer width with prescribed inner loss. -/
def OscillatingExtensions (b L : ℕ) : Prop :=
    ∃ m r D : ℕ, m<D ∧ L+1≤digitSum r ∧ ∀ K : ℕ,
      (∃ k ≥ K, b^k % 10^m = r ∧ b^(k+1) % 10^m = 1 ∧
        digitSum (b^k % 10^D)+L ≤ digitSum (b^(k+1) % 10^D)) ∧
      (∃ k ≥ K, b^k % 10^m = r ∧ b^(k+1) % 10^m = 1 ∧
        digitSum (b^(k+1) % 10^D)+L ≤ digitSum (b^k % 10^D))

/-- The same inner suffix can exhibit arbitrarily large losses, while a
larger, fixed number of trailing digits exhibits changes of either sign.
Each of the two patterns occurs at unbounded exponents of the very same base. -/
theorem opposite_extensions {b : ℕ} (hb : 1<b) (hc : b.Coprime 10)
    (hsum : 2≤digitSum b) (L : ℕ) : OscillatingExtensions b L := by
  obtain ⟨m,r,_,_,_,size,late⟩ := unbounded_suffix_loss hb hc L
  obtain ⟨a,_,ha,ha'⟩ := late 0
  obtain ⟨D,mD,hits⟩ := oscillation_on_progression hb hc hsum a (P:=1) (by decide) m L
  refine ⟨m,r,D,mD,size,fun K => ?_⟩
  obtain ⟨⟨k,hk,_,lo,hi,up⟩,⟨l,hl,_,lo',hi',down⟩⟩ := hits K
  exact ⟨⟨k,hk,Eq.trans lo ha,Eq.trans hi ha',up⟩,
    ⟨l,hl,Eq.trans lo' ha,Eq.trans hi' ha',down⟩⟩

/-- The last-digit-one branch of mo-211283.R1.H2 has oscillating extensions.
Here a positive multiple of nine has digit sum at least nine. -/
theorem desk_unit_branch {b : ℕ} (hb : ∃ a : ℕ, 3≤a ∧ b=a^12)
    (last : b%10=1) (nine : b%9=0) (L : ℕ) : OscillatingExtensions b L := by
  obtain ⟨a,ha,rfl⟩ := hb
  have big : 1<a^12 := one_lt_pow' (by omega : 1<a) (by decide)
  have cop : (a^12).Coprime 10 := by
    change (a^12).gcd 10=1
    rw [Nat.gcd_comm,Nat.gcd_rec,last]
    decide
  have cong := Nat.modEq_nine_digits_sum (a^12)
  change a^12%9=digitSum (a^12)%9 at cong
  have pos := digitSum_pos big.le
  exact opposite_extensions big cop (by omega) L

set_option exponentiation.threshold 350 in
/-- The three-digit suffix is 161 then 001 in both examples. At six digits
the first pair loses fifteen and the second gains eight. -/
theorem example_digits :
    let b := 3^12
    b^49 % 10^6 = 770161 ∧ b^50 % 10^6 = 132001 ∧
    b^299 % 10^6 = 30161 ∧ b^300 % 10^6 = 792001 ∧
    digitSum 770161 = digitSum 132001 + 15 ∧
    digitSum 792001 = digitSum 30161 + 8 := by decide

#print axioms inverse_blocks
#print axioms suffix_on_progression
#print axioms unbounded_suffix_loss
#print axioms exact_compensation
#print axioms both_signs_in_residue_class
#print axioms nearby_residues
#print axioms oscillation_on_progression
#print axioms opposite_extensions
#print axioms desk_unit_branch
#print axioms example_digits

end PowerDigitSuffix
