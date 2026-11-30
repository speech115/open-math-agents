import OMAReductions.R_OeisA218585_conjecture_3_R1

/-!
# Prime Eisenstein norms at a prescribed coordinate sum

We use the ordered representation of each split prime already proved in the
A218585 reduction by Marcus Buffett, adapted there from PanPapag's proof.
The analytic input is Mathlib's divergence of the von Mangoldt prime sum in
an invertible residue class.

The main counting result is `large_indices`. For arbitrary C ≥ 0 and e > 0,
even after restricting to a(n) > C n / (log n)^(2+e), the sum of log(n)/n
diverges. Charge each split prime to its ordered representation, then use
p ≤ n² ≤ 2p for n equal to the sum of its coordinates.

The pointwise result `rough_partition` gives every sufficiently large n an
explicit partition all of whose prime factors in the norm exceed a chosen B.
The product used as the first coordinate involves only the ramified and
split primes up to B that do not divide n. The separate `affine_obstruction`
rules out a finite menu of affine partitions on an arithmetic progression.
-/
namespace EisensteinPartitions
open Finset Filter OeisA218585
open ArithmeticFunction
open scoped Topology

def Q (x y : ℕ) := x^2+x*y+y^2
def witnesses (n : ℕ) := (Icc 1 (n/2)).filter fun x => (Q x (n-x)).Prime

lemma card_witnesses (n : ℕ) : (witnesses n).card = a n := by
  unfold a witnesses Q
  symm
  exact sum_boole _ _

/-- Every member of a finite menu moves its two coordinates at nonnegative
integer speeds, their sum being the same positive step in each partition. -/
theorem affine_obstruction {ι : Type*} (S : Finset ι) (x y u v : ι → ℕ)
    (n h : ℕ) (step : 0<h)
    (base : ∀ i ∈ S, x i + y i = n)
    (part : ∀ i ∈ S, u i + v i = h)
    (pos : ∀ i ∈ S, 0 < x i ∧ 0 < y i) :
    ∃ D>0, ∀ t>0, ∀ i ∈ S,
      let X := x i+u i*(D*t)
      let Y := y i+v i*(D*t)
      X+Y=n+h*(D*t) ∧ ¬ (Q X Y).Prime := by
  let D := ∏ i ∈ S, Q (x i) (y i)
  have dpos : 0<D := prod_pos fun i hi => by
    obtain ⟨hx,hy⟩ := pos i hi
    unfold Q
    positivity
  refine ⟨D,dpos,?_⟩
  intro t ht i hi
  dsimp only
  have hb := base i hi
  have hs := part i hi
  obtain ⟨hx,hy⟩ := pos i hi
  constructor
  · rw [←hb,←hs]; ring
  let m := Q (x i) (y i)
  have dvd : m ∣ D := dvd_prod_of_mem _ hi
  have two : 2 ≤ m := by dsimp [m,Q]; nlinarith [Nat.mul_pos hx hy, Nat.pow_pos hx (n:=2),Nat.pow_pos hy (n:=2)]
  have delta : 0<D*t := Nat.mul_pos dpos ht
  have bigger : m < Q (x i+u i*(D*t)) (y i+v i*(D*t)) := by
    dsimp [m,Q]
    by_cases hu : u i=0
    · have hv : 0<v i := by omega
      have hv' := Nat.mul_pos hv delta
      simp only [hu,zero_mul,add_zero]; nlinarith [Nat.mul_pos hy hv']
    · have hu' := Nat.mul_pos (Nat.pos_of_ne_zero hu) delta
      nlinarith [Nat.mul_pos hx hu',Nat.zero_le (v i*(D*t)),Nat.zero_le ((v i*(D*t))^2)]
  apply Nat.not_prime_of_dvd_of_lt _ two bigger
  obtain ⟨c,hc⟩ := dvd
  rw [hc]
  refine ⟨1+c*t*(2*x i*u i+x i*v i+y i*u i+2*y i*v i+
      (u i^2+u i*v i+v i^2)*(m*c*t)),?_⟩
  dsimp [m,Q]; ring

noncomputable def weight (p : ℕ) : ℝ := Real.log p / p
noncomputable def allowance (n : ℕ) : ℝ := 4*Real.log n/(n:ℝ)^2

private lemma allowance_nonneg (n : ℕ) : 0 ≤ allowance n := by
  cases n with
  | zero => simp [allowance]
  | succ n =>
    have h : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    simp only [allowance,Nat.cast_succ]; positivity [Real.log_nonneg h]

private lemma weight_bound (x y : ℕ) (hx : 0<x) (hy : 0<y) :
    weight (Q x y) ≤ allowance (x+y) := by
  let p : ℝ := Q x y
  let n : ℝ := x+y
  have ep : p=(x:ℝ)^2+(x:ℝ)*y+(y:ℝ)^2 := by simp [p,Q]
  have hn : 1≤n := by dsimp [n]; exact_mod_cast (show 1≤x+y by omega)
  have hp : 0<p := by rw [ep]; positivity
  have hlo : n^2≤2*p := by dsimp [n]; rw [ep]; nlinarith [sq_nonneg (x:ℝ),sq_nonneg (y:ℝ)]
  have hhi : p≤n^2 := by dsimp [n]; rw [ep]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg (α:=ℝ) y)]
  have hlog := Real.log_le_log hp hhi
  rw [Real.log_pow] at hlog
  dsimp only [weight,allowance]; push_cast
  change Real.log p / p ≤ 4*Real.log n / n^2
  apply (div_le_div_iff₀ hp (by positivity : 0<n^2)).2
  calc
    Real.log p*n^2 ≤ (2*Real.log n)*n^2 := by gcongr; exact hlog
    _ ≤ 4*Real.log n*p := by nlinarith [mul_le_mul_of_nonneg_left hlo (Real.log_nonneg hn)]

def primes (R : ℕ) := (range R).filter fun p => p.Prime ∧ p%3=1

/-- Charge each split prime to one of the witnesses counted at its sum.
Different primes cannot be charged to the same pair. -/
theorem prime_sum_bound (R : ℕ) :
    ∑ p ∈ primes R, weight p ≤ ∑ n ∈ range (2*R+1), (a n:ℝ)*allowance n := by
  classical
  let P := primes R
  have rep (p : P) := OMA.SplitPrime.orderedRepresentation p.val
    (mem_filter.mp p.prop).2.1 (mem_filter.mp p.prop).2.2
  choose X Y h using rep
  let pair (p : P) : Σ _ : ℕ, ℕ := ⟨X p+Y p,Y p⟩
  let rows := (range (2*R+1)).sigma witnesses
  have member (p : P) : pair p ∈ rows := by
    obtain ⟨hy,hyx,hxp,eq⟩ := h p
    have plt := mem_range.mp (mem_filter.mp p.prop).1
    have small : X p+Y p-Y p=X p := by omega
    apply mem_sigma.mpr
    refine ⟨mem_range.mpr (show X p+Y p<2*R+1 by omega),mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,by dsimp [pair]; omega⟩,?_⟩⟩
    change (Q (Y p) (X p+Y p-Y p)).Prime
    rw [small,show Q (Y p) (X p) = p.val by unfold Q; rw [←eq]; ring]
    exact (mem_filter.mp p.prop).2.1
  have inj : Function.Injective pair := by
    intro p q he
    have h1 := congrArg Sigma.fst he
    have h2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    change X p+Y p=X q+Y q at h1
    change Y p=Y q at h2
    have h3 : X p=X q := by omega
    apply Subtype.ext
    rw [←(h p).2.2.2,←(h q).2.2.2,h2,h3]
  have transfer (p : P) : weight p ≤ allowance (pair p).1 := by
    have eq := (h p).2.2.2
    change weight p.val ≤ allowance (X p+Y p)
    rw [←eq]
    exact weight_bound _ _ (by have := (h p).1; have := (h p).2.1; omega) (h p).1
  calc
    _ = ∑ p ∈ P.attach, weight p.val := (sum_attach P _).symm
    _ ≤ ∑ p ∈ P.attach, allowance (pair p).1 := sum_le_sum fun p _ => transfer p
    _ = ∑ z ∈ P.attach.image pair, allowance z.1 := (sum_image (f := fun z : Σ _ : ℕ, ℕ => allowance z.1) (fun p _ q _ hh => inj hh)).symm
    _ ≤ ∑ z ∈ rows, allowance z.1 := sum_le_sum_of_subset_of_nonneg
      (by intro z hz; obtain ⟨p,_,rfl⟩ := mem_image.mp hz; exact member p)
      (fun z _ _ => allowance_nonneg z.1)
    _ = _ := by simp [rows,sum_sigma,card_witnesses]

/-- A weighted form of the divergence inherited from primes in class 1 mod 3. -/
theorem divergent_partition_sum : ¬ Summable (fun n => (a n:ℝ)*allowance n) := by
  intro summ
  apply vonMangoldt.not_summable_residueClass_prime_div (a := (1 : ZMod 3)) isUnit_one
  apply summable_of_sum_range_le (c := ∑' n, (a n:ℝ)*allowance n)
  · intro n
    apply div_nonneg _ (Nat.cast_nonneg n)
    split_ifs
    · exact vonMangoldt.residueClass_nonneg _ _
    · rfl
  intro R
  have truncation : (∑ n ∈ range R, (if n.Prime then vonMangoldt.residueClass (1:ZMod 3) n else 0)/(n:ℝ)) =
      ∑ p ∈ primes R, weight p := by
    unfold primes
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    have congr : (p:ZMod 3)=1 ↔ p%3=1 := by
      constructor
      · intro hh
        simpa only [ZMod.val_natCast,show (1 : ZMod 3).val=1 by decide] using congrArg ZMod.val hh
      · intro hh
        apply ZMod.val_injective 3
        simpa only [ZMod.val_natCast,show (1 : ZMod 3).val=1 by decide] using hh
    by_cases hp : p.Prime <;> by_cases hm : p%3=1 <;>
      simp [hp,hm,congr,weight,vonMangoldt.residueClass,vonMangoldt_apply_prime]
  rw [truncation]
  exact (prime_sum_bound R).trans (summ.sum_le_tsum _ fun n _ => mul_nonneg (Nat.cast_nonneg _) (allowance_nonneg n))

/-- Along an unbounded sequence of coordinate sums the count exceeds every
prescribed constant times n^s, for each fixed s<1. -/
theorem frequently_many (s C : ℝ) (hs : s<1) (hC : 0≤C) :
    ∃ᶠ n : ℕ in atTop, C*(n:ℝ)^s < (a n:ℝ) := by
  by_contra h
  have bounded : ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ C*(n:ℝ)^s := by
    simpa [Filter.Frequently] using h
  let e := (1-s)/2
  have he : 0<e := by dsimp [e]; linarith
  have hexp : s+e-2 < -1 := by dsimp [e]; linarith
  apply divergent_partition_sum
  apply Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_rpow.mpr hexp).mul_left (4*C/e))
  filter_upwards [bounded,eventually_ge_atTop (1:ℕ)] with n hn h1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hn0 : (0:ℝ) < n := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (allowance_nonneg n))]
  have logbound := Real.log_le_rpow_div hn0.le he
  change (a n:ℝ)*(4*Real.log n/(n:ℝ)^2) ≤ (4*C/e)*(n:ℝ)^(s+e-2)
  calc
    _ ≤ (C*(n:ℝ)^s)*(4*((n:ℝ)^e/e)/(n:ℝ)^2) := by
      apply mul_le_mul hn _ (by positivity [Real.log_nonneg hn1]) (by positivity)
      gcongr
    _ = _ := by
      rw [Real.rpow_sub hn0,Real.rpow_add hn0,Real.rpow_two]
      ring

/-- Cauchy condensation for the logarithmic comparison series. -/
private lemma log_series (r : ℝ) (hr : 1<r) :
    Summable (fun n : ℕ => 1/((n:ℝ)*(Real.log n)^r)) := by
  let f (n : ℕ) := 1/((n:ℝ)*(Real.log n)^r)
  have nz (n : ℕ) (hn : 2≤n) : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  apply (summable_condensed_iff_of_eventually_nonneg (f:=f) ?_ ?_).mp
  · have s := (Real.summable_nat_rpow.mpr (show -r < -1 by linarith)).mul_right
      ((Real.log 2)^r)⁻¹
    apply s.congr
    intro k
    change (k:ℝ)^(-r)*((Real.log 2)^r)⁻¹ =
      (2:ℝ)^k*(1/((↑((2:ℕ)^k):ℝ)*Real.log (↑((2:ℕ)^k):ℝ)^r))
    push_cast
    rw [Real.log_pow,Real.mul_rpow (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num)),
      Real.rpow_neg (Nat.cast_nonneg k)]
    field_simp
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl := (Real.log_pos (nz n hn)).le
    dsimp [f]; positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl := Real.log_pos (nz n hn)
    have hlog : Real.log n ≤ Real.log (↑n+1) := Real.log_le_log (by linarith [nz n hn]) (by linarith)
    dsimp [f]; push_cast
    apply one_div_le_one_div_of_le (mul_pos (by linarith [nz n hn]) (Real.rpow_pos_of_pos hl r))
    gcongr; linarith

/-- Terms with at most C*n/(log n)^(2+e) witnesses have finite total weight. -/
private lemma small_terms (C e : ℝ) (hC : 0≤C) (he : 0<e) :
    Summable fun n : ℕ => if (a n:ℝ) ≤ C*n/(Real.log n)^(2+e) then
      (a n:ℝ)*allowance n else 0 := by
  apply Summable.of_norm_bounded_eventually_nat
    ((log_series (1+e) (by linarith)).mul_left (4*C))
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hl := Real.log_pos hn'
  let L := Real.log n
  have hLp : 0<L := hl
  have hpow : L^(2+e) = L^(1+e)*L := by
    rw [show (2:ℝ)+e=(1+e)+1 by ring,Real.rpow_add hLp,Real.rpow_one]
  split_ifs with h
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (allowance_nonneg n))]
    calc
      _ ≤ (C*n/L^(2+e))*(4*L/(n:ℝ)^2) :=
        mul_le_mul_of_nonneg_right h (allowance_nonneg n)
      _ = _ := by
        change _ = 4*C*(1/((n:ℝ)*L^(1+e)))
        rw [hpow]
        field_simp [hLp.ne',(by linarith : (n:ℝ)≠0), (Real.rpow_pos_of_pos hLp (1+e)).ne']
  · simp only [norm_zero]; positivity

/-- Even the indices with more than this nearly linear number of witnesses
carry a divergent sum of log n / n. -/
theorem large_indices (C e : ℝ) (hC : 0≤C) (he : 0<e) :
    ¬ Summable fun n : ℕ => if C*n/(Real.log n)^(2+e) < (a n:ℝ)
      then Real.log n/n else 0 := by
  intro summ
  have small := small_terms C e hC he
  have bound (n : ℕ) : a n≤n := by
    rw [←card_witnesses]
    have h := card_le_card (filter_subset (s:=Icc 1 (n/2)) (fun x => (Q x (n-x)).Prime))
    change (witnesses n).card ≤ _ at h
    rw [Nat.card_Icc] at h
    omega
  apply divergent_partition_sum
  apply (small.add (summ.mul_left 4)).of_nonneg_of_le
    (fun n => mul_nonneg (Nat.cast_nonneg _) (allowance_nonneg n))
  intro n
  by_cases h : C*n/(Real.log n)^(2+e) < (a n:ℝ)
  · simp only [not_le.mpr h, ↓reduceIte, h, zero_add]
    calc
      _ ≤ (n:ℝ)*allowance n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast bound n) (allowance_nonneg n)
      _ = _ := by
        by_cases hn : n=0
        · simp [hn,allowance]
        · dsimp [allowance]; field_simp [(Nat.cast_ne_zero.mpr hn : (n:ℝ)≠0)]
  · simp [h,le_of_not_gt h]

theorem frequently_log_many (C e : ℝ) (hC : 0≤C) (he : 0<e) :
    ∃ᶠ n : ℕ in atTop, C*n/(Real.log n)^(2+e) < (a n:ℝ) := by
  intro bounded
  apply large_indices C e hC he
  apply (summable_zero : Summable (fun _ : ℕ => (0:ℝ))).congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [bounded] with n hn
  simp [hn]

/-- Only the ramified and split primes can divide a primitive norm.
Any such prime is automatically coprime to the first coordinate and the sum. -/
lemma prime_factor (x y p : ℕ) (hxy : x.Coprime (x+y)) (hp : p.Prime)
    (hd : p ∣ Q x y) : ¬p∣x ∧ ¬p∣x+y ∧ (p=3 ∨ p%3=1) := by
  let : Fact p.Prime := ⟨hp⟩
  let X : ZMod p := x
  let Y : ZMod p := y
  have zero : X^2+X*Y+Y^2=0 := by
    simpa [Q,X,Y] using (ZMod.natCast_eq_zero_iff (Q x y) p).mpr hd
  have common (hx : X=0) (hy : Y=0) : False := by
    have dx := (ZMod.natCast_eq_zero_iff x p).mp hx
    have dy := (ZMod.natCast_eq_zero_iff y p).mp hy
    exact hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd dx (dvd_add dx dy))
  have hX : X≠0 := by
    intro hx
    have : Y^2=0 := by simpa [hx] using zero
    exact common hx ((pow_eq_zero_iff (by decide)).mp this)
  have hY : Y≠0 := by
    intro hy
    have : X^2=0 := by simpa [hy] using zero
    exact common ((pow_eq_zero_iff (by decide)).mp this) hy
  refine ⟨fun hh => hX ((ZMod.natCast_eq_zero_iff x p).mpr hh),?_,?_⟩
  · intro hh
    have hsum : X+Y=0 := by simpa [X,Y] using (ZMod.natCast_eq_zero_iff (x+y) p).mpr hh
    have hsq : X^2=0 := by linear_combination zero - Y*hsum
    exact hX ((pow_eq_zero_iff (by decide)).mp hsq)
  · let u := X/Y
    have poly : u^2+u+1=0 := by dsimp [u]; field_simp; linear_combination zero
    by_cases eq : u=1
    · left
      have z : (3:ZMod p)=0 := by rw [eq] at poly; linear_combination poly
      have d : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using z)
      exact (Nat.prime_three.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one
    · right
      have cube : u^3=1 := by linear_combination (u-1)*poly
      have order : orderOf u=3 := orderOf_eq_prime cube eq
      have d := ZMod.orderOf_dvd_card_sub_one (show u ≠ 0 from div_ne_zero hX hY)
      rw [order] at d
      have := hp.two_le
      omega

/-- Omit primes that already divide the sum and all inert primes. -/
def sievePrimes (n B : ℕ) := (Nat.primesLE B).filter fun p => ¬p∣n ∧ (p=3 ∨ p%3=1)
def sieveStep (n B : ℕ) := ∏ p ∈ sievePrimes n B, p

lemma sieveStep_pos (n B : ℕ) : 0<sieveStep n B :=
  prod_pos fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos

lemma sieveStep_bound (n B : ℕ) : sieveStep n B ≤ 4^B := by
  have d : sieveStep n B ∣ primorial B := by
    rw [primorial_eq_prod_primesLE]
    exact prod_dvd_prod_of_subset _ _ id (filter_subset _ _)
  exact (Nat.le_of_dvd (primorial_pos _) d).trans (primorial_le_four_pow _)

lemma sieveStep_coprime (n B : ℕ) : (sieveStep n B).Coprime n := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.1

/-- Every coprime multiple of the sieve step within the partition interval
has only split prime factors above B in its norm, provided B includes 3. -/
theorem sifted_factor (n B x : ℕ) (hB : 3≤B) (hx : x≤n)
    (mult : sieveStep n B∣x) (cop : x.Coprime n) (p : ℕ) (hp : p.Prime)
    (dvd : p∣Q x (n-x)) : B<p ∧ p%3=1 := by
  have sum : x+(n-x)=n := by omega
  have ⟨dx,dn,split⟩ := prime_factor x (n-x) p (by rwa [sum]) hp dvd
  rw [sum] at dn
  have big : B<p := by
    by_contra! small
    have mem : p ∈ sievePrimes n B :=
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨small,hp⟩,dn,split⟩
    exact dx ((dvd_prod_of_mem id mem).trans mult)
  exact ⟨big,split.resolve_left (by omega)⟩

/-- A pointwise partial result. The first coordinate is explicit and may
be used as soon as twice the smaller prime product fits in the sum. -/
theorem rough_partition (n B : ℕ) (hB : 3≤B) (fit : 2*sieveStep n B ≤ n) :
    ∃ x ∈ Icc 1 (n/2), x.Coprime n ∧
      ∀ p : ℕ, p.Prime → p∣Q x (n-x) → B<p ∧ p%3=1 := by
  let x := sieveStep n B
  have pos := sieveStep_pos n B
  have cop := sieveStep_coprime n B
  refine ⟨x,mem_Icc.mpr ⟨pos,by dsimp [x]; omega⟩,cop,?_⟩
  exact sifted_factor n B x hB (by dsimp [x]; omega) dvd_rfl cop

theorem rough_partition_uniform (n B : ℕ) (hB : 3≤B) (fit : 2*4^B ≤ n) :
    ∃ x ∈ Icc 1 (n/2), x.Coprime n ∧
      ∀ p : ℕ, p.Prime → p∣Q x (n-x) → B<p ∧ p%3=1 :=
  rough_partition n B hB (by have := sieveStep_bound n B; omega)

#print axioms rough_partition_uniform
#print axioms sifted_factor
#print axioms large_indices
#print axioms frequently_log_many
#print axioms affine_obstruction
#print axioms prime_sum_bound
#print axioms divergent_partition_sum
#print axioms frequently_many
end EisensteinPartitions
