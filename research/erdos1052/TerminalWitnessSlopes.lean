import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! Bounded terminal witnesses for the 19423 branch of Erdős 1052.
The factor-support input is the conclusion of OMA.ThinTerminalClassify.classify_full
in the merged reduction #92022. All bounds here concern a fixed repeated prime z. -/

namespace TerminalWitnessSlopes

def charges : Finset ℕ := {223,3967,8191,19423}

def slopes : List ℕ := [2,4,8,16,32,64,128,256,446,512,892,1024,1784,2048,3568,
  4096,7136,7934,8192,14272,15868,16382,16384,28544,31736,32764,32768,38846]

private theorem small_charge_product :
    ∀ U ∈ charges.powerset, (∏ p ∈ U, p) ≤ 20000 → (∏ p ∈ U, p) ∈ insert 1 charges := by
  decide +kernel

private theorem small_slopes : ∀ i ∈ List.range 16, ∀ d ∈ insert 1 charges,
    0 < i → 2^i*d ≤ 40000 → 2^i*d ∈ slopes := by decide +kernel

/-- The remaining odd factor is at most 20000. Each of its prime factors is a
simple charge and occurs only once, so it is either 1 or a single charge. -/
theorem witness_slope {S : Finset ℕ} {z w i v : ℕ}
    (hz : z.Prime) (hzmin : 25000 ≤ z) (hS : ∀ p ∈ S, 25000 ≤ p)
    (hi : 0 < i) (hv : Odd v) (hfac : w+1=2^i*v) (hw : w < 1000000000)
    (hzw : z ∣ w+1)
    (hclass : ∀ p : ℕ, p.Prime → p ∣ v → p ∉ S → p ∈ charges ∧ ¬p*p ∣ v) :
    ∃ k ∈ slopes, w+1 = k*z := by
  have hpow : 2 ≤ 2^i := Nat.le_trans (by decide : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by decide) hi)
  have hn2 : ¬z ∣ 2 := fun h ↦ (show ¬z ≤ 2 by omega) (Nat.le_of_dvd (by decide) h)
  rw [hfac] at hzw
  obtain ⟨u, hu⟩ := (hz.dvd_mul.mp hzw).resolve_left (fun h ↦ hn2 (hz.dvd_of_dvd_pow h))
  have hpos : 0 < u := by
    by_contra! hu0
    have : u=0 := by omega
    simp [this] at hu
    simp [hu] at hv
  have huBound : u ≤ 20000 := by
    have h := Nat.mul_le_mul hpow (Nat.mul_le_mul_right u hzmin)
    rw [hu] at hfac
    omega
  have hdvd : u ∣ v := ⟨z, by rw [hu, Nat.mul_comm]⟩
  have primeData {p : ℕ} (hp : p.Prime) (hpu : p ∣ u) : p ∈ charges ∧ ¬p*p ∣ v :=
    hclass p hp (hpu.trans hdvd) (fun h ↦ (show ¬25000 ≤ p by
      have := Nat.le_of_dvd hpos hpu; omega) (hS p h))
  have hsf : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr
    (fun p hp hsq ↦ (primeData hp ((dvd_mul_right p p).trans hsq)).2 (hsq.trans hdvd))
  have hsub : u.primeFactors ⊆ charges := fun p hm ↦
    (primeData (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm)).1
  have hprod := Nat.prod_primeFactors_of_squarefree hsf
  have hcharge := small_charge_product _ (Finset.mem_powerset.mpr hsub)
  rw [hprod] at hcharge
  have heq : w+1=(2^i*u)*z := by rw [hfac,hu]; ring
  have hcap : 2^i*u ≤ 40000 := by
    have h := Nat.mul_le_mul_left (2^i*u) hzmin
    omega
  have hi16 : i < 16 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    have := Nat.le_mul_of_pos_right (2^i) hpos
    norm_num
    omega
  exact ⟨2^i*u, small_slopes i (List.mem_range.mpr hi16) u (hcharge huBound) hi hcap, heq⟩

def admissible (z k : ℕ) : Bool :=
  decide (126943 ≤ k*z-1 ∧ k*z ≤ 1000000000 ∧ (k*z-1)%3=1 ∧ (k*z-1).Prime)

def witnesses (z : ℕ) : Finset ℕ :=
  ((slopes.filter (admissible z)).map (fun k ↦ k*z-1)).toFinset

theorem mem_witnesses {z w k : ℕ} (hk : k ∈ slopes) (he : w+1=k*z)
    (hmin : 126943 ≤ w) (hw : w < 1000000000) (hres : w%3=1) (hp : w.Prime) :
    w ∈ witnesses z := by
  have hd : k*z-1=w := by omega
  have hcap : k*z ≤ 1000000000 := by omega
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,
    List.mem_filter.mpr ⟨hk, by simp [admissible,hd,hmin,hcap,hres,hp]⟩,hd⟩)

/-- Applying the terminal classification to all the witnesses in a block for one z.
An empty list of prime candidates rules out the whole fixed-z branch. -/
theorem bounded_terminals_subset (S T : Finset ℕ) {z : ℕ} (hz : z.Prime)
    (hzmin : 25000 ≤ z) (hS : ∀ p ∈ S, 25000 ≤ p)
    (hclass : ∀ w ∈ T, w.Prime ∧ 126943 ≤ w ∧ w%3=1 ∧
      ∃ i v : ℕ, 0 < i ∧ Odd v ∧ w+1=2^i*v ∧
        ∀ p : ℕ, p.Prime → p ∣ v → p ∉ S → p ∈ charges ∧ ¬p*p ∣ v) :
    T.filter (fun w ↦ w < 1000000000 ∧ z ∣ w+1) ⊆ witnesses z := by
  intro w hw
  obtain ⟨ht,hub,hdvd⟩ := Finset.mem_filter.mp hw
  obtain ⟨wp,lb,hr,i,v,hi,hv,hfac,hodd⟩ := hclass w ht
  obtain ⟨k,hk,he⟩ := witness_slope hz hzmin hS hi hv hfac hub hdvd hodd
  exact mem_witnesses hk he lb hub hr wp

/-- Screen the 28 multipliers using only a lower bound for z and its residue modulo 15. -/
def candidates (lo r : ℕ) : Finset ℕ :=
  slopes.toFinset.filter (fun k ↦ k*lo ≤ 1000000000 ∧ k*r%3=2 ∧ k*r%5≠1)

theorem filter_bound {z lo : ℕ} (hl : lo ≤ z) :
    (witnesses z).card ≤ (candidates lo (z%15)).card := by
  let f := fun k : ℕ ↦ k*z-1
  have hsubset : witnesses z ⊆ (candidates lo (z%15)).image f := by
    intro w hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    obtain ⟨hk,ok⟩ := List.mem_filter.mp hk
    obtain ⟨hmin,hcap,h3,hp⟩ := of_decide_eq_true ok
    apply Finset.mem_image.mpr
    refine ⟨k,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hk, ?_, ?_, ?_⟩,rfl⟩
    · exact (Nat.mul_le_mul_left k hl).trans hcap
    · have hEq : k*(z%15) ≡ k*z [MOD 3] :=
        ((Nat.mod_modEq z 15).of_dvd (by decide : 3 ∣ 15)).mul_left k
      change k*(z%15)%3=k*z%3 at hEq
      omega
    · have hEq : k*(z%15) ≡ k*z [MOD 5] :=
        ((Nat.mod_modEq z 15).of_dvd (by decide : 5 ∣ 15)).mul_left k
      change k*(z%15)%5=k*z%5 at hEq
      have h5 : ¬5 ∣ k*z-1 := fun h ↦ (Nat.dvd_prime hp).mp h |>.elim (by omega) (by omega)
      omega
  exact (Finset.card_le_card hsubset).trans Finset.card_image_le

private theorem residue_table : ∀ r ∈ List.range 15, r%5 ≠ 0 →
    (candidates 25000 r).card ≤ 13 ∧ (candidates 500000 r).card ≤ 6 := by decide +kernel

theorem at_most_thirteen {z : ℕ} (hz : 25000 ≤ z) (hp : z.Prime) : (witnesses z).card ≤ 13 :=
  (filter_bound hz).trans (residue_table (z%15) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by
    have h : ¬5 ∣ z := fun h ↦ ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
    omega)).1

theorem six_above_cutoff {z : ℕ} (hz : 500000 ≤ z) (hp : z.Prime) : (witnesses z).card ≤ 6 :=
  (filter_bound hz).trans (residue_table (z%15) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by
    have h : ¬5 ∣ z := fun h ↦ ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
    omega)).2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- A fixed prime has six candidates even after all the local primality tests. -/
theorem six_example : Nat.Prime 51169 ∧
    ({409351,1637407,22821373,26198527,104794111,419176447} : Finset ℕ) ⊆ witnesses 51169 := by
  have hZ : Nat.Prime 51169 := by norm_num1
  constructor
  · exact hZ
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem_witnesses (k := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num1)
    · exact mem_witnesses (k := 32) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num1)
    · exact mem_witnesses (k := 446) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num1)
    · exact mem_witnesses (k := 512) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num1)
    · exact mem_witnesses (k := 2048) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num1)
    · exact mem_witnesses (k := 8192) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num1)

/-- Distinct positive exponents of the same parity have sum at least 1+3+...+(2m-1). -/
theorem square_le_sum (E : Finset ℕ) (hpos : ∀ e ∈ E, 0 < e)
    (hpar : ∀ e ∈ E, ∀ f ∈ E, e%2=f%2) : E.card^2 ≤ ∑ e ∈ E, e := by
  classical
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert a E hlt ih =>
    have hsub := Finset.subset_insert a E
    have ha := Finset.mem_insert_self a E
    have hpos' : ∀ e ∈ E, 0 < e := fun e he ↦ hpos e (hsub he)
    have h := ih hpos' (fun e he f hf ↦ hpar e (hsub he) f (hsub hf))
    have hcard : E.card ≤ (a-1)/2 := by
      rw [← Finset.card_range ((a-1)/2)]
      apply Finset.card_le_card_of_injOn (fun e : ℕ ↦ (e-1)/2)
      · intro e he
        apply Finset.mem_range.mpr
        change (e-1)/2 < (a-1)/2
        have := hlt e he
        have := hpos' e he
        have := hpar e (hsub he) a ha
        omega
      · intro e he f hf hef
        change (e-1)/2 = (f-1)/2 at hef
        have := hpar e (hsub he) f (hsub hf)
        have := hpos' e he
        have := hpos' f hf
        omega
    have hstep : 2*E.card+1 ≤ a := by have := hpos a ha; omega
    have hn : a ∉ E := fun he ↦ (Nat.lt_irrefl a) (hlt a he)
    rw [Finset.card_insert_of_notMem hn, Finset.sum_insert hn]
    nlinarith

private theorem pow_two_mod_three (e : ℕ) :
    2^e%3 = if e%2=0 then 1 else 2 := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private theorem shared_parity {e f d x y : ℕ} (hx : x+1=2^e*d) (hy : y+1=2^f*d)
    (hrx : x%3=1) (hry : y%3=1) : e%2=f%2 := by
  have he : 2^e*d%3=2 := by omega
  have hf : 2^f*d%3=2 := by omega
  rw [Nat.mul_mod,pow_two_mod_three] at he hf
  split_ifs at he hf <;> omega

/-- Sum of square occupancies over all odd parts of the shifted simple primes. -/
theorem fiber_squares (T : Finset ℕ) (E D : ℕ → ℕ)
    (h : ∀ w ∈ T, 0 < E w ∧ w%3=1 ∧ w+1=2^(E w)*D w) :
    (∑ d ∈ T.image D, ((T.filter (fun w ↦ D w=d)).card)^2) ≤ ∑ w ∈ T, E w := by
  classical
  have one (d : ℕ) :
      let U := T.filter (fun w ↦ D w=d)
      U.card^2 ≤ ∑ w ∈ U, E w := by
    intro U
    have spec {w : ℕ} (hw : w ∈ U) : 0<E w ∧ w%3=1 ∧ w+1=2^(E w)*d := by
      obtain ⟨ht,hd⟩ := Finset.mem_filter.mp hw
      simpa [← hd] using h w ht
    have inj : Set.InjOn E (U : Set ℕ) := by
      intro w hw v hv he
      have hx := (spec hw).2.2
      rw [he,← (spec hv).2.2] at hx
      omega
    have hs := square_le_sum (U.image E) (by
      intro e he
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
      exact (spec hw).1) (by
      intro e he f hf
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hf
      exact shared_parity (spec hw).2.2 (spec hv).2.2 (spec hw).2.1 (spec hv).2.1)
    rwa [Finset.card_image_of_injOn inj,Finset.sum_image inj] at hs
  calc
    _ ≤ ∑ d ∈ T.image D, ∑ w ∈ T.filter (fun w ↦ D w=d), E w :=
      Finset.sum_le_sum (fun d _ ↦ one d)
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem D) E

def core : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}

open OMA.R_Erdos1052_erdos_1052_R2 in
/-- The ten forced simple primes already consume 48 powers of two in the
unitary-divisor product. The bound covers arbitrarily large remaining primes. -/
theorem unitary_fiber_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (E D : ℕ → ℕ) (hdis : Disjoint core T)
    (hcore : ∀ p ∈ core, p ∈ n.primeFactors ∧ n.factorization p=1)
    (hsimple : ∀ w ∈ T, w ∈ n.primeFactors ∧ n.factorization w=1)
    (h : ∀ w ∈ T, 0 < E w ∧ w%3=1 ∧ w+1=2^(E w)*D w) :
    48 + (∑ d ∈ T.image D, ((T.filter (fun w ↦ D w=d)).card)^2) ≤ padicValNat 2 n + 1 := by
  classical
  let F := fun p ↦ 1 + p ^ n.factorization p
  have hbal := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hbal
  have hsmall : 2^48 ∣ ∏ p ∈ core, F p := by
    have he : (∏ p ∈ core, F p) = ∏ p ∈ core, (p+1) := Finset.prod_congr rfl (fun p hp ↦ by
      simp only [F,(hcore p hp).2,pow_one,Nat.add_comm])
    rw [he]
    decide +kernel
  have hrest : 2^(∑ w ∈ T, E w) ∣ ∏ w ∈ T, F w := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro w hw
    rw [show F w=w+1 by simp [F,(hsimple w hw).2,Nat.add_comm],(h w hw).2.2]
    exact dvd_mul_right _ _
  have hsub : core ∪ T ⊆ n.primeFactors := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (fun hm ↦ (hcore p hm).1) (fun hm ↦ (hsimple p hm).1)
  have hdvd : 2^(48+∑ w ∈ T,E w) ∣ 2*n := by
    rw [pow_add,← hbal]
    apply Dvd.dvd.trans _ (Finset.prod_dvd_prod_of_subset _ _ F hsub)
    rw [Finset.prod_union hdis]
    exact Nat.mul_dvd_mul hsmall hrest
  have hle := (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by decide : 2≠0) hn.2.ne')).mp hdvd
  rw [padicValNat.mul (by decide) hn.2.ne',padicValNat_self] at hle
  have hf := fiber_squares T E D h
  omega

def oddShift (w : ℕ) := (w+1)/2^padicValNat 2 (w+1)

/-- The canonical odd parts require no choice of representation. The only
information about terminals used here is their large simple-prime membership
and the established residue 1 modulo 3. -/
theorem terminal_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ)
    (hd : ∀ p ∈ core, p ∣ n)
    (hmin : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → 25000 ≤ p)
    (ht : ∀ w ∈ T, 19423 < w ∧ w.Prime ∧ w ∣ n ∧ ¬w^2 ∣ n ∧ w%3=1) :
    48 + (∑ d ∈ T.image oddShift, ((T.filter (fun w ↦ oddShift w=d)).card)^2)
      ≤ padicValNat 2 n + 1 := by
  classical
  have one {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hs : ¬p^2 ∣ n) :
      p ∈ n.primeFactors ∧ n.factorization p=1 := by
    have hl := hp.factorization_pos_of_dvd hn.2.ne' hpn
    have hh := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hs
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩, by omega⟩
  have hc : ∀ p ∈ core, p.Prime ∧ p ≠ 2 ∧ p ≤ 19423 := by
    intro p hp
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  apply unitary_fiber_budget hn T (fun w ↦ padicValNat 2 (w+1)) oddShift
  · apply Finset.disjoint_left.mpr
    exact fun p hp ht' ↦ (not_lt_of_ge (hc p hp).2.2) (ht p ht').1
  · intro p hp
    obtain ⟨pr,p2,ub⟩ := hc p hp
    exact one pr (hd p hp) (fun hs ↦ (by omega : ¬25000≤p) (hmin p pr p2 hs))
  · intro w hw
    obtain ⟨_,pr,dv,ns,_⟩ := ht w hw
    exact one pr dv ns
  · intro w hw
    obtain ⟨lb,pr,_,_,res⟩ := ht w hw
    have hn0 : w+1≠0 := by omega
    have hd2 : 2^1 ∣ w+1 := by
      obtain ⟨k,hk⟩ := pr.odd_of_ne_two (by omega)
      exact ⟨k+1, by simp; omega⟩
    have hdE : 2^padicValNat 2 (w+1) ∣ w+1 := (padicValNat_dvd_iff_le hn0).mpr le_rfl
    exact ⟨(padicValNat_dvd_iff_le hn0).mp hd2, res, (Nat.mul_div_cancel' hdE).symm⟩

/-- With r distinct odd successor parts and 2^a exactly dividing n, the total
number of terminals satisfies |T|^2 ≤ r*(a-47). -/
theorem terminal_card_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ)
    (hd : ∀ p ∈ core, p ∣ n)
    (hmin : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → 25000 ≤ p)
    (ht : ∀ w ∈ T, 19423 < w ∧ w.Prime ∧ w ∣ n ∧ ¬w^2 ∣ n ∧ w%3=1) :
    T.card^2 ≤ (T.image oddShift).card * (padicValNat 2 n - 47) := by
  have h := terminal_budget hn T hd hmin ht
  calc
    T.card^2 = (∑ d ∈ T.image oddShift, (T.filter (fun w ↦ oddShift w=d)).card)^2 :=
      congrArg (·^2) (Finset.card_eq_sum_card_fiberwise (fun _ ↦ Finset.mem_image_of_mem oddShift))
    _ ≤ _ := sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ (by omega))

private def modularPower (a e m : ℕ) : ℕ := Id.run do
  let mut exponent := e
  let mut base := a%m
  let mut result := 1
  for _ in [:e.log2+1] do
    if exponent%2 == 1 then result := result*base%m
    base := base*base%m
    exponent := exponent/2
  return result

/-- Reproducible numerical check for the finite interval left by six_above_cutoff.
The return values are the number of tested primes, the maximum candidate count,
the number of maximizers and the first maximizing prime. This routine is independent
of the axiom-audited theorems and can be run with #eval smallPrimeSweep. -/
def smallPrimeSweep : Nat × Nat × Nat × Nat := Id.run do
  let limit := 500000
  let mut prime : ByteArray := ⟨Array.replicate limit 1⟩
  for idx in [0:limit.sqrt-1] do
    let p := idx+2
    if prime[p]! == 1 then
      for b in (⟨p*p,limit,p,by dsimp [p]; omega⟩ : Std.Legacy.Range) do
        prime := prime.set! b 0
  let mut counts : ByteArray := ⟨Array.replicate limit 0⟩
  for k in slopes do
    let upper := min limit (1000000000/k+1)
    let mut allowed : ByteArray := ⟨Array.replicate upper 1⟩
    for idx in [0:31621] do
      let p := idx+2
      if prime[p]! == 1 && k%p != 0 then
        let residue := modularPower k (p-2) p
        for b in (⟨residue,upper,p,by dsimp [p]; omega⟩ : Std.Legacy.Range) do
          allowed := allowed.set! b 0
    for z in [25000:upper] do
      if prime[z]! == 1 && allowed[z]! == 1 && k*z-1 ≥ 126943 && k*z%3 == 2 then
        counts := counts.set! z (counts[z]!+1)
  let mut tested := 0
  let mut best := 0
  let mut ties := 0
  let mut first := 0
  for z in [25000:limit] do
    if prime[z]! == 1 then
      tested := tested+1
      let c := counts[z]!.toNat
      if c > best then
        best := c
        ties := 1
        first := z
      else if c == best then
        ties := ties+1
  return (tested,best,ties,first)

#print axioms bounded_terminals_subset
#print axioms terminal_budget
#print axioms terminal_card_square
#print axioms unitary_fiber_budget
#print axioms at_most_thirteen
#print axioms six_above_cutoff
#print axioms six_example
#print axioms witness_slope
#print axioms mem_witnesses

end TerminalWitnessSlopes
