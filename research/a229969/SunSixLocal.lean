import Mathlib

/-!
# Local sieves for Sun's six prime conditions (OEIS A229969)

The six prime candidates are 2u−1 for u=x,y,z,xy,xz,yz and x+y+z=n.
References: Zhi-Wei Sun, OEIS A229969 (https://oeis.org/A229969), and
Conjectures on representations involving primes (https://arxiv.org/abs/1211.1588).

For every cutoff at least 64, the product of normalized local densities
is at least 27. The CRT turns the local choices into a quantitative lower
bound on the number of ordered rough triples, also in a balanced region.
The final finite certificate tests the limitation of that region at n=3004.
-/
namespace SunSixLocal
open Finset

def Allowed {R : Type*} [CommRing R] (x y z : R) : Prop :=
  2*x ≠ 1 ∧ 2*y ≠ 1 ∧ 2*z ≠ 1 ∧ 2*(x*y) ≠ 1 ∧ 2*(x*z) ≠ 1 ∧ 2*(y*z) ≠ 1

instance {R : Type*} [CommRing R] [DecidableEq R] (x y z : R) : Decidable (Allowed x y z) := by
  unfold Allowed; infer_instance

/-- At x=0, one of y=0 and y=1 works in every characteristic. -/
theorem local_choice {F : Type*} [Field F] (n : F) :
    ∃ y : ℕ, y ≤ 1 ∧ Allowed (0:F) y (n-y) := by
  by_cases h : 2*n = 1
  · refine ⟨1, le_rfl, ?_⟩
    have htwo : (2:F) ≠ 1 := by intro eq; apply one_ne_zero (α:=F); linear_combination eq
    have nonzero : (2:F) ≠ 0 := by intro eq; rw [eq,zero_mul] at h; exact zero_ne_one h
    have ok : 2*(n-1) ≠ 1 := by intro eq; apply nonzero; linear_combination h-eq
    simp [Allowed,htwo,ok]
  · exact ⟨0,by decide,by simp [Allowed,h]⟩

/-- All six positive-natural-number candidates are coprime to the sieve modulus. -/
def Rough (W x y z : ℕ) : Prop :=
  ∀ u ∈ ([x,y,z,x*y,x*z,y*z] : List ℕ), (2*u-1).Coprime W

private theorem rough_of_local {W x y z : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (safe : ∀ p, p.Prime → p ∣ W → Allowed (x:ZMod p) y z) : Rough W x y z := by
  intro u hu
  by_contra no
  obtain ⟨p,hp,hd,hW⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  have h := safe p hp hW
  have up : 1 ≤ 2*u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> change 0 < _ <;> positivity
  have cast := (ZMod.natCast_eq_zero_iff (2*u-1) p).mpr hd
  rw [Nat.cast_sub up] at cast
  push_cast at cast
  have eq := sub_eq_zero.mp cast
  simp only [Allowed] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> push_cast at eq <;> tauto

/-- A single residue for the middle variable works for all prime factors of W,
while the first variable can be any positive multiple of W. -/
theorem global_class (n W : ℕ) (hW : 0<W) :
    ∃ b < W, ∀ x y z : ℕ, 0<x → 0<y → 0<z → x+y+z=n →
      W ∣ x → y ≡ b [MOD W] → Rough W x y z := by
  classical
  have choices (p : ℕ) (hp : p.Prime) : ∃ y : ℕ, y≤1 ∧ Allowed (0:ZMod p) y ((n:ZMod p)-y) := by
    let : Fact p.Prime := ⟨hp⟩
    exact local_choice (n:ZMod p)
  let u (p : ℕ) := if hp : p.Prime then (choices p hp).choose else 0
  let S := W.primeFactors
  have nz : ∀ p ∈ S, id p ≠ 0 := fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero
  have co : Set.Pairwise (S:Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr ne
  let b := Nat.chineseRemainderOfFinset u id S nz co
  have lim := Nat.chineseRemainderOfFinset_lt_prod u id nz co
  change b.val < ∏ p ∈ W.primeFactors, p at lim
  refine ⟨b,lim.trans_le (Nat.le_of_dvd hW (Nat.prod_primeFactors_dvd W)),?_⟩
  intro x y z hx hy hz sum xw yw
  apply rough_of_local hx hy hz
  intro p hp pw
  have hmem : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp,pw,hW.ne'⟩
  have xc : (x:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (pw.trans xw)
  have yc : (y:ZMod p)=(u p:ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    ((yw.of_dvd pw).trans (b.property p hmem))
  have zc : (z:ZMod p)=(n:ZMod p)-(u p:ℕ) := by
    have eq := congrArg (fun a:ℕ => (a:ZMod p)) sum
    push_cast at eq
    rw [xc,yc] at eq
    linear_combination eq
  rw [xc,yc,zc]
  simpa [u,hp] using (choices p hp).choose_spec.2

/-- A K by K grid of distinct ordered triples survives every prime factor of W. -/
theorem rough_count {n W K : ℕ} (hw : 0<W) (cap : 5*(K*W) ≤ n) :
    ∃ T : Finset (ℕ × ℕ), T.card = K^2 ∧ ∀ v ∈ T,
      0<v.1 ∧ v.1≤v.2 ∧ v.2≤n-v.1-v.2 ∧ Rough W v.1 v.2 (n-v.1-v.2) := by
  classical
  obtain ⟨b,bl,safe⟩ := global_class n W hw
  let f (v : ℕ×ℕ) := ((v.1+1)*W,(K+v.2)*W+b)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have a := congrArg Prod.fst eq
    have c := congrArg Prod.snd eq
    simp [f,hw.ne'] at a c
    exact Prod.ext a c
  refine ⟨((range K) ×ˢ (range K)).image f,by simp [Finset.card_image_of_injective _ inj,pow_two],?_⟩
  rintro v hv
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hm
  have il := Finset.mem_range.mp hi
  have jl := Finset.mem_range.mp hj
  change 0 < (i+1)*W ∧ _
  have xp : 0<(i+1)*W := by positivity
  have xmax := Nat.mul_le_mul_right W (show i+1≤K by omega)
  have jmax := Nat.mul_le_mul_right W (show j+1≤K by omega)
  have yp : 0 < (K+j)*W+b := by
    have hk : 0<K := by omega
    positivity
  have add := Nat.add_mul K j W
  have sub := Nat.add_mul j 1 W
  simp only [one_mul] at sub
  dsimp [f]
  refine ⟨xp,by omega,by omega, safe _ _ _ xp yp (by omega) (by omega)
    (dvd_mul_left _ _) ?_⟩
  simp [Nat.ModEq,Nat.add_mod]


/-- The ordered residue pairs giving six nonzero candidates at a fixed sum. -/
def survivors (p : ℕ) [Fact p.Prime] (n : ZMod p) : Finset (ZMod p × ZMod p) :=
  univ.filter fun a => Allowed a.1 a.2 (n-a.1-a.2)

private def rotate {F : Type*} [Field F] (n : F) : (F×F) ≃ (F×F) where
  toFun a := (a.2,n-a.1-a.2)
  invFun a := (n-a.1-a.2,a.1)
  left_inv a := by ext <;> dsimp; ring
  right_inv a := by ext <;> dsimp; ring

private lemma local_pair_bound {p : ℕ} [Fact p.Prime] (two : (2:ZMod p)≠0)
    (e : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p)) :
    (univ.filter fun v => 2*(e v).1=1 ∨ 2*(e v).1*(e v).2=1).card ≤ p+(p-1) := by
  classical
  let A := univ.filter fun v => 2*(e v).1=1
  let B := univ.filter fun v => 2*(e v).1*(e v).2=1
  have ac : A.card ≤ (univ : Finset (ZMod p)).card := by
    apply card_le_card_of_injOn (fun v => (e v).2) (fun _ _ => mem_univ _)
    intro v hv w hw eq
    have line := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
    exact e.injective (Prod.ext (mul_left_cancel₀ two line) eq)
  have nonzero {v} (h : v∈B) : 2*(e v).1 ≠ 0 := by
    have eq := (mem_filter.mp h).2
    intro z
    rw [z,zero_mul] at eq
    exact zero_ne_one eq
  have bc : B.card ≤ ((univ : Finset (ZMod p)).erase 0).card := by
    apply card_le_card_of_injOn (fun v => (e v).1)
    · intro v hv
      exact mem_erase.mpr ⟨fun eq => nonzero hv (by change (e v).1 = 0 at eq; rw [eq,mul_zero]),mem_univ _⟩
    · intro v hv w hw eq
      have curve := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
      change (e v).1 = (e w).1 at eq
      rw [←eq] at curve
      exact e.injective (Prod.ext eq (mul_left_cancel₀ (nonzero hv) curve))
  rw [Finset.filter_or]
  exact (card_union_le A B).trans (by simpa [ZMod.card] using Nat.add_le_add ac bc)

/-- Each linear equation excludes p pairs; each product equation excludes at
most p−1. Their union leaves the stated uniform bound for every odd prime. -/
theorem survivor_bound {p : ℕ} [Fact p.Prime] (odd : p≠2) (n : ZMod p) :
    p*p ≤ (survivors p n).card + 3*(p+(p-1)) := by
  classical
  have two : (2:ZMod p)≠0 := by
    intro h
    have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp div)
  let bad (e : (ZMod p×ZMod p) ≃ (ZMod p×ZMod p)) :=
    univ.filter fun v => 2*(e v).1=1 ∨ 2*(e v).1*(e v).2=1
  let A := bad (Equiv.refl _)
  let B := bad (rotate n)
  let C := bad ((rotate n).trans (rotate n))
  let pred (v : ZMod p × ZMod p) := Allowed v.1 v.2 (n-v.1-v.2)
  have union : (univ.filter fun v => ¬pred v) = A ∪ B ∪ C := by
    ext v
    simp only [mem_union,A,B,C,bad,mem_filter,mem_univ,true_and]
    change (¬ Allowed v.1 v.2 (n-v.1-v.2)) ↔
      (((2*v.1=1 ∨ 2*v.1*v.2=1) ∨
        (2*v.2=1 ∨ 2*v.2*(n-v.1-v.2)=1)) ∨
        (2*(n-v.1-v.2)=1 ∨ 2*(n-v.1-v.2)*(n-v.2-(n-v.1-v.2))=1))
    have id : n-v.2-(n-v.1-v.2)=v.1 := by ring
    simp only [Allowed,id,mul_assoc,mul_comm (n-v.1-v.2) v.1]
    tauto
  have total := card_filter_add_card_filter_not (s:=univ) pred
  rw [union] at total
  change (survivors p n).card + (A∪B∪C).card = _ at total
  simp only [card_univ,Fintype.card_prod,ZMod.card] at total
  have ab := card_union_le A B
  have abc := card_union_le (A∪B) C
  have ac : A.card ≤ _ := local_pair_bound two (Equiv.refl _)
  have bc : B.card ≤ _ := local_pair_bound two (rotate n)
  have cc : C.card ≤ _ := local_pair_bound two ((rotate n).trans (rotate n))
  omega


/-- Local density divided by the density of six independent nonzero residues. -/
noncomputable def localFactor (n p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ((survivors p n).card : ℝ) / (p:ℝ)^2 / (1-1/(p:ℝ))^6
  else 1

private theorem factor_nonneg (n p : ℕ) : 0 ≤ localFactor n p := by
  unfold localFactor
  split <;> positivity

private theorem large_factor (n p : ℕ) (hp : 64≤p) :
    1-30/(p:ℝ)^2 ≤ localFactor n p := by
  unfold localFactor
  split
  next prime =>
    let : Fact p.Prime := ⟨prime⟩
    let u : ℝ := 1/(p:ℝ)
    let D : ℝ := (1-u)^6
    have pp : (64:ℝ)≤p := by exact_mod_cast hp
    have pp0 : 0<(p:ℝ) := by linarith
    have up : 0≤u := by dsimp [u]; positivity
    have ub : u≤1/64 := by dsimp [u]; exact one_div_le_one_div_of_le (by norm_num) pp
    have vp : 0≤1-u := by linarith
    have dl : 1/2 ≤ D := calc
      (1/2:ℝ) ≤ (63/64:ℝ)^6 := by norm_num
      _ ≤ D := by dsimp [D]; gcongr; linarith
    have dh : D ≤ 1-6*u+15*u^2 := by
      have pos : 0 ≤ u^3*((1-u)^3+3*(1-u)^2+6*(1-u)+10) := by positivity
      dsimp [D]; linarith only [pos]
    have count := survivor_bound (show p ≠ 2 by omega) (n:ZMod p)
    have count' : p*p ≤ (survivors p n).card + 6*p := by omega
    have cast : (p:ℝ)*(p:ℝ) ≤ (survivors p n).card + 6*(p:ℝ) := by exact_mod_cast count'
    have density : 1-6*u ≤ ((survivors p n).card:ℝ)/(p:ℝ)^2 := by
      apply (le_div_iff₀ (by positivity : 0 < (p:ℝ)^2)).mpr
      dsimp [u]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right cast pp0.le]
    have bound : (1-30*u^2)*D ≤ 1-6*u := by
      nlinarith only [dh,mul_le_mul_of_nonneg_right dl (sq_nonneg u)]
    have final := (le_div_iff₀ (show 0<D by linarith)).mpr (bound.trans density)
    simpa only [u,D,div_pow,one_pow,mul_one_div] using final
  next => simp; positivity

/-- A rational lower bound for the first few local factors using the exact
minimum survivor counts at 2, 3 and 5, and the six-curve union bound thereafter. -/
private def firstFactor (p : ℕ) : ℚ :=
  if p.Prime then
    let hits := if p=2 then 4 else if p=3 then 2 else if p=5 then 7 else p*p-3*(p+(p-1))
    (hits:ℚ)/(p:ℚ)^2/(1-1/(p:ℚ))^6
  else 1

private theorem min2 : ∀ v : ZMod 2, 4 ≤ (survivors 2 v).card := by decide +kernel

private theorem min3 : ∀ v : ZMod 3, 2 ≤ (survivors 3 v).card := by decide +kernel

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem min5 : ∀ v : ZMod 5, 7 ≤ (survivors 5 v).card := by decide +kernel

private theorem first_le (n p : ℕ) : (firstFactor p : ℝ) ≤ localFactor n p := by
  unfold firstFactor localFactor
  split
  next hp =>
    let : Fact p.Prime := ⟨hp⟩
    have cnt : (if p=2 then 4 else if p=3 then 2 else if p=5 then 7 else p*p-3*(p+(p-1)))
        ≤ (survivors p n).card := by
      by_cases a : p=2
      · subst p
        exact min2 _
      by_cases b : p=3
      · subst p; simp only [if_neg a]
        exact min3 _
      by_cases c : p=5
      · subst p; simp only [if_neg a,if_neg b]
        exact min5 _
      simp only [if_neg a,if_neg b,if_neg c]
      have := survivor_bound a (n:ZMod p)
      omega
    push_cast
    gcongr
    exact_mod_cast cnt
  next hp => simp

private theorem first_nonneg (p : ℕ) : 0 ≤ firstFactor p := by
  unfold firstFactor; split <;> positivity

private theorem base_product (n : ℕ) : 54 ≤ ∏ p ∈ range 65, localFactor n p := by
  have h : (54:ℚ) ≤ ∏ p ∈ range 65, firstFactor p := by decide +kernel
  have cast : (54:ℝ) ≤ ∏ p ∈ range 65, (firstFactor p:ℝ) := by exact_mod_cast h
  exact cast.trans (prod_le_prod (fun p _ => by exact_mod_cast first_nonneg p) (fun p _ => first_le n p))

/-- Uniform positive bound for every finite initial product of local factors
through a cutoff of at least 64, independent of the integer being represented. -/
theorem normalized_product (n N : ℕ) (hN : 64≤N) :
    27 ≤ ∏ p ∈ range (N+1), localFactor n p := by
  suffices h : ∀ (k:ℕ), k ≥ 64 → 54*(1/2+30/(k:ℝ)) ≤ ∏ p ∈ range (k+1), localFactor n p by
    have pos : 0≤30/(N:ℝ) := by positivity
    linarith [h N hN]
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    exact le_trans (by norm_num) (base_product n)
  | succ k hk ih =>
    rw [prod_range_succ]
    have kr : (64:ℝ) ≤ k := by exact_mod_cast hk
    have kp : 0 < (k:ℝ) := by linarith
    have kp1 : 0 < (k:ℝ)+1 := by linarith
    let A : ℝ := 1/2 + 30/(k:ℝ)
    have alo : 0≤A := by dsimp [A]; positivity
    have ahi : A≤1 := by dsimp [A]; rw [add_comm,←le_sub_iff_add_le]; apply (div_le_iff₀ kp).mpr; linarith
    have small : 0≤30/((k:ℝ)+1)^2 := by positivity
    have bound : 0 ≤ 1-30/((k:ℝ)+1)^2 := by
      have : (30:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr this)
    have step : 1/2+30/((k:ℝ)+1) ≤ A*(1-30/((k:ℝ)+1)^2) := by
      have apart : 30/(k:ℝ)-30/((k:ℝ)+1)^2 ≥ 30/((k:ℝ)+1) := by
        field_simp
        nlinarith
      have prod := mul_le_mul_of_nonneg_right ahi small
      dsimp [A] at *
      linarith only [apart,prod]
    have lf := large_factor n (k+1) (by omega)
    push_cast at lf ⊢
    exact (show 54*(1/2+30/((k:ℝ)+1)) ≤ (54*A)*(1-30/((k:ℝ)+1)^2) by linarith only [step]).trans
      (mul_le_mul ih lf bound (prod_nonneg fun p _ => factor_nonneg n p))


def hitCount (n p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (survivors p n).card
  else 1

private theorem crt_lift {L : ℕ} (b : ∀ i : L.primesLE, ZMod (i:ℕ)) :
    ∃ x < primorial L, ∀ i : L.primesLE, (x : ZMod (i:ℕ)) = b i := by
  classical
  let S := L.primesLE
  let rep (p : ℕ) := if h : p∈S then (b ⟨p,h⟩).val else 0
  have nz : ∀ p∈S, id p ≠ 0 := fun _ h => (Nat.prime_of_mem_primesLE h).ne_zero
  have co : Set.Pairwise (S:Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq h => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr h
  let c := Nat.chineseRemainderOfFinset rep id S nz co
  have h := Nat.chineseRemainderOfFinset_lt_prod rep id nz co
  refine ⟨c,by simpa [S,primorial_eq_prod_primesLE] using h,?_⟩
  rintro ⟨p,hp⟩
  let : NeZero p := ⟨(Nat.prime_of_mem_primesLE hp).ne_zero⟩
  have cast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (c.property p hp)
  simpa [rep,S,hp] using cast

/-- The CRT lifts every combination of surviving local pairs into an ordered
grid on the plane x+y+z=n. Its size retains all the local multiplicities. -/
theorem full_grid (n L K : ℕ) (cap : (5*K+3)*primorial L ≤ n) :
    ∃ T : Finset (ℕ×ℕ), T.card = K^2 * ∏ p ∈ L.primesLE, hitCount n p ∧
      ∀ v ∈ T, 0<v.1 ∧ v.1≤v.2 ∧ v.2≤n-v.1-v.2 ∧ Rough (primorial L) v.1 v.2 (n-v.1-v.2) := by
  classical
  let W := primorial L
  have wp : 0<W := primorial_pos L
  let P := ↥L.primesLE
  let inst (p : P) : Fact (p:ℕ).Prime := ⟨Nat.prime_of_mem_primesLE p.property⟩
  let V := ∀ p : P, ↥(survivors (p:ℕ) (n:ZMod (p:ℕ)))
  have vx (v : V) := crt_lift (fun p => (v p).val.1)
  have vy (v : V) := crt_lift (fun p => (v p).val.2)
  let x (v : V) := (vx v).choose
  let y (v : V) := (vy v).choose
  let D := V × (Fin K × Fin K)
  let lift (d : D) := (((d.2.1:ℕ)+1)*W+x d.1, (K+1+(d.2.2:ℕ))*W+y d.1)
  have residue (d : D) (p : P) :
      ((lift d).1 : ZMod (p:ℕ)) = (d.1 p).val.1 ∧ ((lift d).2 : ZMod (p:ℕ)) = (d.1 p).val.2 := by
    obtain ⟨pl,pr⟩ := Nat.mem_primesLE.mp p.property
    have zero := (ZMod.natCast_eq_zero_iff W p).mpr (pr.dvd_primorial_iff.mpr pl)
    dsimp only [lift]
    push_cast
    rw [zero]
    simp only [mul_zero,zero_add]
    exact ⟨(vx d.1).choose_spec.2 p,(vy d.1).choose_spec.2 p⟩
  have inj : Function.Injective lift := by
    rintro ⟨v,i,j⟩ ⟨w,k,l⟩ eq
    have vw : v=w := by
      funext p
      apply Subtype.ext
      apply Prod.ext
      · exact (residue (v,(i,j)) p).1.symm.trans ((congrArg (fun a : ℕ×ℕ => (a.1:ZMod (p:ℕ))) eq).trans (residue (w,(k,l)) p).1)
      · exact (residue (v,(i,j)) p).2.symm.trans ((congrArg (fun a : ℕ×ℕ => (a.2:ZMod (p:ℕ))) eq).trans (residue (w,(k,l)) p).2)
    subst w
    have h := congrArg Prod.fst eq
    have h' := congrArg Prod.snd eq
    simp [lift,wp.ne'] at h h'
    exact Prod.ext rfl (Prod.ext (Fin.ext h) (Fin.ext h'))
  have vcard : Fintype.card V = ∏ p ∈ L.primesLE, hitCount n p := by
    change Fintype.card (∀ p:P, ↥(survivors (p:ℕ) n)) = _
    rw [Fintype.card_pi,← prod_coe_sort L.primesLE (hitCount n)]
    apply prod_congr rfl
    intro p _
    simp [hitCount,Nat.prime_of_mem_primesLE p.property]
  refine ⟨univ.image lift,by simp [card_image_of_injective _ inj,D,Fintype.card_prod,vcard,pow_two,mul_comm],?_⟩
  rintro v hv
  obtain ⟨d,_,rfl⟩ := mem_image.mp hv
  let X := (lift d).1
  let Y := (lift d).2
  have xb : x d.1 < W := (vx d.1).choose_spec.1
  have yb : y d.1 < W := (vy d.1).choose_spec.1
  have ki := d.2.1.isLt
  have kj := d.2.2.isLt
  have lema := Nat.mul_le_mul_right W (show (d.2.1:ℕ)+1 ≤ K by omega)
  have lemb := Nat.mul_le_mul_right W (show (d.2.2:ℕ)+1 ≤ K by omega)
  have eqx : X = (d.2.1:ℕ)*W+W+x d.1 := by dsimp [X,lift]; ring
  have eqy : Y = K*W+W+(d.2.2:ℕ)*W+y d.1 := by dsimp [Y,lift]; ring
  change (5*K+3)*W ≤ n at cap
  rw [Nat.add_mul,Nat.mul_assoc] at cap
  simp only [Nat.add_mul,one_mul] at lema lemb
  have xs : 0<X := by omega
  have xy : X≤Y := by omega
  have yz : Y≤n-X-Y := by omega
  refine ⟨xs,xy,yz,rough_of_local xs (xs.trans_le xy) ((xs.trans_le xy).trans_le yz) ?_⟩
  intro p prime pd
  have pl := prime.dvd_primorial_iff.mp pd
  let j : P := ⟨p,Nat.mem_primesLE.mpr ⟨pl,prime⟩⟩
  obtain ⟨rx,ry⟩ := residue d j
  have val := (mem_filter.mp (d.1 j).property).2
  have nz : ((n-X-Y : ℕ):ZMod p) = (n:ZMod p) - (X:ZMod p) - (Y:ZMod p) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  change Allowed (X:ZMod p) Y ((n-X-Y:ℕ):ZMod p)
  rw [nz]
  change (X:ZMod p) = _ at rx
  change (Y:ZMod p) = _ at ry
  rw [rx,ry]
  exact val


private theorem product_identity (n L : ℕ) :
    ∏ p ∈ range (L+1), localFactor n p =
      (∏ p ∈ L.primesLE, (hitCount n p : ℝ)) / (primorial L:ℝ)^2 /
        (((primorial L).totient:ℝ)/(primorial L:ℝ))^6 := by
  classical
  let f (p : ℕ) := (hitCount n p : ℝ)/(p:ℝ)^2/(1-1/(p:ℝ))^6
  have fh (p) : localFactor n p = if p.Prime then f p else 1 := by
    by_cases hp : p.Prime <;> simp [localFactor,hitCount,f,hp]
  simp_rw [fh]
  rw [← Finset.prod_filter]
  change ∏ p ∈ L.primesLE, f p = _
  have pp : (∏ p ∈ L.primesLE, (p:ℝ)) = (primorial L:ℝ) := by
    rw [primorial_eq_prod_primesLE]; push_cast; rfl
  have wp : 0 < (primorial L:ℝ) := by exact_mod_cast primorial_pos L
  have phi : ∏ p ∈ L.primesLE, (1-1/(p:ℝ)) = ((primorial L).totient:ℝ)/(primorial L:ℝ) := by
    apply (eq_div_iff wp.ne').mpr
    rw [mul_comm]
    have q := (Nat.totient_eq_mul_prod_factors (primorial L)).symm
    rw [primeFactors_primorial] at q
    simp only [one_div]
    have cast := congrArg (fun a : ℚ => (a:ℝ)) q
    push_cast at cast
    exact cast
  simp only [f,prod_div_distrib,prod_pow,pp,phi]

/-- In the actual ordered simplex, a box of whole primorial periods contains at
least 27 K² W² (φ(W)/W)⁶ survivors whenever n ≥ (5K+3)W and W is the product
of primes through L ≥ 64. -/
theorem quantitative_sieve (n L K : ℕ) (large : 64≤L) (cap : (5*K+3)*primorial L ≤ n) :
    let W := primorial L
    ∃ T : Finset (ℕ×ℕ),
      27*(K:ℝ)^2*(W:ℝ)^2*((W.totient:ℝ)/(W:ℝ))^6 ≤ T.card ∧
      ∀ v ∈ T, 0<v.1 ∧ v.1≤v.2 ∧ v.2≤n-v.1-v.2 ∧ Rough W v.1 v.2 (n-v.1-v.2) := by
  let W := primorial L
  obtain ⟨T,size,safe⟩ := full_grid n L K cap
  refine ⟨T,?_,safe⟩
  have wp : 0 < (W:ℝ) := by exact_mod_cast primorial_pos L
  have ph : 0 < (W.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (primorial_pos L))
  have h := normalized_product n L large
  rw [product_identity] at h
  change 27 ≤ _ / (W:ℝ)^2 / ((W.totient:ℝ)/(W:ℝ))^6 at h
  have bound := (le_div_iff₀ (by positivity)).mp ((le_div_iff₀ (by positivity)).mp h)
  rw [size]
  push_cast
  change 27*(K:ℝ)^2*(W:ℝ)^2*((W.totient:ℝ)/(W:ℝ))^6 ≤ _
  calc
    _ = (K:ℝ)^2*(27*((W.totient:ℝ)/(W:ℝ))^6*(W:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (sq_nonneg _)


private theorem translate_rough {W x y z t : ℕ} (wx : W ∣ t)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (r : Rough W x y z) :
    Rough W (t+x) (t+y) (t+z) := by
  apply rough_of_local (by omega) (by omega) (by omega)
  intro p prime pw
  have tz : (t:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (pw.trans wx)
  have forbid (u : ℕ) (h : u ∈ ([x,y,z,x*y,x*z,y*z]:List ℕ)) (pos : 0<u) : 2*(u:ZMod p) ≠ 1 := by
    intro bad
    have eq : ((2*u-1:ℕ):ZMod p)=0 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      exact sub_eq_zero.mpr bad
    have div := (ZMod.natCast_eq_zero_iff _ _).mp eq
    exact prime.ne_one (Nat.eq_one_of_dvd_coprimes (r u h) div pw)
  simp only [Nat.cast_add,tz,zero_add,Allowed]
  exact ⟨forbid x (by simp) hx,forbid y (by simp) hy,forbid z (by simp) hz,
    by simpa using forbid (x*y) (by simp) (by positivity),
    by simpa using forbid (x*z) (by simp) (by positivity),
    by simpa using forbid (y*z) (by simp) (by positivity)⟩

/-- The density estimate persists with all three parts between 0.30n and
0.35n, by translating the grid by a common multiple of the sieve period. -/
theorem balanced_sieve (n L K : ℕ) (large : 64≤L)
    (cap : 40*((5*K+6)*primorial L) ≤ n) :
    let W := primorial L
    ∃ T : Finset (ℕ×ℕ),
      27*(K:ℝ)^2*(W:ℝ)^2*((W.totient:ℝ)/(W:ℝ))^6 ≤ T.card ∧
      ∀ v ∈ T, let z := n-v.1-v.2
        0<v.1 ∧ v.1≤v.2 ∧ v.2≤z ∧ 3*n≤10*v.1 ∧ 20*z≤7*n ∧ Rough W v.1 v.2 z := by
  let W := primorial L
  let B := (5*K+3)*W
  let t := ((n-B)/(3*W))*W
  let r := n-3*t
  have eq : 3*t+(n-B)%(3*W) = n-B := by
    simpa [t,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm] using Nat.mod_add_div (n-B) (3*W)
  have rem := Nat.mod_lt (n-B) (show 0<3*W by have := primorial_pos L; dsimp [W]; positivity)
  have big : 40*(B+3*W) ≤ n := by
    change 40*((5*K+6)*W) ≤ n at cap
    dsimp [B]; nlinarith only [cap]
  have Bsmall : B ≤ r := by dsimp [r]; omega
  have rsmall : 40*r ≤ n := by dsimp [r]; omega
  have rt : 3*t+r=n := by dsimp [r]; omega
  obtain ⟨T,num,safe⟩ := quantitative_sieve r L K large Bsmall
  let f (v : ℕ×ℕ) := (t+v.1,t+v.2)
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa [f] using h
  refine ⟨T.image f,by simpa [card_image_of_injective _ inj] using num,?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨xx,xy,yz,rough⟩ := safe v hv
  have xx' : v.1+v.2 ≤ r := by omega
  have eqz : n-(t+v.1)-(t+v.2) = t+(r-v.1-v.2) := by omega
  dsimp only [f]
  rw [eqz]
  exact ⟨by omega,by omega,by omega,by omega,by omega,
    translate_rough (dvd_mul_left W _) xx (xx.trans_le xy) ((xx.trans_le xy).trans_le yz) rough⟩

/-- For balanced triples, sieving through n/2 tests primality exactly: every
candidate exceeds the cutoff and its least factor, if composite, is below it. -/
theorem balanced_prime_test {n x y z : ℕ} (hn : 3000<n)
    (xy : x≤y) (yz : y≤z) (low : 3*n≤10*x) (high : 20*z≤7*n) :
    Rough (primorial (n/2)) x y z ↔
      ∀ u ∈ ([x,y,z,x*y,x*z,y*z]:List ℕ), (2*u-1).Prime := by
  have xpos : 2≤x := by omega
  have npos : 1<n := by omega
  have zpos : 0<z := by omega
  have bounds (u : ℕ) (hu : u∈([x,y,z,x*y,x*z,y*z]:List ℕ)) : x≤u ∧ u≤z*z := by
    have zz : z≤z*z := Nat.le_mul_of_pos_right z zpos
    have le (a b : ℕ) (a1 : x≤a) (az : a≤z) (b1 : x≤b) (bz : b≤z) : x≤a*b ∧ a*b≤z*z :=
      ⟨a1.trans (Nat.le_mul_of_pos_right _ (by omega)),Nat.mul_le_mul az bz⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨le_rfl,(xy.trans yz).trans zz⟩
    · exact ⟨xy,yz.trans zz⟩
    · exact ⟨xy.trans yz,zz⟩
    · exact le _ _ le_rfl (xy.trans yz) xy yz
    · exact le _ _ le_rfl (xy.trans yz) (xy.trans yz) le_rfl
    · exact le _ _ xy yz (xy.trans yz) le_rfl
  constructor
  · intro h u hu
    obtain ⟨lb,ub⟩ := bounds u hu
    let a := 2*u-1
    have apos : 1<a := by dsimp [a]; omega
    by_contra bad
    have sq := Nat.minFac_sq_le_self (by omega : 0<a) bad
    have prime := Nat.minFac_prime (show a≠1 by omega)
    have cutoff : a.minFac ≤ n/2 := by
      have ab : a ≤ 2*(z*z) := by dsimp [a]; omega
      have sqz := Nat.mul_self_le_mul_self high
      by_contra! outside
      have big : n ≤ 2*a.minFac := by omega
      have sqn := Nat.mul_self_le_mul_self big
      nlinarith [sqz,sqn,show 0 < n*n by positivity]
    exact prime.ne_one (Nat.eq_one_of_dvd_coprimes (h u hu) (Nat.minFac_dvd a)
      (prime.dvd_primorial_iff.mpr cutoff))
  · intro primes u hu
    have p := primes u hu
    obtain ⟨lb,_⟩ := bounds u hu
    exact p.coprime_iff_not_dvd.mpr (fun d => by have := p.dvd_primorial_iff.mp d; omega)


/-- The balanced restriction cannot cover the whole assigned tail. The finite
certificate for n=3004 tests only the admissible y-interval for each x. -/
private def smallDivisors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67, 79, 89, 97, 103, 127, 139, 239, 349, 569, 643, 1063, 1097]

private def checkRow (x : ℕ) : Bool :=
  let lo := max x (3004-x-1051)
  (List.range ((3004-x)/2+1-lo)).all fun j =>
    let y := lo+j
    let z := 3004-x-y
    !([x,y,z,x*y,x*z,y*z].all fun u => decide ((2*u-1).Coprime smallDivisors.prod))

private theorem row_certificate :
    (List.range 100).all (fun i => checkRow (902+i)) = true := by decide +kernel

theorem empty_balanced_3004 {x y z : ℕ} (hs : x+y+z=3004) (xy : x≤y) (yz : y≤z)
    (low : 3*3004≤10*x) (high : 20*z≤7*3004) :
    ¬ (∀ u ∈ ([x,y,z,x*y,x*z,y*z]:List ℕ), (2*u-1).Prime) := by
  intro prime
  have row := List.all_eq_true.mp row_certificate (x-902) (List.mem_range.mpr (by omega))
  rw [show 902+(x-902)=x by omega] at row
  let lo := max x (3004-x-1051)
  have left : lo≤y := max_le xy (by omega)
  have cell := List.all_eq_true.mp row (y-lo) (List.mem_range.mpr (by dsimp [lo] at *; omega))
  change (!([x,lo+(y-lo),3004-x-(lo+(y-lo)),x*(lo+(y-lo)),x*(3004-x-(lo+(y-lo))),(lo+(y-lo))*(3004-x-(lo+(y-lo)))].all
    fun u => decide ((2*u-1).Coprime smallDivisors.prod))) = true at cell
  rw [show lo+(y-lo)=y by omega,show 3004-x-y=z by omega] at cell
  have divisors : smallDivisors.all (fun d => decide (0<d ∧ d≤1097)) = true := by decide +kernel
  have all : [x,y,z,x*y,x*z,y*z].all (fun u => decide ((2*u-1).Coprime smallDivisors.prod)) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    apply decide_eq_true
    apply Nat.coprime_list_prod_right_iff.mpr
    intro d hd
    obtain ⟨dp,cap⟩ := of_decide_eq_true (List.all_eq_true.mp divisors d hd)
    apply (prime u hu).coprime_iff_not_dvd.mpr
    intro dvd
    have sm := Nat.le_of_dvd dp dvd
    have xp : 1≤x := by omega
    have yp : 1≤y := by omega
    have zp : 1≤z := by omega
    have lb : x≤u := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact xy
      · exact xy.trans yz
      · exact Nat.le_mul_of_pos_right _ yp
      · exact Nat.le_mul_of_pos_right _ zp
      · exact xy.trans (Nat.le_mul_of_pos_right _ zp)
    omega
  simp [all] at cell

/-- An unrestricted representation at the same n. -/
theorem actual_3004 : 6+36+2962=3004 ∧
    ∀ u ∈ ([6,36,2962,6*36,6*2962,36*2962]:List ℕ), (2*u-1).Prime := by
  constructor
  · decide
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

#print axioms actual_3004
#print axioms empty_balanced_3004

#print axioms balanced_prime_test
#print axioms balanced_sieve

#print axioms quantitative_sieve

#print axioms full_grid

#print axioms normalized_product

#print axioms survivor_bound

#print axioms local_choice
#print axioms global_class
#print axioms rough_count
end SunSixLocal
