import Mathlib

/-!
# Progressions of prime-power obstructions to Feit–Thompson divisibility

Write G(b,n) = 1 + b + ... + b^(n-1). Stephens, Math. Comp. 25 (1971),
625, uses multiplicative order to constrain a common prime divisor of
G(q,p) and G(p,q). Here we construct many simultaneous obstructions,
of prescribed minimum multiplicity, inside any reduced progression.

Credit: @speech115. The small-prime obstruction uses Stephens' order
argument (see also the project's class-S proof by @sebastianbachmaier).
-/

namespace FeitThompsonProgressions

open Finset
def G (b n : ℕ) : ℕ := ∑ i ∈ range n, b ^ i

private lemma cast_G (b n m : ℕ) :
    (G b n : ZMod m) = ∑ i ∈ range n, (b : ZMod m) ^ i := by
  simp [G]

private lemma geom_congr {m a b : ℕ} (h : a ≡ b [MOD m]) (p : ℕ) :
    G a p ≡ G b p [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
  rw [cast_G,cast_G,h]

/-- An order-p unit modulo r^(e+1) yields a root of the p-th cyclotomic
polynomial there. If it reduced to 1 modulo r, its geometric sum would
be p modulo r, hence a unit upstairs, forcing the original unit to be 1. -/
theorem primePowerRoot {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p ∣ r - 1) (e : ℕ) :
    ∃ b : ℕ, b.Coprime (r^(e+1)) ∧ r^(e+1) ∣ G b p := by
  let m := r^(e+1)
  have hm : 0 < m := pow_pos hr.pos _
  let : NeZero m := ⟨hm.ne'⟩
  let : Fact p.Prime := ⟨hp⟩
  have hlt : p < r := by
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hpr).trans_lt (Nat.sub_lt hr.pos (by decide))
  have hj : p ∣ Fintype.card (ZMod m)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hr]
    exact dvd_mul_of_dvd_right hpr _
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card p hj
  let b := (u : ZMod m).val
  have hb : (b : ZMod m) = u.val := ZMod.natCast_zmod_val _
  have cop : b.Coprime m := ZMod.val_coe_unit_coprime u
  have notone : ¬ b ≡ 1 [MOD m] := by
    intro h
    have hu1 : u = 1 := Units.ext (by simpa [hb] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h)
    rw [hu1, orderOf_one] at hu
    exact hp.ne_one hu.symm
  have bpos : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    have h1 : m = 1 := by simpa [hb0] using cop
    have : r ≤ m := Nat.le_of_dvd hm (dvd_pow_self _ (by omega))
    have := hr.two_le
    omega
  have hpow : 1 ≡ b^p [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have h := congrArg (fun x : (ZMod m)ˣ => (x : ZMod m)) (pow_orderOf_eq_one u)
    simpa [hu, hb] using h.symm
  have hprod : m ∣ G b p * (b-1) := by
    rw [G, geom_sum_mul_of_one_le bpos p]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ bpos)).mp hpow
  have nd : ¬ r ∣ b - 1 := by
    intro h
    have eq1 := (Nat.modEq_iff_dvd' bpos).mpr h
    have hg : G b p ≡ p [MOD r] := by
      simpa [G] using (geom_congr eq1.symm p)
    have nr : ¬ r ∣ G b p := fun hd => (Nat.not_dvd_of_pos_of_lt hp.pos hlt) ((hg.dvd_iff dvd_rfl).mp hd)
    have hc : m.Coprime (G b p) := (hr.coprime_iff_not_dvd.mpr nr).pow_left _
    have hm1 : m ∣ b-1 := hc.dvd_of_dvd_mul_left hprod
    exact notone ((Nat.modEq_iff_dvd' bpos).mpr hm1).symm
  exact ⟨b,cop,((hr.coprime_iff_not_dvd.mpr nd).pow_left _).dvd_of_dvd_mul_right hprod⟩

/-- A prime strictly between the two prime bases cannot divide the
geometric sum with the larger exponent. -/
theorem misses {p r q : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) : ¬ r ∣ G p q := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact q.Prime := ⟨hq⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [cast_G] at hz
  have hpow : (p : ZMod r)^q = 1 := by
    have hg := geom_sum_mul (p : ZMod r) q
    rw [hz, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  have hne : (p : ZMod r) ≠ 1 := by
    intro e
    have e' : p ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using e)
    change p % r = 1 % r at e'
    rw [Nat.mod_eq_of_lt hpr, Nat.mod_eq_of_lt hr.one_lt] at e'
    exact hp.ne_one e'
  have h0 : (p : ZMod r) ≠ 0 := by
    intro h0
    simp [h0,hq.ne_zero] at hpow
  have horder := orderOf_eq_prime hpow hne
  have hd := ZMod.orderOf_dvd_card_sub_one h0
  rw [horder] at hd
  exact (Nat.not_dvd_of_pos_of_lt (by have := hr.two_le; omega) (by omega)) hd

/-- A reduced residue class of a positive modulus. -/
structure Progression where
  modulus : ℕ
  residue : ℕ
  positive : 0 < modulus
  coprime : residue.Coprime modulus

def Progression.Contains (A : Progression) (n : ℕ) : Prop :=
  n ≡ A.residue [MOD A.modulus]

/-- Impose one root condition without losing any previous conditions. -/
private theorem refineAt (A : Progression) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p ∣ r-1) (hg : A.modulus < r) (e : ℕ) :
    ∃ B : Progression, ∀ q, B.Contains q → A.Contains q ∧ r^(e+1) ∣ G q p := by
  obtain ⟨b,hb,root⟩ := primePowerRoot hp hr hpr e
  let t := r^(e+1)
  have ht : 0 < t := pow_pos hr.pos _
  have hc : A.modulus.Coprime t :=
    (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt A.positive hg)).symm.pow_right _
  let w := Nat.chineseRemainder hc A.residue b
  have hleft : w.val.Coprime A.modulus := w.property.1.gcd_eq.trans A.coprime
  have hright : w.val.Coprime t := w.property.2.gcd_eq.trans hb
  refine ⟨⟨A.modulus*t,w.val,Nat.mul_pos A.positive ht,hleft.mul_right hright⟩,?_⟩
  intro q hq
  change q ≡ w.val [MOD A.modulus*t] at hq
  have ha := (hq.of_dvd (dvd_mul_right A.modulus t)).trans w.property.1
  have hqr := (hq.of_dvd (dvd_mul_left t A.modulus)).trans w.property.2
  exact ⟨ha, ((geom_congr hqr p).dvd_iff (dvd_refl t)).mpr root⟩

/-- Inside every reduced progression is a reduced subprogression on which
arbitrarily many distinct, arbitrarily large prime powers simultaneously
divide G(q,p). The witnesses are fixed before q is chosen. -/
theorem progression (p : ℕ) (hp : p.Prime) (e k L : ℕ) (A : Progression) :
    ∃ (B : Progression) (S : Finset ℕ), S.card = k ∧
      (∀ r ∈ S, r.Prime ∧ max L p < r) ∧
      ∀ q, B.Contains q → A.Contains q ∧ ∀ r ∈ S, r^(e+1) ∣ G q p := by
  induction k generalizing L A with
  | zero => exact ⟨A,∅,rfl,by simp,fun _ h => ⟨h,by simp⟩⟩
  | succ k ih =>
    obtain ⟨r,hgt,hr,hres⟩ := Nat.forall_exists_prime_gt_and_modEq
      (max (max L p) A.modulus) hp.ne_zero (Nat.coprime_one_left p)
    have hL : max L p < r := lt_of_le_of_lt (le_max_left ..) hgt
    have hM : A.modulus < r := lt_of_le_of_lt (le_max_right ..) hgt
    have hd : p ∣ r-1 := (Nat.modEq_iff_dvd' hr.one_le).mp hres.symm
    obtain ⟨C,hC⟩ := refineAt A hp hr hd hM e
    obtain ⟨B,S,hcard,hprime,hB⟩ := ih r C
    have newr : r ∉ S := fun h => (not_lt_of_ge (le_max_left r p)) (hprime r h).2
    refine ⟨B,insert r S,by simp [newr,hcard],?_,?_⟩
    · intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · exact ⟨hr,hL⟩
      · exact ⟨(hprime s hs).1,hL.trans ((le_max_left r p).trans_lt (hprime s hs).2)⟩
    · intro q hq
      obtain ⟨hqC,hs⟩ := hB q hq
      obtain ⟨hqA,hdiv⟩ := hC q hqC
      refine ⟨hqA,?_⟩
      intro s h
      rcases mem_insert.mp h with rfl | h
      · exact hdiv
      · exact hs s h

/-- The witnesses persist for every sufficiently large prime in the
subprogression. Dirichlet also gives a prime in it above any specified bound. -/
theorem prime_obstructions (p : ℕ) (hp : p.Prime) (e k L : ℕ) (A : Progression) :
    ∃ (B : Progression) (S : Finset ℕ), S.card = k ∧
      (∀ r ∈ S, r.Prime ∧ max L p < r) ∧
      (∀ q, q.Prime → S.sup id < q → B.Contains q →
        A.Contains q ∧ ∀ r ∈ S,
          r^(e+1) ∣ (q^p-1)/(q-1) ∧ ¬ r ∣ (p^q-1)/(p-1)) ∧
      ∀ T : ℕ, ∃ q > T, q.Prime ∧ B.Contains q := by
  obtain ⟨B,S,hs,hr,hh⟩ := progression p hp e k L A
  refine ⟨B,S,hs,hr,?_,?_⟩
  · intro q hq hcut hB
    obtain ⟨hA,hdiv⟩ := hh q hB
    refine ⟨hA,?_⟩
    intro r hmem
    have hrq : r < q := (Finset.le_sup (f := id) hmem).trans_lt hcut
    have hpr : p < r := (le_max_right L p).trans_lt (hr r hmem).2
    simpa [G, Nat.geomSum_eq hp.two_le, Nat.geomSum_eq hq.two_le] using
      And.intro (hdiv r hmem) (misses hp (hr r hmem).1 hq hpr hrq)
  · exact fun T => Nat.forall_exists_prime_gt_and_modEq T B.positive.ne' B.coprime

/-- The nontrivial classes of H3 include q congruent to -1 modulo 4p
for every odd prime p. In that class the number and multiplicities of
obstructing primes are simultaneously unbounded. -/
theorem h3_instances (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (k e L T : ℕ) :
    ∃ q > T, q.Prime ∧ p < q ∧ q % p ≠ 1 ∧ q % 4 = 3 ∧
      ¬ (q^p-1)/(q-1) ∣ (p^q-1)/(p-1) ∧
      ∃ S : Finset ℕ, S.card = k+1 ∧ ∀ r ∈ S,
        r.Prime ∧ L < r ∧ r^(e+1) ∣ (q^p-1)/(q-1) ∧ ¬ r ∣ (p^q-1)/(p-1) := by
  let A : Progression := ⟨4*p,4*p-1,by omega,
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)⟩
  obtain ⟨B,S,hcard,hr,hB,inf⟩ := prime_obstructions p hp e (k+1) L A
  obtain ⟨q,hqgt,hq,hqB⟩ := inf (max (max T p) (S.sup id))
  obtain ⟨hA,hdiv⟩ := hB q hq ((le_max_right ..).trans_lt hqgt) hqB
  change q ≡ 4*p-1 [MOD 4*p] at hA
  have hmodp := hA.of_dvd (dvd_mul_left p 4)
  have hmod4 := hA.of_dvd (dvd_mul_right 4 p)
  have hpmod : q % p = p-1 := by
    change q % p = (4*p-1) % p at hmodp
    rw [show 4*p-1 = p-1 + 3*p by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (show p-1 < p by omega)] at hmodp
    exact hmodp
  have h4 : q % 4 = 3 := by
    change q % 4 = (4*p-1) % 4 at hmod4
    rw [show 4*p-1 = 3+(p-1)*4 by omega, Nat.add_mul_mod_self_right] at hmod4
    exact hmod4
  obtain ⟨r,hrS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have fails : ¬ (q^p-1)/(q-1) ∣ (p^q-1)/(p-1) := by
    intro h
    exact (hdiv r hrS).2 (((dvd_pow_self r (by omega : e+1 ≠ 0)).trans (hdiv r hrS).1).trans h)
  exact ⟨q,by grind,hq,by grind,by omega,h4,fails,S,hcard,fun s hs =>
    ⟨(hr s hs).1,(le_max_left L p).trans_lt (hr s hs).2,hdiv s hs⟩⟩

/-- A small H3 instance with two simultaneous square divisors. -/
theorem example_14387 :
    Nat.Prime 14387 ∧ 7^2 * 13^2 ∣ (14387^3-1)/(14387-1 : ℕ) ∧
    ¬ 7 ∣ (3^14387-1)/(3-1 : ℕ) ∧ ¬ 13 ∣ (3^14387-1)/(3-1 : ℕ) := by
  have hq : Nat.Prime 14387 := by norm_num
  refine ⟨hq,⟨24997,by norm_num⟩,?_,?_⟩
  · rw [← Nat.geomSum_eq (by decide : 2 ≤ 3)]
    exact (misses Nat.prime_three (by decide : Nat.Prime 7) hq (by decide) (by decide))
  · rw [← Nat.geomSum_eq (by decide : 2 ≤ 3)]
    exact (misses Nat.prime_three (by decide : Nat.Prime 13) hq (by decide) (by decide))

#print axioms example_14387
#print axioms primePowerRoot
#print axioms progression
#print axioms prime_obstructions
#print axioms h3_instances
end FeitThompsonProgressions
