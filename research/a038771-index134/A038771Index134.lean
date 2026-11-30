import FormalConjectures.OEIS.«38771»
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A038771 at index 134

The exact least offset is 625357 = 773 · 809. PARI generated the certificate
for the 316-digit prime sum. The 45 elliptic-curve steps and the terminal
Pocklington proof below replay in the kernel. A base-2 Fermat witness
excludes each of the 18 smaller candidate offsets.

Credit: speech115 for the extension, using the A038771 H4 proof and the
project reductions named below. The curve and Pocklington verifiers retain
their original attributions.

Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

/- The Pocklington verifier is adapted from LostBee’s Apache-2.0 proof of sibling H1 (PR 44922).
For each index from 121 to 133, the certificate verifies a prime of the form
primorial plus a composite offset below the cube of the next prime. -/
namespace PfA38771

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PfA38771


namespace A038771Index134
open Finset
/- The two cube-bound lemmas are from open-math-agents reduction
OeisA38771.conjecture2.R1.H1.R1. The prime-index check adapts the H4 proof
by extending the table methodology credited to LostBee (PR 44922). -/
theorem semiprime_below_cube {m p : ℕ} (hm : 1 < m) (composite : ¬m.Prime)
    (lower : p ≤ m.minFac) (upper : m < p ^ 3) : m.IsSemiprime := by
  have prime := Nat.minFac_prime (by omega : m ≠ 1)
  obtain ⟨d, eq⟩ := Nat.minFac_dvd m
  have positive : 0 < d := by
    by_contra! bad
    have zero : d = 0 := by omega
    rw [zero, Nat.mul_zero] at eq
    omega
  have nonunit : d ≠ 1 := by
    intro hd
    have same : m = m.minFac := by simpa only [hd, Nat.mul_one] using eq
    exact composite (same.symm ▸ prime)
  have dprime : d.Prime := by
    by_contra bad
    have dq := Nat.minFac_prime nonunit
    have divides : d ∣ m := ⟨m.minFac, eq.trans (Nat.mul_comm _ _)⟩
    have factor := Nat.minFac_le_of_dvd dq.two_le ((Nat.minFac_dvd d).trans divides)
    have square := Nat.minFac_sq_le_self positive bad
    have product : p * p^2 ≤ m.minFac * d :=
      Nat.mul_le_mul lower ((Nat.pow_le_pow_left (lower.trans factor) 2).trans square)
    have cubed : p^3 ≤ m := by
      calc
        p^3 = p * p^2 := by ring
        _ ≤ m.minFac * d := product
        _ = m := eq.symm
    exact (not_lt_of_ge cubed) upper
  exact eq.symm ▸ prime.mul_isAlmostPrime_two dprime

theorem of_upper_witness {n c : ℕ} (large : 1 < c) (composite : ¬c.Prime)
    (primeSum : ((∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) + c).Prime)
    (small : c < (Nat.nth Nat.Prime n)^3) : (OeisA38771.a n).IsSemiprime := by
  let S : Set ℕ := {b | (1 < b ∧ ¬b.Prime) ∧ ((∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) + b).Prime}
  have member : c∈S := ⟨⟨large,composite⟩,primeSum⟩
  have least := Nat.sInf_mem (show S.Nonempty from ⟨c,member⟩)
  change (1 < sInf S ∧ ¬(sInf S).Prime) ∧ ((∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) + sInf S).Prime at least
  change (sInf S).IsSemiprime
  have cap : sInf S < (Nat.nth Nat.Prime n)^3 := lt_of_le_of_lt (Nat.sInf_le member) small
  apply semiprime_below_cube least.1.1 least.1.2 _ cap
  have size := least.1.1
  have fac := Nat.minFac_prime (by omega : sInf S ≠ 1)
  by_contra! early
  have count := (Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr early
  rw [Nat.count_succ, if_pos fac] at count
  have divprod : (sInf S).minFac ∣ (∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) := by
    conv_lhs => rw [← Nat.nth_count fac]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  have divisor := dvd_add divprod (Nat.minFac_dvd (sInf S))
  have equal := (Nat.prime_dvd_prime_iff_eq fac least.2).mp divisor
  have le := Nat.minFac_le (show 0 < sInf S by omega)
  have pos : 0 < (∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) :=
    Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  omega


/- The following prime index lemmas extend the H4 tables by one prime. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]
def CT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 96, 96, 96, 96, 96, 96, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 104, 104, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 112, 112, 112, 112, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 116, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 120, 120, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 128, 128, 128, 128, 128, 128, 129, 129, 129, 129, 129, 129, 130, 130, 130, 130, 130, 130, 131, 131, 131, 131, 132, 132, 132, 132, 132, 132, 132, 132, 133, 133, 133, 133, 133, 133, 134, 134, 134, 134]
-- Small primes by trial division (used only below 761)

def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

-- Counting primes below 761 against the table CT

/-- Consecutive entries of a count table differ by the primality of their index. -/
def ctOK : List ℕ → ℕ → Bool
  | a :: b :: rest, m => Nat.beq b (a + cond (isPrimeB m) 1 0) && ctOK (b :: rest) (m + 1)
  | _, _ => true

theorem ctOK_spec : ∀ (l : List ℕ) (m i : ℕ), ctOK l m = true → i + 1 < l.length →
    l.getD (i + 1) 0 = l.getD i 0 + cond (isPrimeB (m + i)) 1 0
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, m, i, hc, hi => by
    simp only [ctOK, Bool.and_eq_true, Nat.beq_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := ctOK_spec (b :: rest) (m + 1) i hc.2 (by simp at hi ⊢; omega)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 762 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 761) : Nat.count Nat.Prime m = CT.getD m 0 := by
  obtain ⟨hc, hl, h0⟩ := ct_ok
  induction m with
  | zero => rw [Nat.count_zero]; exact h0.symm
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), ctOK_spec CT 0 m hc (by omega), zero_add]
    congr 1
    cases hb : isPrimeB m
    · have : ¬ m.Prime := fun hp => by rw [(isPrimeB_iff m).mpr hp] at hb; exact absurd hb (by decide)
      simp [this]
    · simp [(isPrimeB_iff m).mp hb]

noncomputable def pB : Bool :=
  (List.range 135).all (fun j =>
    isPrimeB (P.getD j 0) && Nat.beq (CT.getD (P.getD j 0) 0) j && Nat.ble (P.getD j 0) 761)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem pB_ok : pB = true := by decide +kernel

theorem nth_P (j : ℕ) (hj : j < 135) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := pB_ok
  simp only [pB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hc⟩, hle⟩ := h j hj
  have hc' : Nat.count Nat.Prime (P.getD j 0) = j := by rw [count_CT _ hle]; exact hc
  conv_lhs => rw [← hc']
  exact Nat.nth_count ((isPrimeB_iff _).mp hp)

/-- The primorial `p_0 ⋯ p_(n-1)`, computed from the table. -/
def Qf (n : ℕ) : ℕ := ∏ j ∈ range n, P.getD j 0

theorem prod_nth (n : ℕ) (hn : n ≤ 134) : ∏ j ∈ range n, Nat.nth Nat.Prime j = Qf n :=
  Finset.prod_congr rfl fun j hj => nth_P j (by simp at hj; omega)

/-- The same primorial as a running product over the list `P` (cheap for the kernel). -/
def Ql : List ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | [], _ + 1, acc => acc
  | p :: l, k + 1, acc => Ql l k (acc * p)

theorem Ql_eq (l : List ℕ) (k acc : ℕ) (hk : k ≤ l.length) :
    Ql l k acc = acc * ∏ j ∈ range k, l.getD j 0 := by
  induction l generalizing k acc with
  | nil =>
    cases k with
    | zero => simp [Ql]
    | succ k => simp at hk
  | cons p l ih =>
    cases k with
    | zero => simp [Ql]
    | succ k =>
      rw [Ql, ih k _ (by simp at hk; omega), Finset.prod_range_succ']
      simp [mul_comm, mul_left_comm, mul_assoc]

theorem Qf_eq (n : ℕ) (hn : n ≤ 135) : Qf n = Ql P n 1 := by
  rw [Ql_eq P n 1 (by rw [show P.length = 135 by rfl]; exact hn), one_mul, Qf]



set_option maxRecDepth 16384
set_option maxHeartbeats 0
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_21841 : Nat.Prime 21841 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_248141 : Nat.Prime 248141 :=
  PfA38771.pock_of 248141 1 3 18 [(2, 2), (5, 1), (19, 1), (653, 1)] ⟨prime_2, prime_5, prime_19, prime_653, trivial⟩ (by decide +kernel)
private theorem prime_41200160910763 : Nat.Prime 41200160910763 :=
  PfA38771.pock_of 41200160910763 1 3 46 [(2, 1), (3, 1), (7, 1), (181, 1), (21841, 1), (248141, 1)] ⟨prime_2, prime_3, prime_7, prime_181, prime_21841, prime_248141, trivial⟩ (by decide +kernel)
private theorem cert_44 : Nat.Prime 0x1a3dd63225fe909b145751 :=
  Hex.ECPP.compact_sound _ 0x0 0x65e208d06bf10270511d9 0x1734f192aa28ae38e31c13 0x2578a8f4adab prime_41200160910763 (by decide +kernel)
private theorem cert_43 : Nat.Prime 0x16cd7d83cfa2053d985d5be90509 :=
  Hex.ECPP.compact_sound _ 0x0 0x12ef3d8dc9392d8df243ad38bf64 0x6c87926608fbb33c087ae198f8d 0x1a3dd63225fe909b145751 cert_44 (by decide +kernel)
private theorem cert_42 : Nat.Prime 0x1f8d94d0934443be6fd31a4b56dec75d4475eb :=
  Hex.ECPP.compact_sound _ 0x0 0x1657d0df98e16a7da87610809db60d18fcbc16 0x12feaf1c0589d299dae0392052a5094b33d650 0x16cd7d83cfa2053d985d5be90509 cert_43 (by decide +kernel)
private theorem cert_41 : Nat.Prime 0xc8c7ebf339196312cd92e68ff99c1a956f4757af :=
  Hex.ECPP.compact_sound _ 0x0 0x484cb7374818aa9a6b6609c865880cb829e6c5e 0x45d316f223dad5cda15b8e4d88b55dac9e99c7ea 0x1f8d94d0934443be6fd31a4b56dec75d4475eb cert_42 (by decide +kernel)
private theorem cert_40 : Nat.Prime 0x1310de1303caf5d9f160bb88c1bfa635c2dc9617badd9e11d9 :=
  Hex.ECPP.compact_sound _ 0x0 0x7e20b5aef5371b49e0946b33405951a2b7e0e45c3f0b3d81d 0x4eaf29180338ce94dba0d4f788b9d5e7ef24a96e478a1991f 0xc8c7ebf339196312cd92e68ff99c1a956f4757af cert_41 (by decide +kernel)
private theorem cert_39 : Nat.Prime 0x4f9e2524c81714a890f8ab6bb8c1c4f30f9727bf3cd856df2cfa7bd84c13e8ef :=
  Hex.ECPP.compact_sound _ 0x0 0x13ff8cd5733fefe19e33096985a09c79a1b50a20cdba09d0cdedbdbbd28bf4c9 0x1c10d5eb64d7d246a67e2ba96198f29aa337812c0846ebe43878f71503412590 0x1310de1303caf5d9f160bb88c1bfa635c2dc9617badd9e11d9 cert_40 (by decide +kernel)
private theorem cert_38 : Nat.Prime 0x51c7d86d06c01eb43b3746da155adb7bd70752dcd491b81cb2970159a458cbcaac0c89 :=
  Hex.ECPP.compact_sound _ 0x51c7d86d06c01eb43b3746da155adb7bd70752dcd491b81cb2970159a456a7f94c0c89 0x10eca9f9ead1562a1e5b94708e354dc85d287a67a748ef5ba36b2c483f716dff942c96 0x367c826b82de05d5668960ac4ee8c995bc4e724ccac74a049baca01cce83081bef647f 0x4f9e2524c81714a890f8ab6bb8c1c4f30f9727bf3cd856df2cfa7bd84c13e8ef cert_39 (by decide +kernel)
private theorem cert_37 : Nat.Prime 0x5e3f1a64f836f69c2de52704f9db7b904ae4c339bf8c030206c09398ed31ac12e658e39ad3b5ff1 :=
  Hex.ECPP.compact_sound _ 0x3cdf32a5799cc322661ed6a9eec21c9bddea98d1183de30f1985a8fe0b049906c70d17ac9da9f5a 0x57cdfb61bbfe2a464a25c47c7221840c82f4e4589d268a4d0c8766376e8d9b0b04afe63f0226cda 0x4d69f6ba4347f195d006e6c86ae2f6edd5b036bfc4cb5c21332e71a2f2fde660152d1e314f86186 0x51c7d86d06c01eb43b3746da155adb7bd70752dcd491b81cb2970159a458cbcaac0c89 cert_38 (by decide +kernel)
private theorem cert_36 : Nat.Prime 0x34a53fbe66a6b3c13da300cbc7919a0599d5c90d1621258eef9a94250a5f5537146a6f5c3a610dd1d :=
  Hex.ECPP.compact_sound _ 0x2570798d30b067eb7cfb1ea08101219995a7b85efe513298e5018b32acf536360c4d008253ca90603 0x240e7dc2a7df3195bcaeecc92b113705e3b3bd549f546911e0ddd91623bbce0133677a4de878201cb 0x102b177ec29f9d406bd84d6db88b43f47dc0879cc881226e4aa6b26c9a26560c82b910334ff05cb9f 0x5e3f1a64f836f69c2de52704f9db7b904ae4c339bf8c030206c09398ed31ac12e658e39ad3b5ff1 cert_37 (by decide +kernel)
private theorem cert_35 : Nat.Prime 0xfd15c096249eb8f8a37d129da35f36fd98efbb4b878e974c4fe2ce6bc05e8671faf4e6a5f138da2a14651 :=
  Hex.ECPP.compact_sound _ 0xeeecf17f18bd2a4daaa415f96f8a17957b183003cf3bca9414d09e6879ac9f5b99bc45710b8453173bfa 0x5184c60284cd925d68a8747a9bbff9d57ba3df7331d549b3d630c838944e3f9f95131b817a5d9d0734cc4 0x71625c9726dcc7fd45520573ff39bc94210616a2beff0e241de7b3ee116a5666329f8d36efdfabbf511f8 0x34a53fbe66a6b3c13da300cbc7919a0599d5c90d1621258eef9a94250a5f5537146a6f5c3a610dd1d cert_36 (by decide +kernel)
private theorem cert_34 : Nat.Prime 0x3c711cdae6b5f1a68ef319bfec17ebb69b5cb9e3a76052fd92915359b15821c0a63127ba61538e4b5ed151fbd0e2d0501 :=
  Hex.ECPP.compact_sound _ 0x29917d52add2c11080efb06e0e3d0be4c757ef7b0e1a6834d834de66a52cb80bbe57e89011aaf80fe12c9caf4d10e3809 0x38e6d3a817bb8349bd62b02d822f454124c378fd252bfaf711c8c3d56471a69504e583c8a291dc547854dfd55d44d5280 0x353361ea6c3835e496d30510ce4f8b33574ce481efdf3409450ecf3b452fd2c5eec5da9ffd9cefe8b96bbbadd863aeb90 0xfd15c096249eb8f8a37d129da35f36fd98efbb4b878e974c4fe2ce6bc05e8671faf4e6a5f138da2a14651 cert_35 (by decide +kernel)
private theorem cert_33 : Nat.Prime 0x2f169006b08e39e60654d784f969d285822d6b4ca1be12a5af52dce78b35db7e7ebfa191948176a59d7119bd4575fe31ee42cb :=
  Hex.ECPP.compact_sound _ 0x1c84fe3dca4bca1d366c3b5e4f993d11b49010ce98b970024552cdb9b1d5c60d82486ddb63d777f85f9210b5ed2288136c33e0 0x1b8041f4db219f7c2eb9598fe0b136c314c2f2b48c3c03cf190fc8cd4d4057bbfbaeba93e42c585d6fd5511fb4c3dbf4608756 0xbd7f88906733e991f731e7b0ce03da2602039cee3759a6509c0c91124ecfd9393c6b5383002c5b4b670b7055b2eb11ac7a37a 0x3c711cdae6b5f1a68ef319bfec17ebb69b5cb9e3a76052fd92915359b15821c0a63127ba61538e4b5ed151fbd0e2d0501 cert_34 (by decide +kernel)
private theorem cert_32 : Nat.Prime 0x48d6e6ca591c018fd1cb3d61b1cfb1a6855e41fa8a3204d84b331ca6280ff0a14fae64d6d3abae7bb45ffdb98f6c718708ad693f :=
  Hex.ECPP.compact_sound _ 0x14fda1cae4db49d404fca2c0a148bfe55a454b9e8a1f6826c35d95efdef320e7e64e6d33834f93ef178a5c7dc572bb6cf0681b0f 0x29d321e5ec383ce8ed4e2c929689cfe2c4d211109a29bf7a6363c181bedadbc0b8d2c9ce46b702d1fc484e4bcd9de9506ae411b4 0x399411f142412f9b7983ea499bedd3d6eb204678496378f0e13ee07026718b5627276ab656edc170c206157969765af793124899 0x2f169006b08e39e60654d784f969d285822d6b4ca1be12a5af52dce78b35db7e7ebfa191948176a59d7119bd4575fe31ee42cb cert_33 (by decide +kernel)
private theorem cert_31 : Nat.Prime 0xb0ee996ef1860d7bf51deedba206ee9c23eb1308fa31b0e53bc3c002637f2cd1ce9633819f7f998e2ffdbffe73e84f79a65c7f35b6cbb1d :=
  Hex.ECPP.compact_sound _ 0xa4d75062bf37a3a0e4d67a3c41eaacdc6404f64fab33d9c0d2ad19cfc5b575602c71c9cd1e55158855313e2fa34f858eaae6c77d09198dd 0x10d2a7d0f568b6456291b073ccbea63b44bdbfec1669dbee58117759996bd11fb5f303e51d66cb805694016557187d577697c3295840198 0x8a9a77ee9d2136cfbf8dfcec27235a340e09a707f7ce0eeb928110d5609ed127d1659e1147b69b77dc4fcfdcb375210b6f6847e026ea5a2 0x48d6e6ca591c018fd1cb3d61b1cfb1a6855e41fa8a3204d84b331ca6280ff0a14fae64d6d3abae7bb45ffdb98f6c718708ad693f cert_32 (by decide +kernel)
private theorem cert_30 : Nat.Prime 0x30a5986111f68552f498e4147c0ab64fff0b39dd219a702385b00923e37eff68b850e5ba314a24efa1a7728adf9bda953af7dfd098ca4be94d076b1a29637 :=
  Hex.ECPP.compact_sound _ 0x30a5986111f68552f498e4147c0ab64fff0b39dd219a702385b00923e37eff68b850e5ba314a24efa1a7728adf9bda953af7dfd098ca4be94ce52e0429637 0x4e3460d2847e53cf204dffa26813bb69cbee586d40491fbab9fc6cb8e30238d8b08d378a40d56c1fb817ba2892f203d3cf087f4e6a32634f79381b84c04 0x214e7c940b611bfcd84ce3fb371447effbf1cf0b42c62238c92b896df3e6ac3ce84c63b60a38e6b7c37cd3a1c118928c23b1f76c57a51407175a77437e830 0xb0ee996ef1860d7bf51deedba206ee9c23eb1308fa31b0e53bc3c002637f2cd1ce9633819f7f998e2ffdbffe73e84f79a65c7f35b6cbb1d cert_31 (by decide +kernel)
private theorem cert_29 : Nat.Prime 0x203c9d9eac8d31f699811275f35ca8071ff33ac944f6b8f247b2538bef7d23289320882aa05c54fb353ae0308adb0bbb06fe1dd36633e5a4a11ca87f2b81b38871487 :=
  Hex.ECPP.compact_sound _ 0x203c9d9eac8d31f699811275f35ca8071ff33ac944f6b8f247b2538bef7d23289320882aa05c54fb353ae0308adb0bbb06fe1dd0e90511e66f306ed808c5bfb871487 0xda791c5f8b084d8f41d5e57f90eefe2122c3f6415eceb72185682e5769533957e035755154cae1ee52532d9398166490137965a9cb04d02a7136f0c0abf92029a512 0x123e652b8db50fe1a36a1341ce7f1d4a80178f552add128a3c841086de548b46c84b7533ab34a952569f63bfe8dacf401f56e22ea3a6b42116bbcaa639dc482e47d4b 0x30a5986111f68552f498e4147c0ab64fff0b39dd219a702385b00923e37eff68b850e5ba314a24efa1a7728adf9bda953af7dfd098ca4be94d076b1a29637 cert_30 (by decide +kernel)
private theorem cert_28 : Nat.Prime 0x437977256924e062de82fe9911c054a6b868f99df9bdbe33b59206a5e468100b51c1778c4905b8395cf5e07af20226b21c2463838a9187b3a952463018aaef6eccf27e6d7d5 :=
  Hex.ECPP.compact_sound _ 0x1b3e8a82900298b5f548275a7e527f8d73ed088de0dcc2a927903dbb05b3aa36f038010723c53ca4e997287ae205b360b9899f6e9249e3092b453f21e0252a213b281cb98c7 0x24a9df8e0bbce505ff107999579b9ada9ba1f2382064612ffc9ce585585f1c708643cccc8e668fb0b742a228a1de789dfddc97b880f989edce782953ffae83e16c3b5c06178 0x27be1f59b8adf283352b6e4e9a40d2b09913e5fc9597c5ad4f7bb8e00f39cf16d8a9e2297f382ea954e6891867d72da70f01682750c9846feaa26ddf9c8c6489c1d51f1d15d 0x203c9d9eac8d31f699811275f35ca8071ff33ac944f6b8f247b2538bef7d23289320882aa05c54fb353ae0308adb0bbb06fe1dd36633e5a4a11ca87f2b81b38871487 cert_29 (by decide +kernel)
private theorem cert_27 : Nat.Prime 0x46708da1ce03bf3f36ca40494bc8085f0c0396962af754cf7b4cb170aeb1a2bfd119381a8b168b9b84c5215b9881cd1d8582c66379cc295096e4a6e8a4cb85fa5818251394e889 :=
  Hex.ECPP.compact_sound _ 0x10e11bbc17013d2a6d49ac288ca9890f5112595faff3887755c254a8c35b3f69120dd7575dcb71cad160f714ed9e67ea00486de4ce0d87a2675ddaea0f669c14f4cce4da1f989c 0x2f9f5f40b3b72243d6e542148f2ebd81c9feb5012fb2f19bd181b4e19cb03d17c217402d74ab2384db32c33c21619fcda575a6c6626a674505f56a96e85c9da57eebcf10c5d272 0x3aa31240921c9532859dd6907113be4e45732c1a6a88746ee56c71a4581a4c02234fe5f6d33b4c6530552a8bd703604d9079b7717314e1bd045ad6b1160b9307c2a5481b9f8a8e 0x437977256924e062de82fe9911c054a6b868f99df9bdbe33b59206a5e468100b51c1778c4905b8395cf5e07af20226b21c2463838a9187b3a952463018aaef6eccf27e6d7d5 cert_28 (by decide +kernel)
private theorem cert_26 : Nat.Prime 0x2b20fca8f597f97419f99140dcb434b7a586afaed7844e0b963b04fde9b7337164fc7a62db32fa7817bda4da17a445d833d6825de6c5be101de1c0c4f2e4d434b8cbf504db1cf96fa0d :=
  Hex.ECPP.compact_sound _ 0x1f30ec7eff15fd95b54363001547ec7127fbd364b83d6fc47b81c4dd7808e5b3a20a4fc9ae311b7e6613bd54417ca77b0ccac7d9127a0c92ff04e65b6ee083936e60be07864f4a26be3 0x1cc84c97de91e44788838cc974921e2cd76e1c2c1f9e4f153d0f94329bc48b1ad66456b8f7e1ec857db34e286dec243b7459b20e6012d5e3c877dfb7f3e7a647edf55fcb02d380e8892 0x1b43e4630d0f6013b1b7eecf509d53244420c69970c19cbdf1509b53ca1192d3b650d0ee208a97e7358772f768bf8aabc5b5a258c4545d05ecfabb415478c02950b362d009402e70b5d 0x46708da1ce03bf3f36ca40494bc8085f0c0396962af754cf7b4cb170aeb1a2bfd119381a8b168b9b84c5215b9881cd1d8582c66379cc295096e4a6e8a4cb85fa5818251394e889 cert_27 (by decide +kernel)
private theorem cert_25 : Nat.Prime 0x8e1e2d5bb5faa1e1377ccabf232e0dbef0ce235d2abd25358594f3314c1a1ecd148ce02e43affeb53037d6118c101760226077591a6089586272b43895211f051fbb0e51b6d5212cdf73dba2f :=
  Hex.ECPP.compact_sound _ 0x81118769e4f54b7cd44ad357e591a45893ce574cc32ec480fed078dbf9c8d1c50428e2394e3c04d670a5c1e8a3103da5cf4c08ff5d793729586344c92cb95566f75cfe439eec93e90b9998d24 0x825e9d6c4a384228c98823fb22d39f98ce1abf1b3c13fb600aeb47f2883293bbdb0ebcf3717179d612a3fd4ed4ba703061cf4c759509e461bc9d12a11827d6b39da3350633c58acb4bb0858b7 0x380aace6899ba9f6d6bd05ec0251ed0b01f2bae232ff2251b1c65d736d68261fcab1cadccdd608ff29d960e74a4779924cf8c77f7c2a0410787997b7f8611898ea8d0d74e07d16a77cfc153ec 0x2b20fca8f597f97419f99140dcb434b7a586afaed7844e0b963b04fde9b7337164fc7a62db32fa7817bda4da17a445d833d6825de6c5be101de1c0c4f2e4d434b8cbf504db1cf96fa0d cert_26 (by decide +kernel)
private theorem cert_24 : Nat.Prime 0xb5ac137b7c60a36f262e462cd5b89f12555382b4d8e249d0ab02a7e0c48863dfa88515932406ba124c20094e0a123ca532486f1fe5c306813a7a08970d933c133a101e3bb0490157588e31a1403f :=
  Hex.ECPP.compact_sound _ 0xb5ac137b7c60a36f262e462cd5b89f12555382b4d8e249d0ab02a7e0c48863dfa88515932406ba124c20094e0a123ca532486f1fe5c306813a7a08970d933c133a101e3bb0490157566a6041403f 0x438c1ae07e527f23b545f1207c0c81ccf40b277421d3d49791b1eb3b396ef7807436ac95db5c809612dd11eb4f0cb4a02aedd7b966519d7e439b184f9d2907490c45c0af5e4702f3065d8ea4a749 0x61a5606e25117a8714b99ea97597edba61af57f60dadaf8ae64dddf0eca70f5bc287796df053b03dde1c7bc195c316f20419417c78b99980348daf7a8ebc199eee1eca7905485f4c406c5b0b2ed0 0x8e1e2d5bb5faa1e1377ccabf232e0dbef0ce235d2abd25358594f3314c1a1ecd148ce02e43affeb53037d6118c101760226077591a6089586272b43895211f051fbb0e51b6d5212cdf73dba2f cert_25 (by decide +kernel)
private theorem cert_23 : Nat.Prime 0x1e83e745bde43b73ab69c5c987e602b8145506f4606e02660cb97232c102e8c6914e5a9fb70d2136490b28947b8c5d8ec714a2130deb7db224d36a7b67ed71f237c4d77f1956d65805ff57c94d81a1 :=
  Hex.ECPP.compact_sound _ 0x1e83e745bde43b73ab69c5c987e602b8145506f4606e02660cb97232c102e8c6914e5a9fb70d2136490b28947b8c5d8ec714a2130deb7db224d36a7b67ed71f237c4d77f1956d6376f3cfbea4d81a1 0x101d4051ca0523bccaf44953d5618db691150411703e315cdb3a4420e332833d37d73dc54a96f664db331b6834cc8659c6fe9e5567c544d2d19e45646e1793ce421f6d3e049d6b768f7f0a33e14489 0xcf75464dcf8b8e0ae9b3d50a2637d0daf7188dbd2e603fc8e301655106e6e5048dffc8d3dfd50648c9de14276dec3c14c44a0f3542bd5f98249d31fbf99a99762876a6baf5151eb8a8a576cca21f6 0xb5ac137b7c60a36f262e462cd5b89f12555382b4d8e249d0ab02a7e0c48863dfa88515932406ba124c20094e0a123ca532486f1fe5c306813a7a08970d933c133a101e3bb0490157588e31a1403f cert_24 (by decide +kernel)
private theorem cert_22 : Nat.Prime 0x619ead392e8201647f6b06383e1c03d0cb23259883ffccf26052bc60774e039342556d8f11c223b02d34db1c0bf1e0d45181abb88f47ca442c5bcafc91e7e0847843bd93e4be65abcaf4f95c531178a3e3 :=
  Hex.ECPP.compact_sound _ 0x0 0x259ba77f4e8b32cd4d18122143c8a5cb02df461a9f330f2c80fe319a170d6e5e7cdc1de150553a7f2b70f29a24400e29bd35dccfc93098a30389088ccabfbd205f314b206c80173c1adbb1743a0a9334fc 0x5646c8f47c558fc06296d0ed5dea93d4a40c45c6761647b959410c89e7531e957db67b6f82ffea5fb82dc653e55a3545123dbba8c57d6c00dc4e5ba2ea99e54dab3cd013f1928bb03f244ecad7b07f003d 0x1e83e745bde43b73ab69c5c987e602b8145506f4606e02660cb97232c102e8c6914e5a9fb70d2136490b28947b8c5d8ec714a2130deb7db224d36a7b67ed71f237c4d77f1956d65805ff57c94d81a1 cert_23 (by decide +kernel)
private theorem cert_21 : Nat.Prime 0x45d257f1780da832fb4a7250d61c5592a46ac171d7d9437c1378ed101714e27aa15fcdfe6639953a90378f0b89a7d8ed36c4b8a8f64b3d8421310dd05b70af84a723b4952662322ece43601ae61d7cc8dfc28af :=
  Hex.ECPP.compact_sound _ 0x45d257f1780da832fb4a7250d61c5592a46ac171d7d9437c1378ed101714e27aa15fcdfe6639953a90378f0b89a7d8ed36c4b8a8f64b3d8421310dd05b70af84a723b4952662322ece43601ae61d7cc8ae7c50c 0x8450de8e8e10ba8793e60de09791783891dc1265796c75f83987d1f4997adecce1b224154a1089bc442e770e2096c539bf4c032bd19b48396f4037e93188200257da44d398c14848a129bf6c60b53ce161426e 0x33870247853d86d97851054babc7b5f5b921a3cd599a032a9b7c351fd91502e3bc66490a1472ec295f8f18b762a204d0db067d6d10276ddc5a907ca70ed6a19b187402936e31b34f3b27e5459538b4c41ef1efe 0x619ead392e8201647f6b06383e1c03d0cb23259883ffccf26052bc60774e039342556d8f11c223b02d34db1c0bf1e0d45181abb88f47ca442c5bcafc91e7e0847843bd93e4be65abcaf4f95c531178a3e3 cert_22 (by decide +kernel)
private theorem cert_20 : Nat.Prime 0x244647b0735f18627c8dad63ff3cb8752f6b76802523e00f761dd3295bfdd9a9b5d6c6052b1bea876ced0d4928488bfb7f7e2d227853c9d178ea382b19a387511128f74ca24db05875da23e352969cd8a19f9cb6f :=
  Hex.ECPP.compact_sound _ 0x0 0x22e108d37a79276f8d250a5399a92d1b46f852a032d8c8a69dad73c42dfeb85eedcf60ac636154472738a27b7e513378d44bc825fdd0708cbef943796ec387ec2e1562d80e3c9dbd7117e7fcd2e6f2d1fd719a757 0x1ca7a93233d6c68cf359eaffed649c692164ac6611848f510ae93f00b7202ef221dcc3d217aa6dd978dce55034342af602857c415c77450f2af36c5f44f30c5687329a7dc1b942699c19b6dc9f42b37a8a2fdcd20 0x45d257f1780da832fb4a7250d61c5592a46ac171d7d9437c1378ed101714e27aa15fcdfe6639953a90378f0b89a7d8ed36c4b8a8f64b3d8421310dd05b70af84a723b4952662322ece43601ae61d7cc8dfc28af cert_21 (by decide +kernel)
private theorem cert_19 : Nat.Prime 0x614e6fafede7dc8936a5cb9a012d29bdc76958a36d40dd7b71a4aed00f06b2b8adaaa675debd154e71db5f45d6d201c6e1fb35c076740995576e860b921afd8a8abdd4391ee6bb86642857dd3665b9df8fb33e02c845ab :=
  Hex.ECPP.compact_sound _ 0x0 0x2980507dc84a09d404190db4a0d22c2f4790954856bda2a88f86294eead6ea1171c9a06b3c236269d8134814afc0f7cf4b571fa775dabac61c46aadc158c87ae194fbfc61e31960f9b637eae56d599827b4d93534d046 0x4efcf10be429a325301de9d08763cd39d9f84ff67903f7891a490519780997c8ebfafa431561c7fb599aff32e7bcfcd99c2df9bcab965ba111c033bbd81b3790796c53535d02321093b2b528b7400c1f4c4fb0cc6bb6cb 0x244647b0735f18627c8dad63ff3cb8752f6b76802523e00f761dd3295bfdd9a9b5d6c6052b1bea876ced0d4928488bfb7f7e2d227853c9d178ea382b19a387511128f74ca24db05875da23e352969cd8a19f9cb6f cert_20 (by decide +kernel)
private theorem cert_18 : Nat.Prime 0x1af4dd97ebca0f7c017a6e5ef7c7cbdfa68923a648ecd45154e3282d68cb4f6b5fdb1920326657e750d3b7341e2bbd1d3bea184f7490d284471c27021e200a04b140e71da6765b3fcab517c7e99633a3f4ca55603883cd8f15721b :=
  Hex.ECPP.compact_sound _ 0x167758b5879f19cf32ab77a12c50e17181345c1a069a6dd8bf9592b85bc65d27ba0e67859f17f7026856e1ab57050e87bf49f3b5c5af3345de1897b98f40a84de84f84e676bf393b7915ad4548a04ab2c4bd3cb2a97df8f2b49f4e 0x23f09c0c1a84a87139233fa8efb7bb8488435c0ca42d8debae81ae69df7c017a3fa813333bb7084af71c46c806745fa5427b0fb8160ae501dda30e3f8da8d2e03cc28af62ca6f8b8981ca89e4e361dd0e69a8e90b550b2724f9d0 0x3addd35547b12c867d6d7841bc10091ad9228719e3ea3ecc8e830a2f78ef01c437dae1bafc5dc56bb8056014bcff86c9886e264b0a4312359354cd9c98504c46a4f748fc73fead04886ea3830ed191a6f9e7f660c9b1e8dc92de 0x614e6fafede7dc8936a5cb9a012d29bdc76958a36d40dd7b71a4aed00f06b2b8adaaa675debd154e71db5f45d6d201c6e1fb35c076740995576e860b921afd8a8abdd4391ee6bb86642857dd3665b9df8fb33e02c845ab cert_19 (by decide +kernel)
private theorem cert_17 : Nat.Prime 0x2f2c83c9dca19b1902964126319da4c7636ffe62ff9e738e548d864f7763cafbe7bf6bf8583319d4cd72809b34c930f666f651a1da8ee2048f5c7af57e64c8547978c8190ee7284010c209dc7cda0210befd62a867fb47a25b1eb79 :=
  Hex.ECPP.compact_sound _ 0x31226005c712d7ab3ca293816d237df769aca5858eb26c0796cf89b7b5113e4adf94ee6936468a7b2f0c182a93411e9cce32c6515fd1c5fe02c51cd7bdefa2fae0b3ea3af4b7c53a078ce946d664e889da7a0a50657618f59883f3 0xe81bfb92aa42836bc2a89a056c52d147b70f6f0c089acd404bfdd582c96ef7ad5f433a88a4d470497514bfe05e4c90d388768bf65d1b6a80b35f4c4ecf6cb39f6a6a859335161d7656353a89571899d1df499e3d8094f767353895 0x1582ddf316d53f344a75e7b3f39df2332dd5e55372500a426ee36b8f3e6d52c3943354a56a1b189f2579494081d966970308f05e9e060df9fdbdbdba44efe23d6152fe11bec7eaf10325174412cb88491953dd5f2c441b70a872a7f 0x1af4dd97ebca0f7c017a6e5ef7c7cbdfa68923a648ecd45154e3282d68cb4f6b5fdb1920326657e750d3b7341e2bbd1d3bea184f7490d284471c27021e200a04b140e71da6765b3fcab517c7e99633a3f4ca55603883cd8f15721b cert_18 (by decide +kernel)
private theorem cert_16 : Nat.Prime 0x953c36ba2bb44e0352ab0d01af9dd133b4965f2576df67581783e7108c94f6387fd714b49825488bb01f66d0ff312ac3c71a4099022b987713a3e9b582143bb5712fed188fd647052b6ab582e1cfe5351cd22f9c5a570b7c51ff9cf9937 :=
  Hex.ECPP.compact_sound _ 0x953c36ba2bb44e0352ab0d01af9dd133b4965f2576df67581783e7108c94f6387fd714b49825488bb01f66d0ff312ac3c71a4099022b987713a3e9b582143bb5712fed188fd647052b6ab582e1cfe5351cd22f9c5a5502102c41acf9937 0x92863c11a6e2b321479d497180d2cb81db77f6c9dfc0873970b3d4bb558a123a440e4f72852da4ed6c2330b24db5c332213fba4d97803eb122c13b375913694a19a2cc88f3ea3cf2c5e221ec9cf39a077705c1083efe3ddb2d31e919fb3 0x93ca6496d683b792d59164cc786a74cdfee2f3670dd8d8fbdcb8e0de085337eb00d77a37570fc8b3b602c22234316d8df83f62c9d87dbac8032acab1e9a9964de1f0c973af22d60130d564ae17b03e8e3cc902365a53dd90ae100d7de74 0x2f2c83c9dca19b1902964126319da4c7636ffe62ff9e738e548d864f7763cafbe7bf6bf8583319d4cd72809b34c930f666f651a1da8ee2048f5c7af57e64c8547978c8190ee7284010c209dc7cda0210befd62a867fb47a25b1eb79 cert_17 (by decide +kernel)
private theorem cert_15 : Nat.Prime 0xd6868eab9ed33024c6d5e2b26c72dcba539828c5dae1248ea1cd9c27ca1621f137c52dc39ab59848cd2d23cc6ed6ad7b605c49d4ca790b438e14413ca2903028c49a5dab45b04f8e775d2e8bc880d81fc008b46a783d4ef2c2d30439752b :=
  Hex.ECPP.compact_sound _ 0xb4a18e308b8ac6d80ca7670e7ac17ba39ffb39decfe5e718fe2f78e81eab6210e91291dc195281f4256a4767f70af7f8177a98f4a8610b4975325ba7d47bbc2218f8185c0222fedcada7800d59336b0f493608970f322a4289057cc7f585 0x1b1a322ad919d9ca7ed0cba420a57530dd92a6d30dd2ff9a8767fe1a4154992207b4c6fea8126992eb088b29e172502e6a162f4fd95e2933512915b663e0e98054d5e611735afcd28a12ec5f7446fa9336f99194a40a83a0eed56abde290 0x1f067828ff469c7ca80511a72272caa847c836d1c842aefd44aacc0c6e91a76452c8c4007b60c44b9882e860711e5f18fd36e05a3fb38929db408ebfbe045c1c3ba97accee4a375c7dbbf497afd10281e4efabde629be6b833657a3dc80e 0x953c36ba2bb44e0352ab0d01af9dd133b4965f2576df67581783e7108c94f6387fd714b49825488bb01f66d0ff312ac3c71a4099022b987713a3e9b582143bb5712fed188fd647052b6ab582e1cfe5351cd22f9c5a570b7c51ff9cf9937 cert_16 (by decide +kernel)
private theorem cert_14 : Nat.Prime 0x1baa13467c4454a0c07961fdcc8413c237dda197360b98c7dbf42c40f7c67abc32c442969608a6a4fc8ffe0a68e9ad743e17613ef4d60ab9082e0caaa64ae7778718d2312309e2ea47dbafb80b49902404dcee910169ca7f8c36a61cdd78a91c43 :=
  Hex.ECPP.compact_sound _ 0x1baa13467c4454a0c07961fdcc8413c237dda197360b98c7dbf42c40f7c67abc32c442969608a6a4fc8ffe0a68e9ad743e17613ef4d60ab9082e0caaa64ae7778718d2312309e2ea47dbafb80b49902404dcee910169ca7f8c36a61cdd6fb03c43 0x5df2628efa8476d1f820e7ee67aa439ebc6891e4d71d143ad580fef960d3cf264226c8c39e3b26ab3dec19074ebb9fd8203e61edfa8b47f652c15fb1fd7134001431c28b0fda9807a92b564530306214c46be6d3282994b00b26718546476ddbe 0xbbace63cca274a19481da372c0d9c59a524dd11d15010a02acb3c3266fbca379cb907dcce5d52b192d07d1f5177d3c576d86240da81cce9c09f5d7d43e72b0d792365fe2889bc510c3f5b960014a1f8856f6f00d246d4111d94bf33ec5718e12c 0xd6868eab9ed33024c6d5e2b26c72dcba539828c5dae1248ea1cd9c27ca1621f137c52dc39ab59848cd2d23cc6ed6ad7b605c49d4ca790b438e14413ca2903028c49a5dab45b04f8e775d2e8bc880d81fc008b46a783d4ef2c2d30439752b cert_15 (by decide +kernel)
private theorem cert_13 : Nat.Prime 0x1f1f55af4bccdf34d8888e3d8614963a7ed955ca1ccd0be0d772b1c916bf4a13b91ccae968c9bb799c21fdcbb606e322c4e142a13f1eac99ee5cbae22c8bb695277876395c29a4ef2dc35b7a3785ca01ec4566442bd07b57561d44080737d5d125d :=
  Hex.ECPP.compact_sound _ 0x94aaa2fcb980b214a9ab23189a23e8c580f8aee0ec3e31c005eed7345bfb454ee4a8366a57861936a3e21112c950fd6bd0339c1981324221edcc93bbea38fef7ab300fbeb79e5b8d4d4df323f752ba43ad462768e90420278d76632c135930097a 0x134feb8b1b5036e9ee9ce4c3f52d56e3b0eca1b4d957be982911a579491373ebc11ddecf8a67acbf869bc6a2309caf023726d49f4f7edaae4112a14db8a291c792b4aec24bc1ba19209915aeb17a80ed41aa90b3bdf5df83a25ea62370eb4c91bfb 0x1ae3a6f781b90d9181f287041a74eafa64563eb56aca02c1a18aad5e95256464d55f35e059bb4941a53a6bd8bba9d528ab9d93fea665920accded9abff3827411827f41016a3cc7bdbad5729191c44811ffbe5775f4a545f9d9620b2ca1b6e8ab17 0x1baa13467c4454a0c07961fdcc8413c237dda197360b98c7dbf42c40f7c67abc32c442969608a6a4fc8ffe0a68e9ad743e17613ef4d60ab9082e0caaa64ae7778718d2312309e2ea47dbafb80b49902404dcee910169ca7f8c36a61cdd78a91c43 cert_14 (by decide +kernel)
private theorem cert_12 : Nat.Prime 0x1dce6dd94177f3d35d3fd6730ddcb4d2cfc48119e61ba16f63622a6587c38d4fa1be4287ab05b2073d99506655de645bcc11fd20816d92e06db1c76403d18b8cf50e0d5a43b4893cc6891fec53a4e89a76d1ec9cc28a897cc530860660402f3128bc95836923 :=
  Hex.ECPP.compact_sound _ 0xdef1669d68b02d84b57f32565a90a8a4b72434329aef2da33654e4b5d5a51dcb79f0032605f5f8505f4d6df2ac5a9cd7f9a3cb37fa1e4367a2de788a1c11741a58ef70dc077fa1414fee590c9022c337e04eb97bb111fc236d3a286471dcb0002787b5fbc62 0x8120ac6f723929e78ab86651ca604dbd4ca93a4a844861616ee820cb4e26fd0509c930c3ca77c3c49b07983f27782fae88ac4fbf51f24f00f0c24deccff892e648d6d7db9d0a2c612c41dd8624cbeba358c3abb7eb31a3cc9270235ee295c6a4c4ae81617ea 0x5a39c0fe91c803676e030760c427f2254d7d4b75ba49093b3ef443e81223cdc651405c1f70fccf3fe783e127851a270d0a62538453991b92ab5897df2468939f32318e0457ed1e8f1bd5fcf712183c1ac4ddaffba7997d82bbd98e199c01994aff6a9bd08bf 0x1f1f55af4bccdf34d8888e3d8614963a7ed955ca1ccd0be0d772b1c916bf4a13b91ccae968c9bb799c21fdcbb606e322c4e142a13f1eac99ee5cbae22c8bb695277876395c29a4ef2dc35b7a3785ca01ec4566442bd07b57561d44080737d5d125d cert_13 (by decide +kernel)
private theorem cert_11 : Nat.Prime 0x18aef2f7ea3755eb0938dd97477ac5be940ebae9728ee1b03e4d4b1c146df105f1f18f1859a0b76dff02f694bf1c2b1c04fee5a666375ce3208a315ed239e6afac9994b64a80e9f5d1e11d1f7590d7db9cdfa68811e957289ed43f879e4a2454817a46292c941b :=
  Hex.ECPP.compact_sound _ 0x5d18e67b89b445037e5cd366174f0daa1d77f2f5dfadd3e1e7b0eaefc078600119b2d8a83fe03da17e563c5d5f1b43867c355812d07a611a582696f030f05310a53519ba09de1987e5420880425e69865228ea17f242436d7ec869b7e59f309796a1d977acb54 0x4b75f5d72e76ab110477c3f7c7c64659af15824fe20041ed718d18a27a9a7c46a768b22bd6a62fa156e531aab54f7ba74df735f3fd5dd27534974eb7980f5caaa9e087a6bcc20bf450e322ae9b1cbc327c0f7846f2a5738f182171c4ca5a0bae85492409e4897 0x8d467178d520b51b8798a7555cd001a783e233fb824bb02812957d12bec066fa931d9d265129985a56264c7b641b810e932109ed18b6505e0f85b65a5ec25bf6046700e26b969174a459e973c8e33902ee29dfb7f488c78c5ac74e9bd7a8cf12a41621da88022 0x1dce6dd94177f3d35d3fd6730ddcb4d2cfc48119e61ba16f63622a6587c38d4fa1be4287ab05b2073d99506655de645bcc11fd20816d92e06db1c76403d18b8cf50e0d5a43b4893cc6891fec53a4e89a76d1ec9cc28a897cc530860660402f3128bc95836923 cert_12 (by decide +kernel)
private theorem cert_10 : Nat.Prime 0x1e2e5558bf64c8b918635d61c669bd60c80038843ca52f8258ffab2f294d1ff67666a7a7c0a68ab548504f915ad4818b5bb6161a455db4b477a9e8d943333d838d23f5234ea808c82d61c469de1546e00fe939cb2ec728ccf173be7da06a4981b3423c7eff503669e4441 :=
  Hex.ECPP.compact_sound _ 0x18ad31e43e26890c68839df24a1b0445607060e2a1d1120db7a0d13dd9087601e60dd24a6f8f42f927eb6ce1c0d50e7eb08d3f3eae9c4462c778ed2b3e9831fe0c3f35bb61d8d9e22ba30b4e7cbc88e4d1b97585203951ed172bd25d7aa50490e7a7b53acb411a53619ed 0x161d67599a4bd9dd933b24ccf6f0c54ebfbec8641b3b8ca6b29bbb4ce1509486398d6d028fc2207b47abc8d7d177d9ded6871e741e4f069f43362d3f9524a465e44fd6203b176e4a370b99fede030e0f08a2ad6e363401bfe6395669b61dd1912f17e6347e5b5a06e7309 0x41dffa5eda38b1b96334984037c1c6d09e8064c34c79923c889a358881e048091f54e76e0c35703c73f66c163e1b88092ba42fb1fe5929731746b7be91710af6448f1e4b8c92de20c9613cc642e858b30e017486f102b93e78bff649dbe7c01ef901ecf0de54cc3b791e 0x18aef2f7ea3755eb0938dd97477ac5be940ebae9728ee1b03e4d4b1c146df105f1f18f1859a0b76dff02f694bf1c2b1c04fee5a666375ce3208a315ed239e6afac9994b64a80e9f5d1e11d1f7590d7db9cdfa68811e957289ed43f879e4a2454817a46292c941b cert_11 (by decide +kernel)
private theorem cert_9 : Nat.Prime 0x34ba729b4c60d3ad5fdb98e511e43c1b556a62bd06f3974079fcabd224e7fe17565ad867d352f5d536964f02b1efc352b7f9de1d65af216890beb832b10f795e1504568de8c8c3da431d9ca3b22d6080dcd6b8e6a38ab0e28991aa5ffb6febc637c632ad33dc2a4f8340b1bd :=
  Hex.ECPP.compact_sound _ 0x1 0x12188dda1cf07e984be346385a2b0b1b9d2fde1a8a14fecf13bd3aca2b1390867942bb503869317d24319430e9d91d6aa289a1e04af6c07520893154ca948c4f108b796a86fbb3774ff6589452964e7f8c02391619b219819dae93d22917da5c97d568cfed1953f68910778d 0x12be8f6bd30ca7524afba4fbc0a6340df3f55d6c1baa4ea0fd2205be8004be1af94d2618f67cd3a65d89bc081e76c2d93c82a61370d7ea657163fa48b694e7da34e16145640b50ccb17e7cd5cfbc3823f9d9b8de81561d5b684c2a2fb24e85dccc04ef538fc7b98b05c9f9e8 0x1e2e5558bf64c8b918635d61c669bd60c80038843ca52f8258ffab2f294d1ff67666a7a7c0a68ab548504f915ad4818b5bb6161a455db4b477a9e8d943333d838d23f5234ea808c82d61c469de1546e00fe939cb2ec728ccf173be7da06a4981b3423c7eff503669e4441 cert_10 (by decide +kernel)
private theorem cert_8 : Nat.Prime 0x1da8e0775af6771185eb8600da1061cf600bd78a53e90514449e20a634c27eed209319ba66deaa47eeb48c718416ddde877c8cf08932a93cafdb07be7de1a63987f79eaed18096c23eb8d049d2f3dd707c612ec475535916315c85eb3527d76a8fab632ed7265054c71c11f8d :=
  Hex.ECPP.compact_sound _ 0xd5a6932e433b6abb98931dee5ca5c465cfe7b4eb1e8e9ac83fc22dae0e7865b636184788de487ecb59c98094da8845705dc1a22dd75a46489fb7f776639b75519cd07c8e48d1030277fe97ce18224edbcd0d99ca87075e786751f494b407936d2be07ac788575362d909cf2a 0x38704c1da10297454196f19b67a13ac273c05eec054c152d190a6acdbe2da5d2a37b602431d721fc97e0fc8367c0ff56e4c979504f850ae3d479d59292f096c477ec14c13455e0cc3986906718ddb50a06b4ce5b29a65e83648a3f4f373601fcd549398927e36ef6363ac68e 0xea11207dd4d9a8165aeed57188a9f537aadb441b7884b9447ca3ddc5b0f508d11823e70201c49b730a611bfb9e15c6818ffa8b9e0fc5a49303dc9838759d788a7ba9c769dafa4e576102a6b60eecfc2742e850736f377e4a1087cf5e000f0479bcb9b963d9832eb682d6d366 0x34ba729b4c60d3ad5fdb98e511e43c1b556a62bd06f3974079fcabd224e7fe17565ad867d352f5d536964f02b1efc352b7f9de1d65af216890beb832b10f795e1504568de8c8c3da431d9ca3b22d6080dcd6b8e6a38ab0e28991aa5ffb6febc637c632ad33dc2a4f8340b1bd cert_9 (by decide +kernel)
private theorem cert_7 : Nat.Prime 0x19af1533d8d1ff8ceb96d02de6575a43a31ab64cbf33c1c51bf1d1ce5ca5e364248a163d368cda7de6d81fc254381a5a9d598491ea8aecc8564a2bb3f8c4ae760f1b715baea135bfdb9722ded6774179b0ca1e556189026b8011659401c72f9c9a8d219616226f90c54fdc6b46e146d :=
  Hex.ECPP.compact_sound _ 0xbe8c3688cec48f972fea1a2d96849b17b1d987490aea4e819e72c8b5abdfbd9e58c76d4b42d72cb53ca9dc38ef9dbf2f345dfdde1905cb3834455d8fe06b12c0273ea800eedbeffb8f3e3f5754acd43a5b7826847fcefb79b987a5dc3f87bee783a58ed56dcd513a39a780dadc088b 0xfa765648899b2a4a2f2c43c4e06f1a70f6ca415813598580b17bb362ef22808a1406bcac053a0c1103fae4933c2beee9d78e04dc1bcbe6666655360e44bac12f080f9dc38e7be5bed465b5916da901f25ddba402764ac66b01b896d291dd4b3af1064e44ff80dbd29056734be5ff54 0x522f08ed8507b5c536751ccc72e420de5ae94a3f3b6e289695415f4e7e5b386796be9bd72a4e1a7741c9f6a188227fb130fd11544b490a9b961a6aed82a192aa9078fa1cdc05c3cfcaa427394cb85fa51a8355dc7eb308cfbc6d5552bac0be2a574f686090a9c1d391d8b0431a114e 0x1da8e0775af6771185eb8600da1061cf600bd78a53e90514449e20a634c27eed209319ba66deaa47eeb48c718416ddde877c8cf08932a93cafdb07be7de1a63987f79eaed18096c23eb8d049d2f3dd707c612ec475535916315c85eb3527d76a8fab632ed7265054c71c11f8d cert_8 (by decide +kernel)
private theorem cert_6 : Nat.Prime 0xf26b8e21622c5bb78f0ff1a8e0bb6fa4cb0983943b44a35c3ef16490522dd5145094f426b140fed00ab0dba7e580ddf7932dc0a32df6d463e72ae900bcf4de8d3eca934c965ccf2b1a39546ce5cf47c17f04a6ebcc2e82495ac4cdd7e2b25a8dbec46555b571ad38c6527d53dca7ee739db5 :=
  Hex.ECPP.compact_sound _ 0xc7db1613bd63f67fc30f033558859ef14db622507ff5de6d39058ec7402ac11eb7f57cdf92eb8b03b248530d61758c7b5813627ac3f021c3142853ba2a366355e91d5b5604cd06cd34425e1f22c652432d33721ee623642420450cd3a7b0b4e1ba9feef6e14a12ef24906d61324a7b1075ae 0x234ba35cca5eb0d64ae3d76db03eb7a9b289dac89a9932a4c9fac169cf8366421b08f41532678d8c69ebfb69f87824148f718fba1805aeb9504d49cd74d7305c490540a10d36f7f9e7bbf0ebd97d4283043a253be62ed9ed914f2feca39416e743f347aa35ffe699b0b49308b1f7211fb6a7 0x268f274aa299a9634fd95398a329af5706a12aeba06e96a80a61e7a8503eebb9b7a7de0427246e88a34c42cf501aa884c81d7983abcfb6ee26781fe3a348b1c3fa323688834f5c48d4f6e3bca06b1fa7b31d9195b8f9ea6bd6a5da9a00c17964d21db2ae2b3e5c5bb6f909612158e8aa9808 0x19af1533d8d1ff8ceb96d02de6575a43a31ab64cbf33c1c51bf1d1ce5ca5e364248a163d368cda7de6d81fc254381a5a9d598491ea8aecc8564a2bb3f8c4ae760f1b715baea135bfdb9722ded6774179b0ca1e556189026b8011659401c72f9c9a8d219616226f90c54fdc6b46e146d cert_7 (by decide +kernel)
private theorem cert_5 : Nat.Prime 0x2253bae03a26c7fcbe0201f829d28a8f15c018e1bd647821cfe9ae7d6fa2fd6c206917927a997414f5838b1a863f7f6e4e973a871b423393257d6e39242864bf7c9eeb34b4f5dbe07258d27d56fd9041678f68bf154f69584bce8913b9321393afc03b16a4947f7bcc98d145505c313351faed1 :=
  Hex.ECPP.compact_sound _ 0x64e780814ca1d02aa77b922343e747304204097c7fe354a895ddb3a87e7cba69f3b638d0e3844edc59a4d3ad377c8870690fcbebc35918941dfa7056a7631378757eaecd2bcabe127c11f40f4f08143b755bb3c79be69e2c3b47ec0a38a9a9e69473dfde7a490ce19c9ed3557973610c7a1f43 0xb734d426a7db29933b9bcb2dd710d7c4a90e447ca8ab1bb0663daa81ce2a48367a666fdb8044f68098b83842d4c5a61f7c4d0ead94a589f68ca9ff36cb9a40120757bb95fdd66d1b52f36165d567210b31d6a166f7e6da7600f0c4ba70ebcbf1306710b0de8f845413fa365a57d77f8730fe5a 0x30e6a4a7460c6daafb3ebd302b9490f728031b1bf399ffe2772f17e00061290cd14cb0c49a5836bbff4eaad9dea3ae12ecf1c78696b58b6b11feb0903e401cffbaedadc91c5b6e052fa7077f68946f1890d75c76cac81013f8d963f3ee235c1325f2ec0874b5104d36da88362e6dda547b4eb4 0xf26b8e21622c5bb78f0ff1a8e0bb6fa4cb0983943b44a35c3ef16490522dd5145094f426b140fed00ab0dba7e580ddf7932dc0a32df6d463e72ae900bcf4de8d3eca934c965ccf2b1a39546ce5cf47c17f04a6ebcc2e82495ac4cdd7e2b25a8dbec46555b571ad38c6527d53dca7ee739db5 cert_6 (by decide +kernel)
private theorem cert_4 : Nat.Prime 0xce5e4a5dbeb5be90b126ad70a1bf122938a7ea5f9087a8771d247e1d45cab33fffbc33a0bbaf7da291ec09a07d32444940da58849740e45584040ed42b53015c5f83449ff8bfe2fae14349feacf6c0361dafcabd7bce88c55692845d742d6672da0c3a966edd8b8cd1ae314d9792e5313350a0aa4c28469 :=
  Hex.ECPP.compact_sound _ 0xa371315ced5c3184b77ef1f1fbc0c26e10e77975d7966a796973afb91d1145f5f033ed55349b553de70f6ef19756a29826f8604641d2bdabc7f9427def4a25bb946d7f7cb9e9657895d906af9c8456a7a57a3418731a893540fc9745e24f9a74ab5d7aa5ca7600fae11badd971b1653a901177a8b9c99ac 0x29dd95bdd4a55ba534d3d976e969a1caaa6f50c3c372182074542cb1c667a87e94cbab922fb8f6a82b1ba70b367e91c7bda3325e835fc7b2ea09c8ddeb74a1dea4b3c86ab34aca104031be9f0a6f03ffca64aa9d6e4bcebbc9b3aa5487d1e31d38d43790438c71d552925a730c614cdced855d72398d8f3 0x263871f27a88002e3263095601a1cd73d6676b32fecda71575f5747854ade9077b024de63a4bed1cc2a0416ddccbd5855c9bd765d81be6ff0660bdfe561bdb5882b68169701a0d9da39abe235fdf81032880fd958314e4c6efd886b2fc055751c46e3110d931c8081d12650213c0f3d409fe325551db689 0x2253bae03a26c7fcbe0201f829d28a8f15c018e1bd647821cfe9ae7d6fa2fd6c206917927a997414f5838b1a863f7f6e4e973a871b423393257d6e39242864bf7c9eeb34b4f5dbe07258d27d56fd9041678f68bf154f69584bce8913b9321393afc03b16a4947f7bcc98d145505c313351faed1 cert_5 (by decide +kernel)
private theorem cert_3 : Nat.Prime 0x8bae2609af82f779e34793c88a1a5984d28ef74caacd31f08f43a134442b108f43521c59bcc8e9e33710690c167d33e42cdb4985ce78360c3998d7216b18e5c0be1c09e2a228f1ff0a0bc391d96bdda9ef335a3f90398574e8095376cf6352c74bb191e7546dc99b8867a4acad1dd562ae4200e3b7ce39d547b :=
  Hex.ECPP.compact_sound _ 0x8bae2609af82f779e34793c88a1a5984d28ef74caacd31f08f43a134442b108f43521c59bcc8e9e33710690c167d33e42cdb4985ce78360c3998d7216b18e5c0be1c09e2a228f1ff0a0bc391d96bdda9ef335a3f90398574e8095376cf6352c74bb191e7546dc99b8867a4acad1dd562ae4200e3b7cdaa4747b 0x25a89fb24babdad9b82f3ac32312311eafa7274659762bcae0ab203f3cccbb6bb6ceb221b1e9ebb7a5cda6ff02085b786a7e8f5039d851f886c5a7cc3b1d6f079341ae4ca55302770ef00538e390717f1bd9948ad7e6b6b6bc8d0e05fb716ab97ea6786e76dc1684cc8886f21d36a99a825887d969709b4f363 0x31cfb851527ca950e2a12fb6a4e734e64ba8159cd5a986feca4dc6b07274277af16a328195965ffd7156a712122120a2ecebf56a2933121d6e7a1cc04274c98de549af1f062460ca63a8d440ffcc22fe9858af54619e7ba002e1e50e80d2b8699cdd1f2dbc02cc38ed563f6edd789da7f89257b13f7f16c5dfe 0xce5e4a5dbeb5be90b126ad70a1bf122938a7ea5f9087a8771d247e1d45cab33fffbc33a0bbaf7da291ec09a07d32444940da58849740e45584040ed42b53015c5f83449ff8bfe2fae14349feacf6c0361dafcabd7bce88c55692845d742d6672da0c3a966edd8b8cd1ae314d9792e5313350a0aa4c28469 cert_4 (by decide +kernel)
private theorem cert_2 : Nat.Prime 0x22eb89826be0bdde78d1e4f22286966134a3bdd32ab34c7c23d0e84d110ac423d0d487166f323a78cdc41a43059f4cf90b36d261739e0d830e6635c85a376e2ea83b97e764420aba3fe2a4f059ef4a914a49b7e8054edede60e5c4c9eff7d0818a288d1ad4ad5ab55d72c61ba4b2d72a94d8355b70267dbb95fb :=
  Hex.ECPP.compact_sound _ 0x8c461aa9b2735c60544f12f47dc0840b820154913e88f8b59678897587477a732d1e0ba651b038b4935ececa7f6b46a8ff1f63730fc67beeeeb9fac1b582574b5f7b240f5f6081a180646e34848006802b20e5d19e3fe78960ae99a38e01333ec74f5fd01af142c254917d4d1436587f28d495ad0803197445d 0x1674f3baf2605de808db1c6f7d2825f9e74b499e43ddbb3b85c3559f7ef262e8adbe5bdb528887715aa04c37e3665c81639924d1d8ab268c6bfe296bf482cc73e18788e260e9e5c37d1867a7a0ee88422f9c357efa943169f11fe31fc7112db1af4ea78fbbe4135494695d985d7b954dc3c2d7d330d76436d7cb 0x2e77d8726f34ef878ca73434128850d7ee6c85e8eaa81677710ae47dd4e8477ec7e48ccdc515d0c838c9cda4cbfce7fd1f35adb896b3fb82d025ba5e15de829aad1329536d6c1799aa7473863fb6f7e4afe877567fef815c73580e5ecfc5a00558e6967536bcbe097d1c3454388803cabb72059c508e2fe40b0 0x8bae2609af82f779e34793c88a1a5984d28ef74caacd31f08f43a134442b108f43521c59bcc8e9e33710690c167d33e42cdb4985ce78360c3998d7216b18e5c0be1c09e2a228f1ff0a0bc391d96bdda9ef335a3f90398574e8095376cf6352c74bb191e7546dc99b8867a4acad1dd562ae4200e3b7ce39d547b cert_3 (by decide +kernel)
private theorem cert_1 : Nat.Prime 0x648de390423406d217b9f8155472c75df51863d6ee0e4ab267ffca86fa0c944d8cea603adff8fe0189ba5b947e93324660e0f26eaa3b461c133e99aa6a92df6396192ed43971dacff9712609d36badf54e5c6d02f645a9c42b19a24446eb828cf2327914093e4d8f5297442a7ad9e5de421321d467c6a0d0e336c105a84b1 :=
  Hex.ECPP.compact_sound _ 0x0 0x26faae4072f7d8836c3fc8a3b305da465c2ff3e61b304d6e8b4355bb2d6a4aaefc69fb22b8e261ac0c7fd28248c48069b35a7a5a9e938e7278c9e096551699a9345157c806825580ff88fe7ec4d45afdb8fbf94b99315566680fa2894aa61c78da1bdd3367e83b572b299b65f165126c65fe4659ba3cc64c7f49d50929e2f 0xf9d084e9b34c0cd105e7468b696be501a6265e883f39ccca8c6d5cfb46bd1560576558d1942632c0549c5436a0d28b66bc4840891fa20e402af96ec2391c41a1acfb63cdb2c3fd50c3b75b645718fe9c513cae5267775554dd33d5dbe7c5e838f018872af5d39050be1ef3437cb7961bb09e4edb362833bd198145df6eb0 0x22eb89826be0bdde78d1e4f22286966134a3bdd32ab34c7c23d0e84d110ac423d0d487166f323a78cdc41a43059f4cf90b36d261739e0d830e6635c85a376e2ea83b97e764420aba3fe2a4f059ef4a914a49b7e8054edede60e5c4c9eff7d0818a288d1ad4ad5ab55d72c61ba4b2d72a94d8355b70267dbb95fb cert_2 (by decide +kernel)
private theorem cert_0 : Nat.Prime 0x8c1efcbcbfe53400fb6dead63e430ba404e9ebbe36f6a0ebaa6cf81f8733e9f67eab2784e49d81468832deff020653b6ef1e988faaa912d1ae37185399e3e3e0c651df4b97dcd6933d45629b257923af97656235a5fa1abbf46ec4c692c9f87b463030c9e67eb8a0208bc46b663a3ed0461630ccd1a5196e79885e47468d1254553b77 :=
  Hex.ECPP.compact_sound _ 0x46d4fbd1e8bf3d1fc59cde15d24496dda7647b96de33b9cf2bc94e6135559315cc4814c1811fd6795eb96c7023b1500ad1eb478d1f18b25dc14e21df8d125fe17a4b272874c3a3ddd6a2ac348a37029b4946f0ce2bbaf961b1ae9fadf64ab098d4ac355fc4cf1e197ed88407746d6763f4eab21aa27a738349c917c0f201ea9b501eb5 0xac64f6c55f03331e14ba7eb82e8d4d86376c1ed54f72880fa486a92e5bdb56b53fc88d901915903f98368eea931fb31f60fb4a7f74ba312f2684c38adc6f06808868d183d855bd0847d28e1e4265860ea668572f906867183cf9d9c1ed839b2edcf3cc174ace72510c899d754fd4151a9e9fb9ea667fa1a9500b65ce8b0971d67a160 0x20c931cb8271bbf9b35d1de9fa1b5de9d4939d0051791fc99d283ca9f3cba4285fc1005a1fc2bc2afeb8f5228374b33a95254295310e877fc2deaef1939f4c4ae89f70ba4403511ff4985c6615052273cb8e4fdbfc3aa1cf42b4acefeb69cbe1805a7ae4eac75997c6717f50bee74bc97c5ca4a4683c49ece483d66c85f1c334d743b1 0x648de390423406d217b9f8155472c75df51863d6ee0e4ab267ffca86fa0c944d8cea603adff8fe0189ba5b947e93324660e0f26eaa3b461c133e99aa6a92df6396192ed43971dacff9712609d36badf54e5c6d02f645a9c42b19a24446eb828cf2327914093e4d8f5297442a7ad9e5de421321d467c6a0d0e336c105a84b1 cert_1 (by decide +kernel)

theorem semiprime_134 : (OeisA38771.a 134).IsSemiprime := by
  apply of_upper_witness (c := 625357) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 773) (by decide) (by decide) (by decide)
  · rw [prod_nth 134 (by decide), Qf_eq 134 (by decide)]
    exact cert_0
  · rw [nth_P 134 (by decide)]
    decide +kernel

#print axioms semiprime_134
open OeisA38771 (a)
/- The three factor lemmas are from project reduction OeisA38771.conjecture1.R1.H2.R1. -/
private theorem factor_ge_next {n c q : ℕ} (hq : q.Prime) (d : q ∣ c)
    (cp : 0 < c) (hc : ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime) : Nat.nth Nat.Prime n ≤ q := by
  by_contra! lt
  have below : Nat.count Nat.Prime q < n := by
    have hcount := (Nat.count_le_iff_le_nth (p := Nat.Prime)
      Nat.infinite_setOfPred_prime).mpr (show q < Nat.nth Nat.Prime n from lt)
    rw [Nat.count_succ, if_pos hq] at hcount
    omega
  have dvdP : q ∣ (∏ i ∈ range n, Nat.nth Nat.Prime i) := by
    rw [← Nat.nth_count hq]
    exact Finset.dvd_prod_of_mem (fun i ↦ Nat.nth Nat.Prime i) (mem_range.mpr below)
  have eq := (Nat.prime_dvd_prime_iff_eq hq hc).mp (dvd_add dvdP d)
  have Qpos : 0 < (∏ i ∈ range n, Nat.nth Nat.Prime i) := Finset.prod_pos fun j _ ↦ (Nat.prime_nth_prime j).pos
  have qle := Nat.le_of_dvd cp d
  omega

private theorem least_admissible (n : ℕ) :
    1 < OeisA38771.a n ∧ ¬ (OeisA38771.a n).Prime ∧
      ((∏ i ∈ range n, Nat.nth Nat.Prime i) + OeisA38771.a n).Prime := by
  let S : Set ℕ := {c | (c > 1 ∧ ¬ c.Prime) ∧ ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime}
  have nonempty : S.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    have hz : OeisA38771.a n = 0 := by
      change sInf S = 0
      rw [he, Nat.sInf_empty]
    exact (OeisA38771.a_n_exists n) hz
  have h := Nat.sInf_mem nonempty
  change (OeisA38771.a n > 1 ∧ ¬ (OeisA38771.a n).Prime) ∧
    ((∏ i ∈ range n, Nat.nth Nat.Prime i) + OeisA38771.a n).Prime at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem below_cube {n c : ℕ} (hc : 1 < c) (hnp : ¬ c.Prime)
    (hQ : ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime) (hsize : c < Nat.nth Nat.Prime n ^ 3) :
    ∃ q r : ℕ, (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
      ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧ c = q * r := by
  let q := c.minFac
  let r := c / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have dq : q ∣ c := Nat.minFac_dvd c
  have fac : c = q * r := (Nat.mul_div_cancel' dq).symm
  have dr : r ∣ c := ⟨q, by rw [fac, mul_comm]⟩
  have qlb := factor_ge_next hq dq (by omega) hQ
  have rlarge : 1 < r := by
    by_contra! h
    have rpos : 0 < r := Nat.pos_of_ne_zero fun hz ↦ by
      simp [hz] at fac
      omega
    have hone : r = 1 := le_antisymm h (Nat.succ_le_of_lt rpos)
    apply hnp
    have eq : c = q := by simpa [hone] using fac
    exact eq.symm ▸ hq
  have hr : r.Prime := by
    by_contra h
    have hrmin : r.minFac.Prime := Nat.minFac_prime (by omega)
    have lb := factor_ge_next hrmin ((Nat.minFac_dvd r).trans dr) (by omega) hQ
    have rlb : Nat.nth Nat.Prime n ^ 2 ≤ r :=
      (Nat.pow_le_pow_left lb 2).trans (by simpa [pow_two] using
        (Nat.minFac_sq_le_self (show 0 < r by omega) h))
    have hbig : Nat.nth Nat.Prime n ^ 3 ≤ c := by
      rw [fac, pow_succ, mul_comm (Nat.nth Nat.Prime n ^ 2)]
      exact Nat.mul_le_mul qlb rlb
    omega
  exact ⟨q, r, ⟨hq, hr, qlb, factor_ge_next hr dr (by omega) hQ, fac ▸ hQ⟩, fac⟩

private abbrev primorial134 : ℕ := 1650816704747757454977296072502499983137346467781152937957388843645516586736471548438313750792544761699566697875038432547382900196236467008020910144705949918991539411485575643752664596128416850236782037326927884633238143233279324886906642371917214621551767136819354842177141911443618525365112474387363708102507212970
private theorem q_value : (∏ j ∈ range 134, Nat.nth Nat.Prime j) = primorial134 := by
  rw [prod_nth 134 (by decide), Qf_eq 134 (by decide)]
  decide +kernel

private theorem p_value : Nat.nth Nat.Prime 134 = 761 := by
  rw [nth_P 134 (by decide)]
  decide +kernel

/-- All products of two primes at least 761 strictly below the proposed offset. -/
private def candidates : List ℕ :=
  [579121, 585209, 588253, 591361, 594437, 597529, 598907, 605203, 606517,
   608351, 612893, 615649, 616081, 617171, 619369, 622121, 623659, 624781]

private theorem cover : ∀ i j : Fin 61,
    (isPrimeB (761+i.val) && isPrimeB (761+j.val) && ((761+i.val)*(761+j.val) < 625357)) →
    (761+i.val)*(761+j.val) ∈ candidates := by decide +kernel

private noncomputable def failsFermat (c : ℕ) : Bool :=
  let m := primorial134 + c
  decide (m - 1 < 2 ^ 1060) && !(PfA38771.pm 1060 2 (m-1) m == 1)

private theorem all_fail : candidates.all failsFermat = true := by decide +kernel

theorem exact_value_134 : a 134 = 625357 := by
  have up : a 134 ≤ 625357 := by
    unfold a
    apply Nat.sInf_le
    refine ⟨⟨by decide, Nat.not_prime_of_dvd_of_lt (m := 773) (by decide) (by decide) (by decide)⟩, ?_⟩
    rw [q_value]
    exact cert_0
  apply le_antisymm up
  by_contra! hlt
  obtain ⟨hs, hn, hp⟩ := least_admissible 134
  have hc : a 134 < Nat.nth Nat.Prime 134 ^ 3 := by rw [p_value]; omega
  obtain ⟨q,r,⟨hq,hr,lq,lr,_⟩,he⟩ := below_cube hs hn hp hc
  rw [p_value] at lq lr
  rw [he] at hlt
  have qb := (Nat.mul_le_mul_left q lr).trans_lt hlt
  have rb := (Nat.mul_le_mul_right r lq).trans_lt hlt
  let i : Fin 61 := ⟨q-761, by omega⟩
  let j : Fin 61 := ⟨r-761, by omega⟩
  have qi : 761+i.val = q := by dsimp [i]; omega
  have rj : 761+j.val = r := by dsimp [j]; omega
  have cov := cover i j
  rw [qi,rj] at cov
  have mem := cov (by simp [(isPrimeB_iff _).2 hq, (isPrimeB_iff _).2 hr, hlt])
  have fail := (List.all_eq_true.mp all_fail) _ mem
  rw [q_value, he] at hp
  let m := primorial134+q*r
  change m.Prime at hp
  have big : 2 < m := by dsimp [m, primorial134]; omega
  have cop : Nat.Coprime 2 m := (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (by decide) big)).symm
  have fermat : 2^(m-1) % m = 1 := by
    have hh := Nat.ModEq.pow_card_sub_one_eq_one hp cop
    change 2^(m-1) % m = 1 % m at hh
    exact hh.trans (Nat.mod_eq_of_lt (by omega))
  change (decide (m-1 < 2^1060) && !(PfA38771.pm 1060 2 (m-1) m == 1)) = true at fail
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at fail
  exact fail.2 ((PfA38771.pm_eq _ _ _ _ fail.1).trans fermat)

#print axioms exact_value_134

end A038771Index134
