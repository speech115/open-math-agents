import Mathlib
import FormalConjectures.Wikipedia.HasseWeil

/-!
# Central parity for the family y² = x³ + ax

Over a field containing a square root of -1, rotation of affine points
squares to negation and forces the Mordell–Weil rank to be even.
Over a number field, an entire nonzero factor F with
L(E,s) = F(s) · conj(F(conj(s))) on Re(s) > 3/2 then implies the asserted
equality of parities at s = 1 for every meromorphic continuation. The
arithmetic existence of F is a separate input; see N. Arthaud,
Compositio Mathematica 37 (1978), 209–232, introduction.
-/

namespace BSDCMParity

/-- If a rational linear endomorphism squares to minus the identity, its
determinant squared would equal -1 in odd dimension. -/
theorem even_rank_of_i {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (J : V →ₗ[ℚ] V) (h : J * J = -1) : Even (Module.finrank ℚ V) := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have he := congrArg (LinearMap.det : (V →ₗ[ℚ] V) → ℚ) h
  rw [show (-1 : V →ₗ[ℚ] V) = (-1 : ℚ) • 1 by simp,
    map_mul,LinearMap.det_smul,map_one,mul_one,ho.neg_one_pow] at he
  nlinarith [sq_nonneg (LinearMap.det J)]

open Filter Complex
open scoped Topology ComplexConjugate TensorProduct nonZeroDivisors

/-- Rank over the integers detects the same parity after rationalizing,
including when the original abelian group has torsion. -/
theorem even_integral_rank {A : Type*} [AddCommGroup A] (J : A →+ A)
    (h : ∀ a, J (J a) = -a) : Even (Module.finrank ℤ A) := by
  let T := ℚ ⊗[ℤ] A
  let j := J.toIntLinearMap
  have hj : j * j = -1 := LinearMap.ext h
  have localized := IsLocalizedModule.finrank_eq ℤ⁰ (TensorProduct.mk ℤ ℚ A 1) le_rfl
  have eqrank : Module.finrank ℚ T = Module.finrank ℤ A := by
    refine (IsFractionRing.finrank_right_eq ℤ ℚ T).trans ?_
    convert! localized using 2
  rw [← eqrank]
  by_cases hfinite : Module.Finite ℚ T
  · apply even_rank_of_i ((Module.End.baseChangeHom ℤ ℚ A) j)
    have hc := congrArg (Module.End.baseChangeHom ℤ ℚ A) hj
    simpa only [map_mul,map_neg,map_one] using hc
  · rw [Module.finrank_of_not_finite hfinite]
    exact Even.zero

private theorem analytic_reflect {g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g (conj w)) :
    AnalyticAt ℂ (fun z => conj (g (conj z))) w := by
  rw [analyticAt_iff_eventually_differentiableAt] at hg ⊢
  have ht := (Complex.continuous_conj.continuousAt (x := w)).tendsto
  filter_upwards [ht.eventually hg] with z hz
  simpa [Function.comp_def] using hz.conj_conj

private theorem tendsto_conj_punctured (c : ℝ) :
    Tendsto (conj : ℂ → ℂ) (𝓝[≠] (c : ℂ)) (𝓝[≠] (c : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (Complex.continuous_conj.continuousAt (x := (c : ℂ))).continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change conj z ≠ (c : ℂ)
    exact fun he => hz (by simpa using congrArg conj he)

/-- Conjugate Hecke factors contribute equal integer orders, including
at poles. The factorization need only hold on a punctured neighborhood. -/
theorem reflected_product_order {L F : ℂ → ℂ} {c : ℝ} {n : ℤ}
    (hL : MeromorphicAt L (c : ℂ)) (hF : MeromorphicAt F (c : ℂ))
    (hn : meromorphicOrderAt F (c : ℂ) = n)
    (hprod : L =ᶠ[𝓝[≠] (c : ℂ)] fun z => F z * conj (F (conj z))) :
    meromorphicOrderAt L (c : ℂ) = ((n+n : ℤ) : WithTop ℤ) := by
  obtain ⟨g,hg,hgn,he⟩ := (meromorphicOrderAt_eq_int_iff hF).mp hn
  apply (meromorphicOrderAt_eq_int_iff hL).mpr
  refine ⟨fun z => g z * conj (g (conj z)),hg.mul (analytic_reflect (by simpa using hg)),by simpa using hgn,?_⟩
  filter_upwards [hprod,he,(tendsto_conj_punctured c).eventually he,self_mem_nhdsWithin]
    with z hz h₁ h₂ hne
  have hzc : z - (c : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  rw [hz,h₁,h₂]
  simp only [smul_eq_mul,map_mul,map_zpow₀,map_sub,conj_conj,conj_ofReal,zpow_add₀ hzc]
  ring

/-- For a nonzero meromorphic L-function the factor cannot be the zero
germ. No separate non-vanishing assumption on the factor is needed. -/
theorem even_central_order {L F : ℂ → ℂ} {c : ℝ}
    (hL : MeromorphicAt L (c : ℂ)) (hF : MeromorphicAt F (c : ℂ))
    (hn : meromorphicOrderAt L (c : ℂ) ≠ ⊤)
    (hprod : L =ᶠ[𝓝[≠] (c : ℂ)] fun z => F z * conj (F (conj z))) :
    ∃ a : ℤ, meromorphicOrderAt L (c : ℂ) = a ∧ Even a := by
  have hnF : meromorphicOrderAt F (c : ℂ) ≠ ⊤ := by
    intro hz
    apply hn
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hprod,meromorphicOrderAt_eq_top_iff.mp hz] with z h h0
    simp [h,h0]
  obtain ⟨n,hn'⟩ := WithTop.ne_top_iff_exists.mp hnF
  exact ⟨n+n,reflected_product_order hL hF hn'.symm hprod,n,rfl⟩

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- The short model with j = 1728 when the discriminant is nonzero in characteristic zero. -/
def shortI {K : Type*} [Field K] (a : K) : WeierstrassCurve.Affine K :=
  ⟨0,0,0,a,0⟩

theorem short_discriminant {K : Type*} [Field K] (a : K) :
    (shortI a).Δ = -64 * a^3 := by
  simp only [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,shortI]
  ring

theorem short_elliptic {K : Type*} [Field K] [CharZero K] {a : K} (ha : a ≠ 0) :
    (shortI a).IsElliptic := by
  constructor
  rw [short_discriminant,isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha)

theorem short_j {K : Type*} [Field K] [CharZero K] (a : K) [(shortI a).IsElliptic] :
    (shortI a).j = 1728 := by
  have h := (shortI a).c_relation
  have hc : (shortI a).c₆ = 0 := by simp [c₆,b₂,b₄,b₆,shortI]
  rw [hc,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  have hn : (shortI a).Δ ≠ 0 := (shortI a).isUnit_Δ.ne_zero
  rw [j,← h,← coe_Δ',mul_left_comm]
  simp [hn]

section Short
variable {K : Type*} [Field K] [DecidableEq K] (a i : K) (hi : i^2 = -1)
include hi

omit [DecidableEq K] in
private theorem unit_ne_zero : i ≠ 0 := fun h => by simp [h] at hi

omit [DecidableEq K] in
private theorem rotate_nonsingular [(shortI a).IsElliptic] {x y : K}
    (h : (shortI a).Nonsingular x y) : (shortI a).Nonsingular (-x) (i*y) := by
  obtain he := (equation_iff ..).mp h.1
  apply equation_iff_nonsingular.mp
  rw [equation_iff]
  simp [shortI] at he ⊢
  rw [mul_pow,hi,he]
  ring

private def rotate [(shortI a).IsElliptic] : (shortI a).Point → (shortI a).Point
  | .zero => .zero
  | .some x y h => .some (-x) (i*y) (rotate_nonsingular a i hi h)

omit [DecidableEq K] in
private theorem rotated_neg (x₁ x₂ y₁ y₂ : K) :
    (-x₁ = -x₂ ∧ i*y₁ = (shortI a).negY (-x₂) (i*y₂)) ↔
    (x₁ = x₂ ∧ y₁ = (shortI a).negY x₂ y₂) := by
  simp [shortI,negY,← mul_neg,unit_ne_zero i hi]

private theorem rotated_slope (x₁ x₂ y₁ y₂ : K) :
    (shortI a).slope (-x₁) (-x₂) (i*y₁) (i*y₂) = -i * (shortI a).slope x₁ x₂ y₁ y₂ := by
  have inv : i⁻¹ = -i := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hi
  simp only [Affine.slope,shortI,negY,zero_mul,sub_zero,neg_inj,← mul_neg,
    mul_right_inj' (unit_ne_zero i hi),neg_sq]
  split_ifs <;> try simp only [mul_zero,zero_mul]
  all_goals simp only [← mul_sub,neg_sub_neg,div_eq_mul_inv,mul_inv_rev,inv,
    show x₂-x₁ = -(x₁-x₂) by ring,inv_neg]
  all_goals ring

omit [DecidableEq K] in
private theorem rotated_x (x₁ x₂ m : K) :
    (shortI a).addX (-x₁) (-x₂) (-i*m) = -((shortI a).addX x₁ x₂ m) := by
  simp only [addX,shortI,zero_mul,add_zero,sub_zero,mul_pow,neg_sq,hi]
  ring

omit [DecidableEq K] in
private theorem rotated_y (x₁ x₂ y m : K) :
    (shortI a).addY (-x₁) (-x₂) (i*y) (-i*m) = i*((shortI a).addY x₁ x₂ y m) := by
  unfold addY negAddY
  rw [rotated_x a i hi]
  simp only [negY,shortI,zero_mul,sub_zero]
  ring

/-- The action of i on the actual affine-point group, including the point at infinity. -/
noncomputable def mulI [(shortI a).IsElliptic] : (shortI a).Point →+ (shortI a).Point where
  toFun := rotate a i hi
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁,y₁,h₁⟩) (_ | ⟨x₂,y₂,h₂⟩)
    any_goals rfl
    by_cases h : x₁ = x₂ ∧ y₁ = (shortI a).negY x₂ y₂
    · have h' := (rotated_neg a i hi _ _ _ _).mpr h
      rw [add_of_Y_eq h.1 h.2]
      exact (add_of_Y_eq h'.1 h'.2).symm
    · have h' := (rotated_neg a i hi _ _ _ _).not.mpr h
      rw [add_some h]
      change _ = Point.some _ _ _ + Point.some _ _ _
      rw [add_some h']
      simp only [rotate,rotated_slope a i hi,rotated_x a i hi,rotated_y a i hi]

theorem mulI_squared [(shortI a).IsElliptic] (P : (shortI a).Point) :
    mulI a i hi (mulI a i hi P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.some (- -x) (i*(i*y)) _ = -Point.some x y h
    rw [Point.neg_some,Point.some.injEq]
    simp [shortI,negY,← mul_assoc,← sq,hi]

theorem short_even_rank [(shortI a).IsElliptic] : Even (Module.finrank ℤ (shortI a).Point) :=
  even_integral_rank (mulI a i hi) (mulI_squared a i hi)

end Short

/-- A right-half-plane factorization by an entire nonzero Hecke factor suffices
for the exact central parity conclusion of the registered problem on this family. -/
theorem short_parity_of_factorization {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (a i : K) (hi : i^2 = -1) [(shortI a).IsElliptic] {L F : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (shortI a) L)
    (hF : ∀ z, AnalyticAt ℂ F z) (hn : ∃ z, F z ≠ 0)
    (hprod : ∀ z : ℂ, 3 / 2 < z.re → (shortI a).LSeries z = F z * conj (F (conj z))) :
    ∃ k : ℤ, meromorphicOrderAt L 1 = k ∧
      k % 2 = (Module.finrank ℤ (shortI a).Point : ℤ) % 2 := by
  have hother : HasseWeil.HasMeromorphicContinuation (shortI a)
      (fun z => F z * conj (F (conj z))) :=
    ⟨fun z => ((hF z).mul (analytic_reflect (hF _))).meromorphicAt,
     fun z hz => (hprod z hz).symm⟩
  obtain ⟨w,hw⟩ := hn
  have hw0 : meromorphicOrderAt F w = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hF w).meromorphicAt).mp
      ⟨F w,hw,(hF w).continuousAt.continuousWithinAt.tendsto⟩
  have hm : Meromorphic F := fun z => (hF z).meromorphicAt
  have hfinite := hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp
    ⟨w,by simp [hw0]⟩ (1 : ℂ)
  obtain ⟨n,hn'⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hord := reflected_product_order (c := (1 : ℝ)) (L := L) (F := F)
    (by simpa using hL.1 1) (by simpa using hm 1) (by simpa using hn'.symm)
    (by simpa using hL.unique hother 1)
  obtain ⟨m,hm'⟩ := short_even_rank a i hi
  refine ⟨n+n,by simpa using hord,?_⟩
  rw [hm']
  push_cast
  omega


#print axioms short_parity_of_factorization
#print axioms short_discriminant
#print axioms short_elliptic
#print axioms short_j
#print axioms short_even_rank
#print axioms mulI_squared
#print axioms even_rank_of_i
#print axioms even_integral_rank
#print axioms reflected_product_order
#print axioms even_central_order

end BSDCMParity
