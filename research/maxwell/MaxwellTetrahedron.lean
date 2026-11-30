import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture
import Mathlib

/-! Equilibria for a tetrahedron of signed Coulomb charges and balanced
equilibria after a fifth site is added. An equilibrium is balanced when
the signed inverse-cube weights sum to zero. A five-site balanced equilibrium
fixes their ratios by affine dependence. These ratios fix the distances to
the vertices up to a common factor. Two points with proportional distances
to a tetrahedron coincide or form an inverse pair in its circumsphere.

The resulting bound of two is sharp for five cospherical sites in affine
general position. With the fifth site off the circumsphere the bound is one.
These results concern the polynomial-bound variant in the formalization of
Arathoon, Ball and Kvalheim (https://arxiv.org/abs/2607.27197).
The force/gradient bridge is from the project's polynomial_bound.R1 reduction
by @Alewawa, adapting the three-charge reduction by @brandonyee-cs.
Barycentric elimination: @speech115. -/
noncomputable section
namespace MaxwellTetrahedron
open Arxiv.«2607.27197» InnerProductSpace
open scoped RealInnerProductSpace Gradient BigOperators
abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma charge_hasGradient (q : ℝ) (a x : (EuclideanSpace ℝ (Fin 3))) (hxa : x ≠ a) :
    HasGradientAt (fun y : (EuclideanSpace ℝ (Fin 3)) => q / dist y a) ((-q / ‖x-a‖^3) • (x-a)) x := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hs : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  have hd : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => ‖y-a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x := by
    convert! hs.sqrt (pow_ne_zero 2 hn) using 1
    · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
    · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      field_simp
      norm_num
  have hi := ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hi using 1
  ext v
  simp [div_eq_mul_inv, toDual_apply_apply, smul_smul]
  field_simp [hn]
  simp

private lemma potential_hasGradient {n : ℕ} (q : Fin n → ℝ) (a : Fin n → (EuclideanSpace ℝ (Fin 3))) (x : (EuclideanSpace ℝ (Fin 3))) (hx : x ∉ Set.range a) :
    HasGradientAt (Arxiv.«2607.27197».potential q a) (-((∑ j, (q j / ‖x - a j‖^3) • (x - a j)))) x := by
  have hn (j : Fin n) : x ≠ a j := fun h => hx ⟨j, h.symm⟩
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hf : Arxiv.«2607.27197».potential q a = fun y => ∑ j, q j / dist y (a j) := rfl
  rw [hf]
  have := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (charge_hasGradient (q j) (a j) x (hn j)).hasFDerivAt)
  have key : (toDual ℝ (EuclideanSpace ℝ (Fin 3))) (-((∑ j, (q j / ‖x - a j‖^3) • (x - a j)))) =
      ∑ i, (toDual ℝ (EuclideanSpace ℝ (Fin 3))) ((-q i / ‖x - a i‖ ^ 3) • (x - a i)) := by
    rw [← Finset.sum_neg_distrib, map_sum]
    simp only [neg_div, neg_smul]
  rw [key]
  exact this

private lemma mem_equilibria_iff {n : ℕ} (q : Fin n → ℝ) (a : Fin n → (EuclideanSpace ℝ (Fin 3))) (x : (EuclideanSpace ℝ (Fin 3))) :
    x ∈ Arxiv.«2607.27197».equilibria q a ↔ x ∉ Set.range a ∧ (∑ j, (q j / ‖x - a j‖^3) • (x - a j)) = 0 := by
  constructor
  · rintro ⟨hx, hg⟩
    refine ⟨hx, ?_⟩
    have := (potential_hasGradient q a x hx).gradient
    rw [hg] at this
    exact neg_eq_zero.mp this.symm
  · rintro ⟨hx, hg⟩
    refine ⟨hx, ?_⟩
    rw [(potential_hasGradient q a x hx).gradient, hg, neg_zero]



/-- Four sites that span affine three-space form a tetrahedral basis. -/
def tetra (a : Fin 4 → E) (h : affineSpan ℝ (Set.range a) = ⊤) :
    AffineBasis (Fin 4) ℝ E where
  toFun := a
  tot' := h
  ind' := by
    apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ a (show Fintype.card (Fin 4) = 3+1 by decide)).mpr
    rw [← direction_affineSpan, h]
    rw [AffineSubspace.direction_top, finrank_top]
    exact finrank_euclideanSpace_fin

/-- Barycentric coordinates diagonalize the linear force equation in the weights. -/
theorem force_iff (b : AffineBasis (Fin 4) ℝ E) (w : Fin 4 → ℝ) (x : E) :
    (∑ i, w i • (x-b i)) = 0 ↔ ∀ i, w i = (∑ j, w j)*b.coord i x := by
  rw [show (∑ i, w i • (x-b i)) = (∑ i, w i) • x - ∑ i, w i • b i by
    simp only [smul_sub,Finset.sum_sub_distrib,Finset.sum_smul]]
  rw [sub_eq_zero]
  have hs := b.sum_coord_apply_eq_one x
  have hb := b.linear_combination_coord_eq_self x
  constructor
  · intro h
    let z := fun i => w i - (∑ j, w j)*b.coord i x
    have h0 : ∑ i, z i = 0 := by simp [z,Finset.sum_sub_distrib,← Finset.mul_sum,hs]
    have h1 : ∑ i, z i • b i = 0 := by
      simp only [z, sub_smul,Finset.sum_sub_distrib,mul_smul,← Finset.smul_sum,hb,h,sub_self]
    intro i
    exact sub_eq_zero.mp (b.ind.eq_zero_of_sum_eq_zero h0 h1 i (Finset.mem_univ i))
  · intro h
    calc
      _ = (∑ i, w i) • (∑ j, b.coord j x • b j) := by rw [hb]
      _ = _ := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [← mul_smul,← h i])

def radius (b : AffineBasis (Fin 4) ℝ E) (x : E) (i : Fin 4) := ‖x-b i‖
def chargeRay (b : AffineBasis (Fin 4) ℝ E) (x : E) (i : Fin 4) :=
  b.coord i x * radius b x i ^ 3

/-- Away from the sites the charges giving equilibrium at x form exactly one line. -/
theorem equilibrium_iff_charge_ray (b : AffineBasis (Fin 4) ℝ E) (q : Fin 4 → ℝ)
    (x : E) (hx : x ∉ Set.range b) :
    x ∈ equilibria q b ↔ ∃ t : ℝ, ∀ i, q i = t * chargeRay b x i := by
  have hr (i : Fin 4) : radius b x i ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hx ⟨i,h.symm⟩))
  rw [mem_equilibria_iff, and_iff_right hx, force_iff]
  change (∀ i, q i / radius b x i ^ 3 = _ ) ↔ _
  constructor
  · intro h
    refine ⟨∑ j, q j / radius b x j ^ 3,fun i => ?_⟩
    simpa only [chargeRay,radius,mul_assoc] using (div_eq_iff (pow_ne_zero 3 (hr i))).mp (h i)
  · rintro ⟨t,ht⟩
    have he (i : Fin 4) : q i / radius b x i ^ 3 = t*b.coord i x := by
      rw [ht, chargeRay, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 3 (hr i))]
    simpa only [radius] using (show ∀ i, q i / radius b x i ^ 3 =
      (∑ j, q j / radius b x j ^ 3) * b.coord i x by
        simp_rw [he,← Finset.mul_sum,b.sum_coord_apply_eq_one,mul_one]; trivial)

/-- Simultaneously changing all signs preserves the sign chamber.
Squaring leaves three independent equalities, and the inequalities recover
the original signs. Index zero supplies the reference. -/
theorem sign_and_squares (b : AffineBasis (Fin 4) ℝ E) (q : Fin 4 → ℝ)
    (hq : ∀ i, q i ≠ 0) (x : E) (hx : x ∉ Set.range b) :
    x ∈ equilibria q b ↔
      b.coord 0 x ≠ 0 ∧ ∀ i,
        0 < (q i * b.coord i x)*(q 0*b.coord 0 x) ∧
        (q i)^2*(b.coord 0 x)^2*(radius b x 0 ^ 2)^3 =
        (q 0)^2*(b.coord i x)^2*(radius b x i ^ 2)^3 := by
  have hr (i : Fin 4) : 0 < radius b x i :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hx ⟨i,h.symm⟩))
  rw [equilibrium_iff_charge_ray b q x hx]
  constructor
  · rintro ⟨t,ht⟩
    have ht0 : t ≠ 0 := by intro h; exact hq 0 (by simp [ht 0,h])
    have hc (i : Fin 4) : b.coord i x ≠ 0 := by
      intro h; exact hq i (by rw [ht i]; simp [chargeRay,h])
    refine ⟨hc 0,fun i => ⟨?_,?_⟩⟩
    · rw [ht i,ht 0,chargeRay,chargeRay]
      have hri := hr i
      have hr0 := hr 0
      calc
        _ = t^2*(b.coord i x)^2*(b.coord 0 x)^2*(radius b x i)^3*(radius b x 0)^3 := by ring
        _ > 0 := mul_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero ht0) (sq_pos_of_ne_zero (hc i))) (sq_pos_of_ne_zero (hc 0))) (pow_pos hri 3)) (pow_pos hr0 3)
    · simp only [ht i,ht 0,chargeRay]; ring
  · rintro ⟨hc,H⟩
    let t := q 0 / chargeRay b x 0
    refine ⟨t,fun i => ?_⟩
    have h0 : chargeRay b x 0 ≠ 0 := mul_ne_zero hc (pow_ne_zero 3 (hr 0).ne')
    suffices he : q i * chargeRay b x 0 = q 0 * chargeRay b x i by
      dsimp [t]; field_simp [h0]; linarith
    have hs : (q i * chargeRay b x 0)^2 = (q 0 * chargeRay b x i)^2 := by
      convert (H i).2 using 1 <;> unfold chargeRay <;> ring
    have hp : 0 < (q i * chargeRay b x 0)*(q 0 * chargeRay b x i) := by
      calc
        _ = ((q i*b.coord i x)*(q 0*b.coord 0 x))*((radius b x 0)^3*(radius b x i)^3) := by unfold chargeRay; ring
        _ > 0 := mul_pos (H i).1 (mul_pos (pow_pos (hr 0) _) (pow_pos (hr i) _))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact h
    · nlinarith [sq_nonneg (q 0 * chargeRay b x i)]

/-- Any two points with proportional distances to all four vertices are the
same point or are inverses in the circumsphere. -/
theorem distance_fiber (b : AffineBasis (Fin 4) ℝ E) {c : E} {R : ℝ}
    (hc : ∀ i, ‖b i-c‖ = R) {x y : E} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ i, ‖y-b i‖^2 = k*‖x-b i‖^2) :
    y-c = k • (x-c) ∧ (y=x ∨ y=c+(R^2/‖x-c‖^2) • (x-c)) := by
  let v := (y-c) - k • (x-c)
  let D := ‖y-c‖^2-k*‖x-c‖^2+(1-k)*R^2
  have expand (z a : E) : ‖z-a‖^2 =
      ‖z-c‖^2-2*⟪z-c,a-c⟫+‖a-c‖^2 := by
    rw [← norm_sub_sq_real,sub_sub_sub_cancel_right]
  have HB (i : Fin 4) : 2*⟪v,b i-c⟫ = D := by
    have he := h i
    rw [expand y,expand x,hc] at he
    simp only [v,D,inner_sub_left,real_inner_smul_left] at he ⊢
    linarith
  have H (z : E) : 2*⟪v,z-c⟫ = D := by
    have hz : ∑ i, b.coord i z • (b i-c) = z-c := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        b.linear_combination_coord_eq_self,b.sum_coord_apply_eq_one,one_smul]
    calc
      _ = ∑ i, b.coord i z * (2*⟪v,b i-c⟫) := by
        nth_rw 1 [← hz]
        rw [inner_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_right]; ring
      _ = D := by simp only [HB, ← Finset.sum_mul,b.sum_coord_apply_eq_one, one_mul]
  have hD : D=0 := by simpa using (H c).symm
  have hv : v=0 := by
    have h' := H (v+c)
    rw [add_sub_cancel_right,hD] at h'
    exact inner_self_eq_zero.mp (by linarith : ⟪v,v⟫ = 0)
  have he : y-c = k • (x-c) := sub_eq_zero.mp hv
  refine ⟨he,?_⟩
  by_cases hx : x=c
  · left; rw [hx,sub_self,smul_zero] at he; exact (sub_eq_zero.mp he).trans hx.symm
  have hz : ‖x-c‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  change ‖y-c‖^2 - k*‖x-c‖^2 + (1-k)*R^2 = 0 at hD
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk] at hD
  have hfac : (k-1)*(k*‖x-c‖^2-R^2)=0 := by linarith only [hD]
  rcases mul_eq_zero.mp hfac with h1|h2
  · left; rw [sub_eq_zero.mp h1,one_smul] at he; exact sub_left_inj.mp he
  · right
    have hkr := (eq_div_iff hz).mpr (sub_eq_zero.mp h2)
    rw [← hkr,← he]; abel

def sites (b : AffineBasis (Fin 4) ℝ E) (p : E) : Fin 5 → E := Fin.cons p b
def balanced (b : AffineBasis (Fin 4) ℝ E) (p : E) (q : Fin 5 → ℝ) : Set E :=
  {x | x ∈ equilibria q (sites b p) ∧ ∑ i, q i / ‖x-sites b p i‖^3 = 0}

/-- At a balanced equilibrium the weights give the unique affine dependence
of the five sites, including the coefficient at the distinguished site p. -/
theorem circuit_weights {b : AffineBasis (Fin 4) ℝ E} {p x : E} {q : Fin 5 → ℝ}
    (hx : x ∈ balanced b p q) (i : Fin 4) :
    q i.succ / ‖x-b i‖^3 = -(q 0 / ‖x-p‖^3) * b.coord i p := by
  obtain ⟨he,hs⟩ := hx
  have hf := ((mem_equilibria_iff _ _ _).mp he).2
  let w := fun i : Fin 4 => q i.succ / ‖x-b i‖^3
  let t := q 0 / ‖x-p‖^3
  rw [Fin.sum_univ_succ] at hs hf
  change t + ∑ i, w i = 0 at hs
  change t • (x-p) + ∑ i, w i • (x-b i) = 0 at hf
  have hw : ∑ i, w i = -t := by linarith
  have to_p : ∑ i, w i • (p-b i) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw,neg_smul] at hf ⊢
    abel_nf at hf ⊢
    linear_combination (norm := module) hf
  simpa only [hw] using (force_iff b w p).mp to_p i

private theorem radii_proportional {b : AffineBasis (Fin 4) ℝ E} {p x y : E} {q : Fin 5 → ℝ}
    (hq : ∀ j, q j ≠ 0) (hx : x ∈ balanced b p q) (hy : y ∈ balanced b p q) :
    ∀ i, ‖y-b i‖ = (‖y-p‖/‖x-p‖)*‖x-b i‖ := by
  have hp {z : E} (hz : z ∈ balanced b p q) (j : Fin 5) : ‖z-sites b p j‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hz.1.1 ⟨j,h.symm⟩))
  intro i
  have H {z : E} (hz : z ∈ balanced b p q) :
      q i.succ * ‖z-p‖^3 = -(q 0 * b.coord i p)*‖z-b i‖^3 := by
    have H := circuit_weights hz i
    have hp0 : ‖z-p‖ ≠ 0 := hp hz 0
    have hpi : ‖z-b i‖ ≠ 0 := hp hz i.succ
    field_simp [hp0,hpi] at H
    linarith only [H]
  have hh : (‖y-b i‖ * ‖x-p‖)^3 = (‖y-p‖ * ‖x-b i‖)^3 := by
    apply mul_left_cancel₀ (hq i.succ)
    linear_combination (‖y-b i‖^3)*(H hx) - (‖x-b i‖^3)*(H hy)
  have hh' := (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hh
  have hp0 : ‖x-p‖ ≠ 0 := hp hx 0
  field_simp [hp0]
  linarith only [hh']

/-- With a tetrahedral base and a fifth nonzero charge there are at most
two balanced equilibria, without any nondegeneracy assumption. -/
theorem five_balanced_bound (b : AffineBasis (Fin 4) ℝ E) (p : E) (q : Fin 5 → ℝ)
    (hq : ∀ j, q j ≠ 0) : (balanced b p q).encard ≤ 2 := by
  classical
  rcases (balanced b p q).eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  let s : Affine.Simplex ℝ E 3 := ⟨b,b.ind⟩
  let c := s.circumcenter
  let R := s.circumradius
  have hc (i : Fin 4) : ‖b i-c‖ = R := by
    simpa only [dist_eq_norm] using s.dist_circumcenter_eq_circumradius i
  have sub : balanced b p q ⊆ {x,c+(R^2/‖x-c‖^2) • (x-c)} := by
    intro y hy
    let k := (‖y-p‖/‖x-p‖)^2
    have H (i : Fin 4) : ‖y-b i‖^2 = k*‖x-b i‖^2 := by
      rw [radii_proportional hq hx hy i,mul_pow]
    exact (distance_fiber b hc (sq_nonneg _) H).2
  exact (Set.encard_le_encard sub).trans (by
    have h := Set.encard_insert_le ({c+(R^2/‖x-c‖^2) • (x-c)} : Set E) x
    norm_num at h ⊢
    exact h)

/-- If the extra site is off the circumsphere, the inversion alternative
is impossible: proportional squared distances would force it onto that sphere. -/
theorem five_off_sphere (b : AffineBasis (Fin 4) ℝ E) (p c : E) (R : ℝ)
    (hc : ∀ i, ‖b i-c‖ = R) (hp : ‖p-c‖ ≠ R) (q : Fin 5 → ℝ)
    (hq : ∀ i, q i ≠ 0) : (balanced b p q).encard ≤ 1 := by
  apply Set.encard_le_one_iff.mpr
  intro x y hx hy
  let k := (‖y-p‖/‖x-p‖)^2
  have h (i : Fin 4) : ‖y-b i‖^2 = k*‖x-b i‖^2 := by
    rw [radii_proportional hq hx hy i,mul_pow]
  have he : y-c = k • (x-c) := (distance_fiber b hc (sq_nonneg _) h).1
  have hxp : ‖x-p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun e => hx.1.1 ⟨0,e.symm⟩))
  have hp' : ‖y-p‖^2 = k*‖x-p‖^2 := by dsimp [k]; field_simp
  have defect (z : E) (hz : ‖y-z‖^2 = k*‖x-z‖^2) :
      ‖y-c‖^2 - k*‖x-c‖^2 + (1-k)*‖z-c‖^2 = 0 := by
    have expand (a : E) : ‖a-z‖^2 = ‖a-c‖^2-2*⟪a-c,z-c⟫+‖z-c‖^2 := by
      rw [← norm_sub_sq_real,sub_sub_sub_cancel_right]
    rw [expand y,expand x] at hz
    rw [he,real_inner_smul_left] at hz
    rw [he]
    linarith only [hz]
  have h1 := defect p hp'
  have h2 := defect (b 0) (h 0)
  rw [hc] at h2
  have hh : (1-k)*(‖p-c‖^2-R^2)=0 := by linarith only [h1,h2]
  have hR : 0 ≤ R := hc 0 ▸ norm_nonneg _
  have hne := mt (pow_left_inj₀ (norm_nonneg _) hR (by decide : 2 ≠ 0)).mp hp
  have hk : k=1 := by have := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne); linarith
  rw [hk,one_smul] at he
  exact (sub_left_inj.mp he).symm

/-- Sharpness. If the fifth site is on the circumsphere and in no face
plane, prescribed inverse points away from the sphere and its centre can
be realized as the two balanced equilibria by choosing the signed charges. -/
theorem realize_inverse_pair (b : AffineBasis (Fin 4) ℝ E) (p c x : E) {R : ℝ}
    (hR : 0 < R) (hc : ∀ i, dist (b i) c = R) (hp : dist p c = R)
    (hface : ∀ i, b.coord i p ≠ 0) (hxc : x ≠ c) (hxs : dist x c ≠ R) :
    ∃ q : Fin 5 → ℝ, (∀ i, q i ≠ 0) ∧
      balanced b p q = {x,EuclideanGeometry.inversion c R x} ∧
      (balanced b p q).encard = 2 := by
  classical
  let a := sites b p
  let u : Fin 5 → ℝ := Fin.cons 1 (fun i => -b.coord i p)
  have h0 : ∑ i, u i = 0 := by
    rw [Fin.sum_univ_succ]; change 1+(∑ i, -b.coord i p)=0
    rw [Finset.sum_neg_distrib,b.sum_coord_apply_eq_one]; norm_num
  have h1 : ∑ i, u i • a i = 0 := by
    rw [Fin.sum_univ_succ]; change (1:ℝ) • p + (∑ i, (-b.coord i p) • b i)=0
    simp only [one_smul,neg_smul,Finset.sum_neg_distrib,b.linear_combination_coord_eq_self,add_neg_cancel]
  have ha (i : Fin 5) : dist (a i) c = R := Fin.cases hp hc i
  have hpos (i : Fin 5) : 0 < ‖x-a i‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hxs (h ▸ ha i)))
  let q := fun i => u i * ‖x-a i‖^3
  have hq (i : Fin 5) : q i ≠ 0 := by
    have hu : u i ≠ 0 := Fin.cases (by norm_num : (1:ℝ) ≠ 0) (fun j => neg_ne_zero.mpr (hface j)) i
    exact mul_ne_zero hu (pow_ne_zero _ (hpos i).ne')
  have realizes (z : E) (s : ℝ) (hs : 0 < s)
      (hz : ∀ i, ‖z-a i‖ = s*‖x-a i‖) : z ∈ balanced b p q := by
    have hout : z ∉ Set.range a := by
      rintro ⟨i,hi⟩
      have h := hz i
      rw [← hi,sub_self,norm_zero] at h
      exact (mul_pos hs (hpos i)).ne' h.symm
    have wt (i : Fin 5) : q i / ‖z-a i‖^3 = (s^3)⁻¹ * u i := by
      rw [hz]; dsimp [q]; field_simp [(hpos i).ne',hs.ne']
    have hsum : ∑ i, q i / ‖z-a i‖^3 = 0 := by simp only [wt,← Finset.mul_sum,h0,mul_zero]
    refine ⟨(mem_equilibria_iff q a z).mpr ⟨hout,?_⟩,hsum⟩
    simp only [smul_sub, Finset.sum_sub_distrib,← Finset.sum_smul,h0,zero_smul,
      wt,mul_smul,← Finset.smul_sum,h1,smul_zero,sub_self]
  let y := EuclideanGeometry.inversion c R x
  have hx := realizes x 1 zero_lt_one (by simp)
  have hd := dist_pos.mpr hxc
  have hy := realizes y (R / dist x c) (div_pos hR hd) (by
    intro i
    have hai : a i ≠ c := dist_ne_zero.mp (by rw [ha]; exact hR.ne')
    have h := EuclideanGeometry.dist_inversion_mul_dist_center_eq (R:=R) hxc hai
    rw [EuclideanGeometry.inversion_of_mem_sphere (Metric.mem_sphere.mpr (ha i)), ha] at h
    change dist y (a i)*dist x c = dist x (a i)*R at h
    rw [← dist_eq_norm, ← dist_eq_norm]
    field_simp [hd.ne']; linarith only [h])
  have hyx : y ≠ x := by
    intro h
    have hs := EuclideanGeometry.dist_inversion_center c x R
    change dist y c = _ at hs
    rw [h,eq_div_iff hd.ne'] at hs
    exact hxs (by nlinarith [hd,hR])
  have hsub : ({x,y} : Set E) ⊆ balanced b p q := by
    intro z hz
    rcases hz with h|h
    · exact h ▸ hx
    · exact (Set.mem_singleton_iff.mp h) ▸ hy
  have hc2 : ({x,y} : Set E).encard = 2 := Set.encard_pair hyx.symm
  have hle := five_balanced_bound b p q hq
  have hge := Set.encard_le_encard hsub
  have he : (balanced b p q).encard = 2 := le_antisymm hle (hc2 ▸ hge)
  refine ⟨q,hq,?_,he⟩
  exact ((Set.finite_singleton y).insert x |>.eq_of_subset_of_encard_le hsub (he.trans hc2.symm).le).symm

#print axioms realize_inverse_pair
#print axioms five_off_sphere
#print axioms distance_fiber
#print axioms five_balanced_bound
#print axioms equilibrium_iff_charge_ray
#print axioms sign_and_squares
end MaxwellTetrahedron
