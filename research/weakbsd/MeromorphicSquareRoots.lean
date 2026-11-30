import Mathlib
import FormalConjectures.Wikipedia.HasseWeil

/-!
# Square roots of complex meromorphic functions

Orders and equality at a pole are understood on punctured neighborhoods.
This convention also allows representatives with arbitrary isolated values.
-/

open Filter Set Metric
open scoped Topology

namespace MeromorphicSquareRoots

/-- An analytic unit has a local analytic square root taking a specified value. -/
theorem unit_root {u : ℂ → ℂ} {c a : ℂ} (hu : AnalyticAt ℂ u c)
    (h0 : u c ≠ 0) (ha : a ^ 2 = u c) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v c ∧ v c = a ∧ ∀ z, v z ^ 2 = u z := by
  let h := fun z => u z / u c
  have hh : AnalyticAt ℂ h c := hu.div analyticAt_const h0
  have hc : h c = 1 := div_self h0
  let v := fun z => a * (h z ^ ((2 : ℂ)⁻¹))
  have hv : AnalyticAt ℂ v c :=
    analyticAt_const.mul (hh.cpow analyticAt_const (by rw [hc]; simp))
  refine ⟨v, hv, by simp [v, hc], fun z => ?_⟩
  dsimp [v]
  rw [mul_pow, ha]
  have hr : (h z ^ ((2 : ℂ)⁻¹)) ^ 2 = h z := by
    simp
  rw [hr]
  dsimp [h]
  field_simp

/-- A finite signed order, positive or negative, is even exactly when the germ
is a meromorphic square. -/
theorem germ_square_iff {f : ℂ → ℂ} {c : ℂ} {m : ℤ} (hf : MeromorphicAt f c)
    (hm : meromorphicOrderAt f c = m) :
    (∃ v : ℂ → ℂ, MeromorphicAt v c ∧ v ^ 2 =ᶠ[𝓝[≠] c] f) ↔ Even m := by
  constructor
  · rintro ⟨v, hv, hsq⟩
    have he := (meromorphicOrderAt_congr hsq).trans hm
    rw [meromorphicOrderAt_pow hv] at he
    cases ho : meromorphicOrderAt v c with
    | top => simp [ho] at he
    | coe k =>
      rw [ho] at he
      have h : (2 : ℤ) * k = m := WithTop.coe_injective he
      exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨u, hu, h0, hfu⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hm
    obtain ⟨v, hv, _, hsv⟩ := unit_root hu h0
      (Complex.cpow_nat_inv_pow (u c) (n := 2) (by decide))
    let g := fun z => (z - c) ^ k * v z
    have hg : MeromorphicAt g c := by dsimp [g]; fun_prop (disch := assumption)
    refine ⟨g, hg, ?_⟩
    filter_upwards [hfu, self_mem_nhdsWithin] with z hz hzc
    change ((z - c) ^ k * v z) ^ 2 = f z
    rw [hz, smul_eq_mul, mul_pow, hsv, zpow_add₀ (sub_ne_zero.mpr hzc)]
    ring

/-- A continuous square root of a nonvanishing analytic function on an open
set is automatically analytic there. -/
theorem analytic_unit_root {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u U) (h0 : ∀ z ∈ U, u z ≠ 0) :
    ∃ v : ℂ → ℂ, AnalyticOnNhd ℂ v U ∧ ∀ z, v z ^ 2 = u z := by
  have hne : 0 ∉ u '' U := by rintro ⟨z, hz, h⟩; exact h0 z hz h
  obtain ⟨v, hvc, hv⟩ := Complex.exists_continuousOn_pow_eq hsc hU hu.continuousOn hne two_ne_zero
  refine ⟨v, fun c hc => ?_, hv⟩
  obtain ⟨w, hw, hwc, hws⟩ := unit_root (hu c hc) (h0 c hc) (hv c)
  apply hw.congr
  have hvc0 : v c ≠ 0 := by intro h; exact h0 c hc (by rw [← hv, h]; norm_num)
  have hsum : w c + v c ≠ 0 := by rw [hwc]; exact fun h => hvc0 (by linear_combination h / 2)
  filter_upwards [(hw.continuousAt.add (hvc.continuousAt (hU.mem_nhds hc))).eventually_ne hsum]
    with z h
  have hh : (w z - v z) * (w z + v z) = 0 := by linear_combination hws z - hv z
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right h)

private def RootOn (U : Set ℂ) (f v : ℂ → ℂ) : Prop :=
  MeromorphicNFOn v U ∧ ∀ c ∈ U, v ^ 2 =ᶠ[𝓝[≠] c] f

/-- Split off half of the signed divisor before taking the root of the
nonvanishing analytic unit on a simply connected domain. -/
private theorem root_on_domain {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    {f : ℂ → ℂ} (hf : MeromorphicOn f U)
    (hord : ∀ c ∈ U, ∃ k : ℤ, meromorphicOrderAt f c = ((k + k : ℤ) : WithTop ℤ))
    (hfin : (MeromorphicOn.divisor f U).support.Finite) : ∃ v, RootOn U f v := by
  classical
  let D := MeromorphicOn.divisor f U
  let d := fun z => D z / 2
  have hD : ∀ z, D z = d z * (2 : ℤ) := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨k, hk⟩ := hord z hz
      have h := hf.divisor_apply hz
      rw [hk] at h
      change D z = (k + k : ℤ) at h
      dsimp [d]
      omega
    · have h : D z = 0 := by simp [D, hz]
      simp [d, h]
  have hdfin : (Function.support d).Finite := hfin.subset (by
    intro z hz
    change D z ≠ 0
    change d z ≠ 0 at hz
    intro h
    exact hz (by simp [d, h]))
  let R : ℂ → ℂ := ∏ᶠ u : ℂ, (· - u) ^ d u
  have hR : MeromorphicOn R U := (Function.FactorizedRational.meromorphicNFOn d U).meromorphicOn
  have hR2 : R ^ 2 = ∏ᶠ u : ℂ, (· - u) ^ D u := by
    have hmul : Function.HasFiniteMulSupport (fun u : ℂ => (· - u) ^ d u) := by
      simpa only [Function.HasFiniteMulSupport, Function.FactorizedRational.mulSupport] using hdfin
    rw [show R = ∏ᶠ u : ℂ, (· - u) ^ d u from rfl, finprod_pow hmul]
    congr 1
    funext u
    rw [hD u, zpow_mul]
    simp
  obtain ⟨u, hu, hu0, heq⟩ := hf.extract_zeros_poles (fun z => by
    obtain ⟨k, hk⟩ := hord z z.property
    rw [hk]; exact WithTop.coe_ne_top) hfin
  obtain ⟨w, hw, hw2⟩ := analytic_unit_root hU hsc hu (fun z hz => hu0 ⟨z,hz⟩)
  let g := R * w
  have hg : MeromorphicOn g U := hR.mul hw.meromorphicOn
  refine ⟨toMeromorphicNFOn g U, meromorphicNFOn_toMeromorphicNFOn _ _, fun c hc => ?_⟩
  have hfg : f =ᶠ[codiscreteWithin U] g ^ 2 := by
    apply heq.trans
    apply Eventually.of_forall
    intro z
    change (∏ᶠ a : ℂ, (· - a) ^ D a) z * u z = (R z * w z) ^ 2
    rw [← hR2, mul_pow, hw2]
    rfl
  have hloc := (hf c hc).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
    ((hg c hc).pow 2) hc hU.preperfect hfg
  filter_upwards [hg.toMeromorphicNFOn_eq_self_on_nhdsNE hc, hloc] with z hz he
  change (toMeromorphicNFOn g U z) ^ 2 = f z
  rw [hz]
  exact he.symm

private theorem propagate_germ {v w : ℂ → ℂ} {U : Set ℂ} (hv : MeromorphicOn v U)
    (hw : MeromorphicOn w U) (hU : IsPreconnected U) {c : ℂ} (hc : c ∈ U)
    (heq : v =ᶠ[𝓝[≠] c] w) {y : ℂ} (hy : y ∈ U) : v =ᶠ[𝓝[≠] y] w := by
  have htop : meromorphicOrderAt (v - w) c = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (heq.mono fun z hz => sub_eq_zero.mpr hz)
  have hytop : meromorphicOrderAt (v - w) y = ⊤ := by
    by_contra hny
    exact ((hv.sub hw).meromorphicOrderAt_ne_top_of_isPreconnected hU hy hc hny) htop
  exact (meromorphicOrderAt_eq_top_iff.mp hytop).mono fun z hz => sub_eq_zero.mp hz

/-- A normalized meromorphic function on a connected domain is determined by
its punctured germ at any one point. -/
theorem eqOn_of_germ {v w : ℂ → ℂ} {U : Set ℂ} (hv : MeromorphicNFOn v U)
    (hw : MeromorphicNFOn w U) (hU : IsPreconnected U) {c : ℂ} (hc : c ∈ U)
    (heq : v =ᶠ[𝓝[≠] c] w) : EqOn v w U := by
  intro y hy
  have hyeq := propagate_germ hv.meromorphicOn hw.meromorphicOn hU hc heq hy
  exact ((hv hy).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hw hy) |>.mp hyeq).eq_of_nhds

private theorem sign_of_square {v b f : ℂ → ℂ} {c : ℂ} (hv : MeromorphicAt v c)
    (hb : MeromorphicAt b c) (hv2 : v ^ 2 =ᶠ[𝓝[≠] c] f) (hb2 : b ^ 2 =ᶠ[𝓝[≠] c] f) :
    v =ᶠ[𝓝[≠] c] b ∨ -v =ᶠ[𝓝[≠] c] b := by
  rcases (hv.sub hb).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact Or.inl (h.mono fun z hz => sub_eq_zero.mp hz)
  · right
    filter_upwards [h, hv2.trans hb2.symm] with z hn he
    change v z ^ 2 = b z ^ 2 at he
    have hprod : (v z - b z) * (v z + b z) = 0 := by linear_combination he
    have hsum := (mul_eq_zero.mp hprod).resolve_left hn
    change -(v z) = b z
    linear_combination -hsum

private theorem disk_root {f b : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : Meromorphic f) (heven : ∀ z, ∃ k : ℤ, meromorphicOrderAt f z = ((k + k : ℤ) : WithTop ℤ))
    (hb : MeromorphicAt b c) (hb2 : b ^ 2 =ᶠ[𝓝[≠] c] f) :
    ∃ v, RootOn (ball c r) f v ∧ v =ᶠ[𝓝[≠] c] b := by
  have hc : c ∈ ball c r := mem_ball_self hr
  let : ContractibleSpace (ball c r) := (convex_ball c r).contractibleSpace ⟨c, hc⟩
  obtain ⟨v, hnf, hv2⟩ := root_on_domain isOpen_ball (show SimplyConnectedSpace (ball c r) by infer_instance)
    (fun z _ => hf z) (fun z _ => heven z)
    ((show MeromorphicOn f (closedBall c r) from fun z _ => hf z).divisor_ball_support_finite)
  rcases sign_of_square (hnf.meromorphicOn c hc) hb (hv2 c hc) hb2 with h | h
  · exact ⟨v, ⟨hnf, hv2⟩, h⟩
  · have hneg := hnf.meromorphicOn.neg
    refine ⟨toMeromorphicNFOn (-v) (ball c r), ⟨meromorphicNFOn_toMeromorphicNFOn _ _, ?_⟩,
      (hneg.toMeromorphicNFOn_eq_self_on_nhdsNE hc).trans h⟩
    intro y hy
    filter_upwards [hneg.toMeromorphicNFOn_eq_self_on_nhdsNE hy, hv2 y hy] with z hz he
    change (toMeromorphicNFOn (-v) (ball c r) z) ^ 2 = f z
    rw [hz]
    simpa only [Pi.neg_apply, even_two.neg_pow, Pi.pow_apply] using he

/-- A prescribed meromorphic square-root germ extends over the complex plane
when every signed order is finite and even. There may be infinitely many
zeros and poles. The root uses normalized values at removable singularities. -/
theorem global_root_of_germ {f b : ℂ → ℂ} {c : ℂ} (hf : Meromorphic f)
    (heven : ∀ z, ∃ k : ℤ, meromorphicOrderAt f z = ((k + k : ℤ) : WithTop ℤ))
    (hb : MeromorphicAt b c) (hb2 : b ^ 2 =ᶠ[𝓝[≠] c] f) :
    ∃ v, MeromorphicNFOn v univ ∧ (∀ z, v ^ 2 =ᶠ[𝓝[≠] z] f) ∧ v =ᶠ[𝓝[≠] c] b := by
  let U := fun n : ℕ => ball c ((n : ℝ) + 1)
  have hc (n : ℕ) : c ∈ U n := mem_ball_self (by positivity)
  have hsub {i j : ℕ} (h : i ≤ j) : U i ⊆ U j := ball_subset_ball (by simpa using h)
  have hroot (n : ℕ) : ∃ v, RootOn (U n) f v ∧ v =ᶠ[𝓝[≠] c] b :=
    disk_root (by positivity) hf heven hb hb2
  choose R hR hgerm using hroot
  have compat {i j : ℕ} (hij : i ≤ j) : EqOn (R i) (R j) (U i) :=
    eqOn_of_germ (hR i).1 (fun {z} hz => (hR j).1 (hsub hij hz)) (convex_ball c _).isPreconnected
      (hc i) ((hgerm i).trans (hgerm j).symm)
  have hcover (z : ℂ) : ∃ n : ℕ, z ∈ U n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z c)
    exact ⟨n, by change dist z c < (n : ℝ) + 1; linarith⟩
  choose N hN using hcover
  let v := fun z => R (N z) z
  have hagree (n : ℕ) : EqOn v (R n) (U n) := by
    intro z hz
    rcases le_total (N z) n with h | h
    · exact compat h (hN z)
    · exact (compat h hz).symm
  have hnear {z : ℂ} {n : ℕ} (hz : z ∈ U n) : v =ᶠ[𝓝 z] R n :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun _ hy => hagree n hy
  refine ⟨v, fun {z} _ => (meromorphicNFAt_congr (hnear (hN z))).2 ((hR _).1 (hN z)), ?_, ?_⟩
  · intro z
    filter_upwards [(hnear (hN z)).filter_mono nhdsWithin_le_nhds, (hR _).2 z (hN z)] with y hy he
    change (v y) ^ 2 = f y
    rw [hy]
    exact he
  · exact ((hnear (hc 0)).filter_mono nhdsWithin_le_nhds).trans (hgerm 0)

/-- The complete parity criterion, also covering a function whose germs
vanish identically. -/
theorem global_square_iff {f : ℂ → ℂ} (hf : Meromorphic f) :
    (∃ v, MeromorphicNFOn v univ ∧ ∀ z, v ^ 2 =ᶠ[𝓝[≠] z] f) ↔
      ∀ (z : ℂ) (m : ℤ), meromorphicOrderAt f z = m → Even m := by
  constructor
  · rintro ⟨v, hv, hsq⟩ z m hm
    exact (germ_square_iff (hf z) hm).mp ⟨v, hv.meromorphicOn z trivial, hsq z⟩
  · intro he
    by_cases h : ∃ c : ℂ, meromorphicOrderAt f c ≠ ⊤
    · obtain ⟨c, hc⟩ := h
      have hall (z : ℂ) := (show MeromorphicOn f univ from fun x _ => hf x)
        |>.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c) (mem_univ z) hc
      have hev (z : ℂ) : ∃ k : ℤ, meromorphicOrderAt f z = ((k + k : ℤ) : WithTop ℤ) := by
        cases hm : meromorphicOrderAt f z with
        | top => exact ((hall z) hm).elim
        | coe m =>
          obtain ⟨k, hk⟩ := he z m hm
          exact ⟨k, by rw [hk]⟩
      obtain ⟨k, hk⟩ := hev c
      obtain ⟨b, hb, hb2⟩ := (germ_square_iff (hf c) hk).mpr ⟨k, rfl⟩
      obtain ⟨v, hv, hv2, _⟩ := global_root_of_germ hf hev hb hb2
      exact ⟨v, hv, hv2⟩
    · push Not at h
      refine ⟨0, fun {_} _ => analyticAt_const.meromorphicNFAt, fun z => ?_⟩
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp (h z)] with y hy
      simp [hy]

/-- A meromorphic continuation of the square of a Hasse-Weil L-series
with even signed orders gives a continuation of the series itself.
Agreement of the square at one germ suffices. Analyticity on the original
half-plane is an explicit hypothesis. -/
theorem hasseWeil_continuation_of_square {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) {f : ℂ → ℂ} (hf : Meromorphic f)
    (heven : ∀ (z : ℂ) (m : ℤ), meromorphicOrderAt f z = m → Even m)
    (hA : AnalyticOnNhd ℂ E.LSeries {z : ℂ | 3 / 2 < z.re})
    {c : ℂ} (hc : 3 / 2 < c.re) (hsq : E.LSeries ^ 2 =ᶠ[𝓝[≠] c] f) :
    ∃ L, HasseWeil.HasMeromorphicContinuation E L := by
  obtain ⟨v, hv, hv2⟩ := (global_square_iff hf).mpr heven
  have hsign := sign_of_square (hv.meromorphicOn c trivial) (hA c hc).meromorphicAt (hv2 c) hsq
  have cont (g : ℂ → ℂ) (hg : MeromorphicNFOn g univ) (heq : g =ᶠ[𝓝[≠] c] E.LSeries) :
      HasseWeil.HasMeromorphicContinuation E g :=
    ⟨fun z => hg.meromorphicOn z trivial,
     fun z hz => eqOn_of_germ (fun {_} _ => hg (mem_univ _))
       (fun {w} hw => (hA w hw).meromorphicNFAt) (convex_halfSpace_re_gt _).isPreconnected hc heq hz⟩
  rcases hsign with h | h
  · exact ⟨v, cont v hv h⟩
  · have hneg := hv.meromorphicOn.neg
    exact ⟨_, cont _ (meromorphicNFOn_toMeromorphicNFOn (-v) univ)
      ((hneg.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ c)).trans h)⟩

/-- Given a meromorphic extension of the square germ of the series, the
series has a meromorphic continuation if and only if all finite orders of
that extension are even. -/
theorem hasseWeil_continuation_iff_even {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hA : AnalyticOnNhd ℂ E.LSeries {z : ℂ | 3 / 2 < z.re})
    {c : ℂ} (hc : 3 / 2 < c.re) (hsq : E.LSeries ^ 2 =ᶠ[𝓝[≠] c] f) :
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) ↔
      ∀ (z : ℂ) (m : ℤ), meromorphicOrderAt f z = m → Even m := by
  constructor
  · rintro ⟨L, hL, hagree⟩ z m hm
    have hnear : L ^ 2 =ᶠ[𝓝 c] E.LSeries ^ 2 := by
      filter_upwards [(Complex.isOpen_re_gt (3 / 2)).mem_nhds hc] with w hw
      exact congrArg (· ^ 2) (hagree w hw)
    have hglobal := propagate_germ (U := univ) (fun x _ => (hL x).pow 2)
      (fun x _ => hf x) isPreconnected_univ (mem_univ c)
      ((hnear.filter_mono nhdsWithin_le_nhds).trans hsq) (mem_univ z)
    exact (germ_square_iff (hf z) hm).mp ⟨L, hL z, hglobal⟩
  · intro he
    exact hasseWeil_continuation_of_square E hf he hA hc hsq

#print axioms unit_root
#print axioms germ_square_iff
#print axioms analytic_unit_root
#print axioms eqOn_of_germ
#print axioms global_root_of_germ
#print axioms global_square_iff
#print axioms hasseWeil_continuation_of_square
#print axioms hasseWeil_continuation_iff_even
end MeromorphicSquareRoots
