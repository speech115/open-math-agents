import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
The varying-prime descent approach in open-math-agents PR 123700 uses indices
prime to the torsion. Here the finite torsion correction is retained for every
modulus. A single sufficiently large power of any fixed prime detects the rank.
-/

namespace KummerQuotientGrowth

variable (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]

noncomputable abbrev quotientSize (n : ℕ) : ℕ :=
  Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) n).range)

noncomputable abbrev torsionSize : ℕ := Nat.card (Submodule.torsion ℤ A)

noncomputable abbrev torsionIndex (n : ℕ) : ℕ :=
  (nsmulAddMonoidHom (α := A) n).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup

/-- For every modulus, the extra factor is the index of the part of nA
meeting torsion inside the torsion subgroup. -/
theorem quotient_factor (n : ℕ) :
    0 < torsionIndex A n ∧ torsionIndex A n ≤ torsionSize A ∧
      quotientSize A n = torsionIndex A n * n ^ Module.finrank ℤ A := by
  let T := Submodule.torsion ℤ A
  let H := (nsmulAddMonoidHom (α := A) n).range
  let q := T.mkQ.toAddMonoidHom
  let _ : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have hker : q.ker = T.toAddSubgroup := by
    ext x
    exact Submodule.Quotient.mk_eq_zero _
  have hmap : H.map q = (nsmulAddMonoidHom (α := A ⧸ T) n).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨q y, (map_nsmul q n y).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := T.mkQ_surjective y
      exact ⟨n • z, ⟨z,rfl⟩, map_nsmul q n z⟩
  have hfree : (H ⊔ T.toAddSubgroup).index = n ^ Module.finrank ℤ A := by
    have he := H.index_map q
    rw [hker, q.range_eq_top_of_surjective T.mkQ_surjective, AddSubgroup.index_top, mul_one,
      hmap, AddSubgroup.index_range_nsmul, finrank_quotient_eq_of_le_torsion (le_refl T)] at he
    exact he.symm
  let J := H.addSubgroupOf T.toAddSubgroup
  refine ⟨Nat.card_pos (α := T ⧸ J), ?_, ?_⟩
  · exact Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective J)
  · change H.index = H.relIndex T.toAddSubgroup * _
    rw [← hfree, ← AddSubgroup.relIndex_sup_left T.toAddSubgroup H]
    exact (AddSubgroup.relIndex_mul_index (show H ≤ H ⊔ T.toAddSubgroup from le_sup_left)).symm

theorem quotient_bounds (n : ℕ) :
    n ^ Module.finrank ℤ A ≤ quotientSize A n ∧
    quotientSize A n ≤ n ^ Module.finrank ℤ A * torsionSize A := by
  obtain ⟨hpos,hc,he⟩ := quotient_factor A n
  rw [he, mul_comm (torsionIndex A n)]
  exact ⟨Nat.le_mul_of_pos_right _ hpos, Nat.mul_le_mul_left _ hc⟩

/-- An auxiliary factor of size C may occur in a descent estimate, e.g.
the size of Sha[n]. As soon as n exceeds C times the torsion order,
that estimate certifies a lower bound for the Mordell–Weil rank. -/
theorem rank_at_scale {n d C : ℕ} (hn : 1 < n) (hscale : torsionSize A * C < n)
    (hcount : n^d ≤ quotientSize A n * C) : d ≤ Module.finrank ℤ A := by
  by_contra! hd
  let r := Module.finrank ℤ A
  have hpre : n^r * n ≤ n^d := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) hd
  have hup := Nat.mul_le_mul_right C (quotient_bounds A n).2
  have hbad : n^r * n ≤ n^r * (torsionSize A * C) := by
    simpa only [Nat.mul_assoc, r] using hpre.trans (hcount.trans hup)
  exact (not_le_of_gt hscale) (Nat.le_of_mul_le_mul_left hbad (pow_pos (by omega) _))

/-- The rank equals the floor of the base-n logarithm of the quotient size.
The threshold is uniform and includes prime powers at bad torsion primes. -/
theorem rank_eq_log {n : ℕ} (hn : 1 < n) (hT : torsionSize A < n) :
    Nat.log n (quotientSize A n) = Module.finrank ℤ A := by
  apply Nat.log_eq_of_pow_le_of_lt_pow (quotient_bounds A n).1
  rw [pow_succ]
  exact (quotient_bounds A n).2.trans_lt
    (Nat.mul_lt_mul_of_pos_left hT (pow_pos (by omega) _))

/-- The strict threshold in the logarithmic test is sharp. At modulus n the
cyclic torsion group of order n contributes a full apparent rank of one. -/
theorem cyclic_boundary {n : ℕ} (hn : 1 < n) :
    torsionSize (ZMod n) = n ∧ Module.finrank ℤ (ZMod n) = 0 ∧
      Nat.log n (quotientSize (ZMod n) n) = 1 := by
  let _ : NeZero n := ⟨by omega⟩
  have ht : Module.IsTorsion ℤ (ZMod n) :=
    isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite
  have htop : Submodule.torsion ℤ (ZMod n) = ⊤ :=
    top_unique (fun m _ ↦ @ht m)
  have hsub : (nsmulAddMonoidHom (α := ZMod n) n).range = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,rfl⟩
    change n • x = 0
    simp [nsmul_eq_mul]
  refine ⟨?_, Module.finrank_eq_zero_iff_isTorsion.mpr ht, ?_⟩
  · rw [torsionSize, htop, Nat.card_congr (Submodule.topEquiv (R := ℤ) (M := ZMod n)).toEquiv,
      Nat.card_zmod]
  · change Nat.log n (nsmulAddMonoidHom (α := ZMod n) n).range.index = 1
    rw [hsub, AddSubgroup.index_bot, Nat.card_zmod]
    simpa using Nat.log_pow hn 1

/-- It suffices to obtain the analytic lower bound on arbitrarily deep
p-power Kummer quotients up to any constant factor. -/
theorem rank_of_fixed_base {p d C : ℕ} (hp : 1 < p)
    (hgrowth : ∀ K : ℕ, ∃ k ≥ K, (p^k)^d ≤ quotientSize A (p^k) * C) :
    d ≤ Module.finrank ℤ A := by
  obtain ⟨k,hk,hmass⟩ := hgrowth (torsionSize A * C + 1)
  have hlarge : torsionSize A * C + 1 < p^k :=
    (Nat.lt_pow_self hp).trans_le (Nat.pow_le_pow_right (by omega) hk)
  exact rank_at_scale A (by omega) (by omega) hmass

private theorem eventually_constant {s : ℕ → ℕ} (hs : Monotone s) {C : ℕ}
    (bounded : ∀ k, s k ≤ C) : ∃ K, ∀ j ≥ K, s j = s K := by
  have hfin : (Set.range s).Finite :=
    (Set.finite_Iic C).subset (by rintro _ ⟨j,rfl⟩; exact bounded j)
  obtain ⟨K,hK⟩ := (Set.range_nonempty s).csSup_mem hfin
  refine ⟨K, fun j hj ↦ le_antisymm ?_ (hs hj)⟩
  rw [hK]
  exact le_csSup hfin.bddAbove (Set.mem_range_self j)

/-- Even at a prime dividing the torsion order, the extra index becomes
constant along the tower. No bound on the full order is needed to apply
the resulting eventual ratio. -/
theorem eventual_quotient_ratio (p : ℕ) :
    ∃ K, ∀ k ≥ K, quotientSize A (p^(k+1)) =
      p ^ Module.finrank ℤ A * quotientSize A (p^k) := by
  have mono : Monotone (fun k : ℕ ↦ torsionIndex A (p^k)) := by
    apply monotone_nat_of_le_succ
    intro k
    apply AddSubgroup.relIndex_le_of_le_left
    · rintro _ ⟨y,rfl⟩
      refine ⟨p • y, ?_⟩
      change p^k • p • y = p^(k+1) • y
      rw [← mul_nsmul, pow_succ']
    · exact (quotient_factor A _).1.ne'
  obtain ⟨K,hK⟩ := eventually_constant mono (fun k ↦ (quotient_factor A (p^k)).2.1)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [(quotient_factor A _).2.2, (quotient_factor A (p^k)).2.2,
    hK (k+1) (by omega), hK k hk, pow_succ p k, mul_pow]
  ac_rfl

/-- A recurrent lower bound on a *single step* of Kummer-product growth
suffices if the auxiliary finite layer sizes are nonzero, nondecreasing,
and bounded. The lower bound may hold along a sparse subsequence. -/
theorem rank_of_recurrent_jumps {p d C : ℕ} (hp : 1 < p) (s : ℕ → ℕ)
    (hs : Monotone s) (positive : ∀ k, 0 < s k) (bounded : ∀ k, s k ≤ C)
    (jumps : ∀ K, ∃ k ≥ K, p^d * (quotientSize A (p^k) * s k) ≤
      quotientSize A (p^(k+1)) * s (k+1)) : d ≤ Module.finrank ℤ A := by
  obtain ⟨K,hK⟩ := eventually_constant hs bounded
  obtain ⟨J,hJ⟩ := eventual_quotient_ratio A p
  obtain ⟨k,hk,hjump⟩ := jumps (max J K)
  have hj : J ≤ k := (le_max_left ..).trans hk
  have hc : K ≤ k := (le_max_right ..).trans hk
  rw [hJ k hj, hK (k+1) (by omega), ← hK k hc, Nat.mul_assoc] at hjump
  have hquot : 0 < quotientSize A (p^k) :=
    lt_of_lt_of_le (pow_pos (pow_pos (by omega) _) _) (quotient_bounds A _).1
  have hpow := Nat.le_of_mul_le_mul_right hjump (Nat.mul_pos hquot (positive k))
  exact (Nat.pow_le_pow_iff_right hp).mp hpow

abbrev layer (S : Type*) [AddCommGroup S] (n : ℕ) := {x : S // n • x = 0}

/-- At any base greater than one, consecutive torsion layers nest. The
finiteness assumption excludes Nat.card's default for infinite types. -/
private theorem layer_sizes_mono (S : Type*) [AddCommGroup S] (p : ℕ)
    (finite : ∀ k : ℕ, Finite (layer S (p^k))) :
    Monotone (fun k : ℕ ↦ Nat.card (layer S (p^k))) := by
  apply monotone_nat_of_le_succ
  intro k
  let _ := finite (k+1)
  let inc : layer S (p^k) → layer S (p^(k+1)) := fun x ↦
    ⟨x.val, by rw [pow_succ, mul_nsmul, x.property, nsmul_zero]⟩
  exact Nat.card_le_card_of_injective inc (fun _ _ he ↦ Subtype.ext (congrArg (fun z : layer S (p^(k+1)) ↦ z.val) he))

private theorem order_le_of_thresholds (o : WithTop ℤ) (r : ℕ)
    (threshold : ∀ d : ℕ, (d : WithTop ℤ) ≤ o → d ≤ r) : o ≤ (r : WithTop ℤ) := by
  by_contra! h
  have hs : ((r+1 : ℕ) : WithTop ℤ) ≤ o := by
    cases ho : o with
    | top => exact le_top
    | coe z =>
      rw [ho] at h
      change (r : WithTop ℤ) < (z : WithTop ℤ) at h
      rw [← WithTop.coe_natCast, WithTop.coe_lt_coe] at h
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe, Nat.cast_add, Nat.cast_one]
      exact Int.add_one_le_iff.mpr h
  exact (Nat.not_succ_le_self r) (threshold (r+1) hs)

/-- The analytic input may count the entire Kummer product, retaining a
nontrivial Sha[n]. It suffices that the two cardinality inequalities hold at
the same modulus for each demanded lower bound. -/
theorem h3_of_descent_scale
    (fg : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
      (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point)
    (descent : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
      (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L →
      ∀ d : ℕ, (d : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
      ∃ n : ℕ, 1 < n ∧
        let S := Nat.card {x : E.tateShafarevich // n • x = 0}
        torsionSize E.Point * S < n ∧ n^d ≤ quotientSize E.Point n * S) :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H3 := by
  intro K _ _ _ E _ L hL
  let _ := fg K E
  apply order_le_of_thresholds
  intro d hd
  obtain ⟨n,hn,hsize,hmass⟩ := descent K E L hL d hd
  exact rank_at_scale E.Point hn hsize hmass

/-- A fixed-prime route to the exact number-field target. At each curve
only the boundedness of finite Sha layers at the chosen prime enters. The
further input is the stated recurrent analytic lower bound on adjacent
Kummer-product sizes, for each threshold below the order at one. -/
theorem h3_of_fixed_prime_jumps
    (p : ℕ) (hp : p.Prime)
    (fg : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
      (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point)
    (layers : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
      (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      (∀ k : ℕ, Finite (layer E.tateShafarevich (p^k))) ∧
      ∃ C : ℕ, ∀ k : ℕ, Nat.card (layer E.tateShafarevich (p^k)) ≤ C)
    (lower : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
      (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L →
      ∀ d : ℕ, (d : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
      let M (k : ℕ) := quotientSize E.Point (p^k) * Nat.card (layer E.tateShafarevich (p^k))
      ∀ j : ℕ, ∃ k ≥ j, p^d * M k ≤ M (k+1)) :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H3 := by
  intro K _ _ _ E _ L hL
  let _ := fg K E
  obtain ⟨finite,C,hC⟩ := layers K E
  apply order_le_of_thresholds
  intro d hd
  have hpos (k : ℕ) : 0 < Nat.card (layer E.tateShafarevich (p^k)) := by
    let _ := finite k
    let _ : Nonempty (layer E.tateShafarevich (p^k)) := ⟨⟨0, nsmul_zero _⟩⟩
    exact Nat.card_pos
  exact rank_of_recurrent_jumps E.Point hp.one_lt _ (layer_sizes_mono _ _ finite) hpos hC
    (lower K E L hL d hd)

#print axioms quotient_factor
#print axioms rank_at_scale
#print axioms rank_eq_log
#print axioms cyclic_boundary
#print axioms rank_of_fixed_base
#print axioms eventual_quotient_ratio
#print axioms rank_of_recurrent_jumps
#print axioms h3_of_descent_scale
#print axioms h3_of_fixed_prime_jumps

end KummerQuotientGrowth
