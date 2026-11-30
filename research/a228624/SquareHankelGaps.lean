import FormalConjectures.OEIS.«228624»
import Mathlib

/-! Bounds on gaps between invertible leading square-sum matrices in any
characteristic. Source: https://oeis.org/A228624. The indices of the moment
sequence start at zero, so its coefficient at j tests j+2 for squareness.

Fit an order-r recurrence using the invertible leading minor of order r.
If it first fails at t, the normal index after r is exactly t+1. A null
vector at size t+1 cannot have degree below r by invertibility at r.
For larger degree m, shifting the fitted relation by t-m isolates the
product of its first discrepancy and the leading coefficient of the vector.
A square preceded by r nonsquares bounds how long the fit can last.
Applying this over every prime field gives the integer window gcd.

The second section verifies the common pivot and scalar bordering update
for all four orders 4m+1 through 4m+4 in the project's R1 reduction.
The choice of three pivot classes follows @Pixelstorm44. Credit: @speech115. -/
namespace SquareHankelGaps
open Finset Matrix
variable {K : Type*} [Field K]

def H (s : ℕ → K) (r : ℕ) : Matrix (Fin r) (Fin r) K := fun i j => s (i.val+j.val)

def err (s : ℕ → K) {r : ℕ} (c : Fin r → K) (t : ℕ) :=
  s (t+r) - ∑ i, c i * s (t+i.val)

private theorem initial_fit (s : ℕ → K) (r : ℕ) (h : (H s r).det ≠ 0) :
    ∃ c : Fin r → K, ∀ t < r, err s c t = 0 := by
  obtain ⟨c,hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))) (fun i => s (i.val+r))
  refine ⟨c,fun t ht => sub_eq_zero.mpr ?_⟩
  simpa only [Matrix.mulVec,dotProduct,H,mul_comm] using (congrFun hc ⟨t,ht⟩).symm

/-- The first failed prediction at t restores invertibility at size t+1. -/
theorem next_det {s : ℕ → K} {r t : ℕ} {c : Fin r → K}
    (hr : (H s r).det ≠ 0) (hrt : r ≤ t) (before : ∀ j < t, err s c j = 0)
    (hit : err s c t ≠ 0) : (H s (t+1)).det ≠ 0 := by
  classical
  intro hsing
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hsing
  let z (j : ℕ) := if h : j < t+1 then v ⟨j,h⟩ else 0
  have hz (j : Fin (t+1)) : z j.val = v j := dif_pos j.isLt
  have row (i : ℕ) (hi : i ≤ t) : ∑ j ∈ range (t+1), s (i+j)*z j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => s (i+j)*z j)]
    simp only [hz]
    exact congrFun hker ⟨i,by omega⟩
  let support := (range (t+1)).filter fun j => z j ≠ 0
  have hsup : support.Nonempty := by
    by_contra! hn
    apply hv
    funext j
    by_contra h
    change v j ≠ 0 at h
    have hj : j.val ∈ support := mem_filter.mpr ⟨mem_range.mpr j.isLt, by simpa only [hz] using h⟩
    simp [hn] at hj
  let m := support.max' hsup
  have hmem : m ∈ support := max'_mem _ _
  obtain ⟨hm,hnz⟩ := mem_filter.mp hmem
  have hmt := mem_range.mp hm
  have after (j : ℕ) (hj : m < j) (hj' : j < t+1) : z j = 0 := by
    by_contra hn
    exact (not_le.mpr hj) (le_max' support j (mem_filter.mpr ⟨mem_range.mpr hj',hn⟩))
  by_cases small : m < r
  · let v' (j : Fin r) := z j.val
    have hv' : v' ≠ 0 := fun h => hnz (congrFun h ⟨m,small⟩)
    apply hr
    apply Matrix.exists_mulVec_eq_zero_iff.mp ⟨v',hv',?_⟩
    funext i
    change (∑ j : Fin r, s (i.val+j.val)*z j.val) = 0
    rw [Fin.sum_univ_eq_sum_range (fun j => s (i.val+j)*z j)]
    calc
      _ = ∑ j ∈ range (t+1), s (i.val+j)*z j :=
        sum_subset (range_mono (by omega)) (by
          intro j hj hout
          rw [after j (by simp at hout; omega) (mem_range.mp hj),mul_zero])
      _ = 0 := row _ (by omega)
  · let u := t-m
    have shifted : ∑ j ∈ range (t+1), err s c (u+j)*z j = 0 := by
      simp only [err,sub_mul,sum_sub_distrib,sum_mul]
      rw [sum_comm (s:=range (t+1)) (t:=univ)]
      have term (i : Fin r) : (∑ j ∈ range (t+1), c i * s (u+j+i.val)*z j) = 0 := by
        simp_rw [show ∀ j, u+j+i.val = u+i.val+j by intro j; omega,mul_assoc]
        rw [← mul_sum,row _ (by dsimp [u]; omega),mul_zero]
      simp only [term,sum_const_zero,sub_zero]
      simpa only [Nat.add_right_comm u _ r] using row (u+r) (by dsimp [u]; omega)
    rw [sum_eq_single m] at shifted
    · rw [show u+m=t by dsimp [u]; omega] at shifted
      exact (mul_ne_zero hit hnz) shifted
    · intro j hj hne
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · rw [before _ (by dsimp [u]; omega),zero_mul]
      · rw [after j hgt (mem_range.mp hj),mul_zero]
    · simp [hm]

/-- The fitted relation itself is a null vector at every skipped size. -/
theorem skipped_det {s : ℕ → K} {r n : ℕ} (c : Fin r → K)
    (hrn : r < n) (fits : ∀ i < n, err s c i = 0) : (H s n).det = 0 := by
  classical
  let z (j : ℕ) : K := (if j=r then 1 else 0) - (if hj : j<r then c ⟨j,hj⟩ else 0)
  let v (j : Fin n) := z j.val
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,?_,?_⟩
  · intro he
    have hh := congrFun he ⟨r,hrn⟩
    simp [v,z] at hh
  · funext i
    change (∑ j : Fin n, s (i.val+j.val)*z j.val) = 0
    rw [Fin.sum_univ_eq_sum_range (fun j => s (i.val+j)*z j)]
    simp only [z,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq' _ _ _,if_pos (mem_range.mpr hrn)]
    let f (j : ℕ) := s (i.val+j)*(if hj : j<r then c ⟨j,hj⟩ else 0)
    have hn : ∑ j ∈ range r, f j = ∑ j ∈ range n, f j := sum_subset
      (range_mono hrn.le) (by intro j _ hj; simp [f,show ¬j<r by simpa using hj])
    change s (i.val+r) - ∑ j ∈ range n, f j = 0
    rw [← hn,← Fin.sum_univ_eq_sum_range f]
    simpa [err,f,mul_comm] using fits i.val i.isLt

def sqMoment (K : Type*) [Field K] (j : ℕ) : K :=
  if (j+2).sqrt^2 = j+2 then 1 else 0

def cap (N : ℕ) := (N/2+2)^2-1

/-- The coefficient at a square preceded by r zeroes forces the fitted
recurrence to fail in every characteristic. -/
private theorem isolated (r : ℕ) (c : Fin r → K) :
    ∃ t, t+1 ≤ cap r ∧ err (sqMoment K) c t ≠ 0 := by
  let b := r/2+2
  have hb : 2 ≤ b := by dsimp [b]; omega
  let a := r/2+1
  have hab : b = a+1 := rfl
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hgap : r ≤ 2*a := by dsimp [a]; omega
  have hexp : b^2 = a^2+2*a+1 := by rw [hab]; ring
  have hapos : 0 < a^2 := pow_pos ha 2
  have hle : r+2 ≤ b^2 := by omega
  let t := b^2-2-r
  have ht : t+r+2 = b^2 := by dsimp [t]; omega
  have htop : sqMoment K (t+r) = 1 := by simp [sqMoment,ht,Nat.sqrt_eq']
  have hlo (i : Fin r) : sqMoment K (t+i.val) = 0 := by
    apply if_neg
    intro he
    let y := (t+i.val+2).sqrt
    change y^2 = t+i.val+2 at he
    have hlt : y < b := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      omega
    have hy := Nat.pow_le_pow_left (show y ≤ a by omega) 2
    omega
  refine ⟨t,?_,?_⟩
  · change t+1 ≤ b^2-1; omega
  · simp [err,htop,hlo]

/-- Every prime field (indeed every field) has a nonsingular order in the
specified window, uniformly in the characteristic. -/
theorem window (K : Type*) [Field K] (N : ℕ) :
    ∃ n, N < n ∧ n ≤ cap N ∧ (H (sqMoment K) n).det ≠ 0 := by
  classical
  let good := (range (N+1)).filter fun r => (H (sqMoment K) r).det ≠ 0
  have h0 : 0 ∈ good := by simp [good,Matrix.det_isEmpty]
  let r := good.max' ⟨0,h0⟩
  obtain ⟨hr,hd⟩ := mem_filter.mp (show r ∈ good from max'_mem _ _)
  have hrN := mem_range.mp hr
  obtain ⟨c,hc⟩ := initial_fit _ r hd
  obtain ⟨T,hT,he⟩ := isolated r c
  have hex : ∃ j, err (sqMoment K) c j ≠ 0 := ⟨T,he⟩
  let t := Nat.find hex
  have hhit : err (sqMoment K) c t ≠ 0 := Nat.find_spec hex
  have hrt : r ≤ t := by by_contra! h; exact hhit (hc t h)
  have hnext := next_det hd hrt (fun j hj => not_not.mp (Nat.find_min hex hj)) hhit
  refine ⟨t+1,?_,?_,hnext⟩
  · by_contra! h
    have := le_max' good (t+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),hnext⟩)
    change t+1 ≤ r at this
    omega
  · have hle : t ≤ T := Nat.find_min' hex he
    have hm : cap r ≤ cap N := Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega : r/2+2 ≤ N/2+2) 2) 1
    omega

private theorem cast_det (p n : ℕ) [Fact p.Prime] :
    (OeisA228624.a n : ZMod p) = (H (sqMoment (ZMod p)) n).det := by
  let s : Matrix (Fin n) (Fin n) ℤ := fun i j => if (i.val+j.val+2).sqrt^2 = i.val+j.val+2 then 1 else 0
  change (s.det : ZMod p) = _
  rw [Int.cast_det]
  congr 1
  ext i j
  change ((if _ then 1 else 0 : ℤ) : ZMod p) = _
  dsimp only [H,sqMoment]
  split <;> simp

/-- No prime divides the whole window of integer determinants. -/
theorem gcd_window (N : ℕ) :
    (Ioc N (cap N)).gcd (fun n => (OeisA228624.a n).natAbs) = 1 := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hlo,hhi,hdet⟩ := window (ZMod p) N
  have hdiv := hd.trans (Finset.gcd_dvd (f:=fun j => (OeisA228624.a j).natAbs) (mem_Ioc.mpr ⟨hlo,hhi⟩))
  exact hdet ((cast_det p n).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hdiv)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
/-- At order 90 an explicit binary recurrence fits all 90 equations. -/
theorem even_ninety : (2 : ℤ) ∣ OeisA228624.a 90 := by
  let c (i : Fin 89) : ZMod 2 :=
    if Nat.testBit 22564836252963632547361246 i.val then 1 else 0
  have hf : ∀ i : Fin 90, err (sqMoment (ZMod 2)) c i.val = 0 := by decide +kernel
  have he := skipped_det c (by decide : 89 < 90) (fun i hi => hf ⟨i,hi⟩)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ((cast_det 2 90).trans he)

section Borders
variable (s : ℕ → K)
private def piv (m : ℕ) (u : Fin m × Fin 3) := 4*u.1.val+2+u.2.val

/-- Surviving zero-based indices in their original order. -/
def rest (m k : ℕ) : ℕ :=
  if k=0 then 0 else if k ≤ m then 4*k-3 else 4*m+(k-m)

private def idx (m j : ℕ) : (Fin m × Fin 3) ⊕ Fin (m+1+j) → Fin (4*m+1+j)
  | .inl u => ⟨piv m u,by have := u.1.isLt; have := u.2.isLt; dsimp [piv]; omega⟩
  | .inr u => ⟨rest m u,by have := u.isLt; simp only [rest]; split_ifs <;> omega⟩

private theorem idx_bijective (m j : ℕ) : Function.Bijective (idx m j) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro (⟨i,b⟩|u) (⟨k,c⟩|v) h
    all_goals have he := congrArg Fin.val h
    · change 4*i.val+2+b.val = 4*k.val+2+c.val at he
      have := b.isLt; have := c.isLt
      congr 2 <;> apply Fin.ext <;> omega
    · exfalso
      have := i.isLt; have := b.isLt
      change 4*i.val+2+b.val = rest m v at he
      unfold rest at he; split_ifs at he <;> omega
    · exfalso
      have := k.isLt; have := c.isLt
      change rest m u = 4*k.val+2+c.val at he
      unfold rest at he; split_ifs at he <;> omega
    · change rest m u = rest m v at he
      congr 1; apply Fin.ext
      unfold rest at he; split_ifs at he <;> omega
  · simp; omega

def pivot (m : ℕ) : Matrix (Fin m × Fin 3) (Fin m × Fin 3) K :=
  fun u v => s (piv m u+piv m v)

/-- This infinite array depends on m alone. Restricting its rows and
columns gives the four Schur complements for the parent reduction. -/
noncomputable def residual (m : ℕ) (u v : ℕ) : K :=
  s (rest m u+rest m v) -
    ∑ k : Fin m × Fin 3, (∑ l : Fin m × Fin 3,
      s (rest m u+piv m l) * (pivot s m)⁻¹ l k) * s (piv m k+rest m v)

def leading (f : ℕ → ℕ → K) (r : ℕ) : Matrix (Fin r) (Fin r) K :=
  fun i j => f i.val j.val

/-- An exact common-pivot factorization, also valid for borders beyond
the first four if one deliberately keeps the same eliminated set. -/
theorem common_pivot (m j : ℕ) (hu : (pivot s m).det ≠ 0) :
    (H s (4*m+1+j)).det = (pivot s m).det*(leading (residual s m) (m+1+j)).det := by
  classical
  let e := Equiv.ofBijective (idx m j) (idx_bijective m j)
  let B : Matrix (Fin m × Fin 3) (Fin (m+1+j)) K := fun u v => s (piv m u+rest m v)
  let C : Matrix (Fin (m+1+j)) (Fin m × Fin 3) K := fun u v => s (rest m u+piv m v)
  let D : Matrix (Fin (m+1+j)) (Fin (m+1+j)) K := fun u v => s (rest m u+rest m v)
  have he : (H s (4*m+1+j)).submatrix e e = fromBlocks (pivot s m) B C D := by
    ext (i|i) (j|j) <;> rfl
  let := Matrix.invertibleOfIsUnitDet (pivot s m) (isUnit_iff_ne_zero.mpr hu)
  rw [← Matrix.det_submatrix_equiv_self e,he,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  rfl

/-- The scalar update for the next leading minor of any one residual
array. The double sum is the correction contributed by the old border. -/
theorem border_step (f : ℕ → ℕ → K) (r : ℕ) (hu : (leading f r).det ≠ 0) :
    (leading f (r+1)).det = (leading f r).det *
      (f r r - ∑ k : Fin r, (∑ l : Fin r, f r l.val*(leading f r)⁻¹ l k)*f k.val r) := by
  classical
  let e : Fin r ⊕ Fin 1 ≃ Fin (r+1) := finSumFinEquiv
  let B : Matrix (Fin r) (Fin 1) K := fun i _ => f i r
  let C : Matrix (Fin 1) (Fin r) K := fun _ j => f r j
  let D : Matrix (Fin 1) (Fin 1) K := fun _ _ => f r r
  have he : (leading f (r+1)).submatrix e e = fromBlocks (leading f r) B C D := by
    ext (i|i) (j|j)
    · rfl
    · fin_cases j; rfl
    · fin_cases i; rfl
    · fin_cases i; fin_cases j; rfl
  let := Matrix.invertibleOfIsUnitDet (leading f r) (isUnit_iff_ne_zero.mpr hu)
  rw [← Matrix.det_submatrix_equiv_self e,he,Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv,Matrix.det_fin_one]
  rfl
end Borders

section Desk
open scoped Classical
noncomputable section
-- The square-entry identities and triangular pivot proof below reuse the
-- project's R1 reduction by @Pixelstorm44 (upstream PR 33925). Its proof
-- of invertibility is local to main; here it is used in the reverse direction.
private theorem det_A (n : ℕ) :
    Matrix.det (fun i j : Fin n =>
      let s := i.val+j.val+2
      if s.sqrt^2 = s then (1 : ℚ) else 0) = (OeisA228624.a n : ℚ) := by
  let Z : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    let s := i.val+j.val+2
    if s.sqrt^2 = s then 1 else 0
  change _ = (Int.castRingHom ℚ) Z.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (if _ then (1 : ℚ) else 0) = ((if _ then (1 : ℤ) else 0 : ℤ) : ℚ)
  split <;> simp_all

private theorem squareEntry_zero {s : ℕ} (hs : 2 ≤ s % 4) : (if s.sqrt^2 = s then (1 : ℚ) else 0) = 0 := by
  apply if_neg
  intro he
  have ht := congrArg (· % 4) he
  rw [Nat.pow_mod] at ht
  have hb := Nat.mod_lt s.sqrt (by decide : 0 < 4)
  interval_cases h : s.sqrt % 4 <;> simp_all <;> omega

private theorem squareEntry_four (s : ℕ) : 
    (if (4*s).sqrt^2 = 4*s then (1 : ℚ) else 0) = (if s.sqrt^2 = s then (1 : ℚ) else 0) := by
  have he : (4*s).sqrt ^ 2 = 4*s ↔ s.sqrt ^ 2 = s := by
    constructor
    · intro h
      let t := (4*s).sqrt
      have ht : t ^ 2 = 4*s := h
      have heven : t % 2 = 0 := by
        have hm := congrArg (· % 2) ht
        rw [Nat.pow_mod] at hm
        rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
        · exact h0
        · simp [h1] at hm
          omega
      have hd : t = 2*(t/2) := by omega
      have hs : s = (t/2)^2 := by
        rw [hd] at ht
        nlinarith
      conv_lhs => rw [hs, Nat.sqrt_eq']
      exact hs.symm
    · intro h
      have hs : 4*s = (2*s.sqrt)^2 := by nlinarith
      calc
        (4*s).sqrt ^ 2 = (2*s.sqrt)^2 := by rw [hs, Nat.sqrt_eq']
        _ = 4*s := hs.symm
  simp only [he]

def deskSchur (n : ℕ) : Prop :=
  let m := (n-1)/4
  let S (i : Fin n) := ∃ k : Fin m,
    i.val = 4*k.val+2 ∨ i.val = 4*k.val+3 ∨ i.val = 4*k.val+4
  let R (i : Fin n) := ¬ S i
  let T : Matrix (Fin n) (Fin n) ℚ := fun i j =>
    let t := i.val+j.val+2
    if t.sqrt^2 = t then 1 else 0
  (T.toBlock R R - T.toBlock R S * (T.toBlock S S)⁻¹ * T.toBlock S R).det ≠ 0

theorem desk_from_det (n : ℕ) (hn : 89 ≤ n) (hm : OeisA228624.a ((n-1)/4) ≠ 0)
    (hd : OeisA228624.a n ≠ 0) : deskSchur n := by
  let m := (n-1)/4
  let squareEntry (s : ℕ) : ℚ := if s.sqrt ^ 2 = s then 1 else 0
  let A (d : ℕ) : Matrix (Fin d) (Fin d) ℚ := fun i j => squareEntry (i.val+j.val+2)
  let B : Matrix (Fin m) (Fin m) ℚ := fun i j => squareEntry (4*(i.val+j.val+2)+1)
  let S (i : Fin n) := ∃ k : Fin m,
    i.val = 4*k.val+2 ∨ i.val = 4*k.val+3 ∨ i.val = 4*k.val+4
  let R (i : Fin n) := ¬ S i
  let P := (A n).toBlock S S
  -- Reverse the three column families. In this order the pivot is
  -- [A,0,0; B,A,0; 0,B,A], with A of order m.
  let idx : Fin m ⊕ (Fin m ⊕ Fin m) → {i : Fin n // S i}
    | .inl k => ⟨⟨4*k.val+2, by have := k.isLt; dsimp [m] at this; omega⟩, k, Or.inl rfl⟩
    | .inr (.inl k) => ⟨⟨4*k.val+3, by have := k.isLt; dsimp [m] at this; omega⟩, k, Or.inr (Or.inl rfl)⟩
    | .inr (.inr k) => ⟨⟨4*k.val+4, by have := k.isLt; dsimp [m] at this; omega⟩, k, Or.inr (Or.inr rfl)⟩
  have hinj : Function.Injective idx := by
    rintro (i|i|i) (j|j|j) h
    all_goals have hv := congrArg (fun t : {i : Fin n // S i} => t.val.val) h
    all_goals simp [idx] at hv ⊢; omega
  have hsurj : Function.Surjective idx := by
    rintro ⟨i,k,h|h|h⟩
    · exact ⟨.inl k, Subtype.ext (Fin.ext h.symm)⟩
    · exact ⟨.inr (.inl k), Subtype.ext (Fin.ext h.symm)⟩
    · exact ⟨.inr (.inr k), Subtype.ext (Fin.ext h.symm)⟩
  let rows := Equiv.ofBijective idx ⟨hinj,hsurj⟩
  let rev : Equiv.Perm (Fin m ⊕ (Fin m ⊕ Fin m)) :=
    { toFun := fun | .inl i => .inr (.inr i) | .inr (.inl i) => .inr (.inl i) | .inr (.inr i) => .inl i
      invFun := fun | .inl i => .inr (.inr i) | .inr (.inl i) => .inr (.inl i) | .inr (.inr i) => .inl i
      left_inv := by rintro (i|i|i) <;> rfl
      right_inv := by rintro (i|i|i) <;> rfl }
  let cols := rev.trans rows
  have hp : P.submatrix rows cols =
      fromBlocks (A m) 0 (Matrix.fromRows B 0) (fromBlocks (A m) 0 B (A m)) := by
    ext (i|i|i) (j|j|j)
    · change squareEntry (4*i.val+2+(4*j.val+4)+2) = squareEntry (i.val+j.val+2)
      rw [show 4*i.val+2+(4*j.val+4)+2 = 4*(i.val+j.val+2) by omega]
      exact squareEntry_four _
    · change squareEntry (4*i.val+2+(4*j.val+3)+2) = 0
      apply squareEntry_zero
      omega
    · change squareEntry (4*i.val+2+(4*j.val+2)+2) = 0
      apply squareEntry_zero
      omega
    · change squareEntry (4*i.val+3+(4*j.val+4)+2) = squareEntry (4*(i.val+j.val+2)+1)
      congr 1
      omega
    · change squareEntry (4*i.val+3+(4*j.val+3)+2) = squareEntry (i.val+j.val+2)
      rw [show 4*i.val+3+(4*j.val+3)+2 = 4*(i.val+j.val+2) by omega]
      exact squareEntry_four _
    · change squareEntry (4*i.val+3+(4*j.val+2)+2) = 0
      apply squareEntry_zero
      omega
    · change squareEntry (4*i.val+4+(4*j.val+4)+2) = 0
      apply squareEntry_zero
      omega
    · change squareEntry (4*i.val+4+(4*j.val+3)+2) = squareEntry (4*(i.val+j.val+2)+1)
      congr 1
      omega
    · change squareEntry (4*i.val+4+(4*j.val+2)+2) = squareEntry (i.val+j.val+2)
      rw [show 4*i.val+4+(4*j.val+2)+2 = 4*(i.val+j.val+2) by omega]
      exact squareEntry_four _
  have hsmall : (A m).det ≠ 0 := by
    rw [show (A m).det = _ from det_A m]
    exact_mod_cast hm
  have hu : IsUnit P := (isUnit_submatrix_equiv rows cols).mp <| (isUnit_iff_isUnit_det _).mpr <| by
    rw [hp, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hsmall (mul_ne_zero hsmall hsmall))
  have hpdet := (isUnit_iff_isUnit_det _).mp hu
  let := invertibleOfIsUnitDet P hpdet
  let e := Equiv.sumCompl S
  have hblock : (A n).submatrix e e =
      fromBlocks P ((A n).toBlock S R) ((A n).toBlock R S) ((A n).toBlock R R) := by
    ext (i|i) (j|j) <;> rfl
  have hnz : ((A n).submatrix e e).det ≠ 0 := by
    rw [det_submatrix_equiv_self,show (A n).det = _ from det_A n]
    exact_mod_cast hd
  rw [hblock,det_fromBlocks₁₁,invOf_eq_nonsing_inv] at hnz
  exact (mul_ne_zero_iff.mp hnz).2

/-- In each window beyond 88 an odd determinant gives a certified size for
the precise Schur-complement implication on the active desk. -/
theorem desk_window (N : ℕ) (hN : 88 ≤ N) :
    ∃ n, N < n ∧ n ≤ cap N ∧ ¬(2 : ℤ) ∣ OeisA228624.a n ∧
      (OeisA228624.a ((n-1)/4) ≠ 0 → deskSchur n) := by
  obtain ⟨n,hlo,hhi,hnz⟩ := window (ZMod 2) N
  have hodd : ¬ (2:ℤ) ∣ OeisA228624.a n := fun h =>
    hnz ((cast_det 2 n).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h))
  exact ⟨n,hlo,hhi,hodd,fun hm => desk_from_det n (by omega) hm
    (fun h => hodd (h ▸ dvd_zero _))⟩
end
end Desk

#print axioms desk_window
#print axioms even_ninety
#print axioms skipped_det
#print axioms common_pivot
#print axioms border_step
#print axioms next_det
#print axioms window
#print axioms gcd_window
end SquareHankelGaps
