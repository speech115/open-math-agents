import FormalConjectures.ErdosProblems.«1107»
import Mathlib

/-! First-order lifting for the ternary forms used in the Moroz reduction. -/
namespace Erdos1107Lift

/-- At a point with an invertible z-derivative, the two free residue
increments uniquely determine the third, for every prescribed defect. -/
def correctionEquiv {K : Type*} [Field K] (a b c d : K) (hc : c ≠ 0) :
    K × K ≃ {v : K × K × K // a*v.1 + b*v.2.1 + c*v.2.2 = d} where
  toFun w := ⟨(w.1,w.2,(d-a*w.1-b*w.2)/c), by field_simp; ring⟩
  invFun v := (v.val.1, v.val.2.1)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,j,k⟩,h⟩
    apply Subtype.ext
    simp only [Prod.mk.injEq, true_and]
    apply (div_eq_iff hc).mpr
    linear_combination -h

theorem count_corrections (p : ℕ) [Fact p.Prime] (a b c d : ZMod p) (hc : c ≠ 0) :
    Nat.card {v : ZMod p × ZMod p × ZMod p // a*v.1 + b*v.2.1 + c*v.2.2 = d} = p^2 := by
  rw [← Nat.card_congr (correctionEquiv a b c d hc), Nat.card_prod, Nat.card_zmod, pow_two]

/-- The quadratic remainder vanishes at the next prime-power level. -/
theorem linearize (A p x y z i j k : ℤ) (r : ℕ) :
    (x+p^(r+1)*i)^2 + (y+p^(r+1)*j)^2 + A*(z+p^(r+1)*k)^2 ≡
      x^2+y^2+A*z^2 + p^(r+1)*(2*x*i+2*y*j+2*A*z*k) [ZMOD p^(r+2)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-(p^r * (i^2+j^2+A*k^2)), ?_⟩
  ring

/-- All representatives at the next level above a fixed residue. -/
abbrev CoordinateLift (p q : ℕ) (x : Fin q) := {w : Fin (p*q) // w.modNat = x}

private def digitEquiv (p q : ℕ) (x : Fin q) : Fin p ≃ CoordinateLift p q x where
  toFun i := ⟨finProdFinEquiv (i,x), congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,x))⟩
  invFun w := w.val.divNat
  left_inv i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,x))
  right_inv := by
    rintro ⟨w,hw⟩
    apply Subtype.ext
    exact hw ▸ finProdFinEquiv.apply_symm_apply w

private def residueDigit (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun a := ⟨a.val, a.val_lt⟩
  invFun i := i.val
  left_inv := ZMod.natCast_zmod_val
  right_inv i := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])

private theorem lift_iff_linear (p : ℕ) [Fact p.Prime] (r : ℕ) (A x y z d : ℤ)
    (i j k : ZMod p) :
    (x+(p:ℤ)^(r+1)*i.val)^2 + (y+(p:ℤ)^(r+1)*j.val)^2 +
        A*(z+(p:ℤ)^(r+1)*k.val)^2 ≡ x^2+y^2+A*z^2 + (p:ℤ)^(r+1)*d [ZMOD (p:ℤ)^(r+2)] ↔
      (2*x : ℤ)* (i : ZMod p) + (2*y : ℤ)*j + (2*A*z : ℤ)*k = d := by
  have lin := linearize A p x y z i.val j.val k.val r
  rw [show (p:ℤ)^(r+2) = (p:ℤ)^(r+1)*p by ring] at lin ⊢
  refine (Iff.intro (fun h => lin.symm.trans h) (fun h => lin.trans h)).trans ?_
  refine (Iff.intro (Int.ModEq.add_left_cancel' _) (Int.ModEq.add_left _)).trans ?_
  rw [Int.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero))]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    ZMod.natCast_zmod_val] using
    (ZMod.intCast_eq_intCast_iff (2*x*i.val + 2*y*j.val + 2*A*z*k.val) d p).symm

private abbrev Triple (T : Type*) := T × T × T

private def swapEnds {T : Type*} : Triple T ≃ Triple T where
  toFun w := (w.2.2, w.2.1, w.1)
  invFun w := (w.2.2, w.2.1, w.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem count_regular (p : ℕ) [Fact p.Prime] (a b c d : ZMod p)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Nat.card {v : Triple (ZMod p) // a*v.1+b*v.2.1+c*v.2.2 = d} = p^2 := by
  rcases h with ha | hb | hc
  · refine (Nat.card_congr (swapEnds.subtypeEquiv (q := fun v => c*v.1+b*v.2.1+a*v.2.2=d) ?_)).trans
      (count_corrections _ _ _ _ _ ha)
    intro v
    dsimp [swapEnds]
    constructor <;> intro h <;> linear_combination h
  · let e := (Equiv.refl (ZMod p)).prodCongr (Equiv.prodComm (ZMod p) (ZMod p))
    refine (Nat.card_congr (e.subtypeEquiv (q := fun v => a*v.1+c*v.2.1+b*v.2.2=d) ?_)).trans
      (count_corrections _ _ _ _ _ hb)
    intro v
    change (a*v.1+b*v.2.1+c*v.2.2=d) ↔ (a*v.1+c*v.2.2+b*v.2.1=d)
    constructor <;> intro h <;> linear_combination h
  · exact count_corrections _ _ _ _ _ hc

private theorem fibre_card (p : ℕ) [Fact p.Prime] (r : ℕ) (A n : ℤ)
    (x y z : Fin (p^(r+1))) (d : ℤ)
    (hn : n = (x.val:ℤ)^2+(y.val:ℤ)^2+A*(z.val:ℤ)^2+(p:ℤ)^(r+1)*d) :
    Nat.card {w : CoordinateLift p _ x × CoordinateLift p _ y × CoordinateLift p _ z //
      (w.1.val.val : ℤ)^2 + (w.2.1.val.val : ℤ)^2 + A*(w.2.2.val.val : ℤ)^2 ≡ n
        [ZMOD (p:ℤ)^(r+2)]} = Nat.card {v : Triple (ZMod p) //
      (2*x.val : ZMod p)*v.1+(2*y.val : ZMod p)*v.2.1+(2*(A : ZMod p)*z.val)*v.2.2 = d} := by
  let e (w : Fin (p^(r+1))) := (residueDigit p).trans (digitEquiv p _ w)
  let E := (e x).prodCongr ((e y).prodCongr (e z))
  let cond (v : Triple (ZMod p)) :=
    (2*x.val : ZMod p)*v.1+(2*y.val : ZMod p)*v.2.1+(2*(A : ZMod p)*z.val)*v.2.2 = d
  apply (Nat.card_congr (E.subtypeEquiv (p := cond) ?_)).symm
  rintro ⟨i,j,k⟩
  rw [hn]
  change cond (i,j,k) ↔
    ((x.val+p^(r+1)*i.val : ℕ):ℤ)^2 + ((y.val+p^(r+1)*j.val : ℕ):ℤ)^2 +
      A*((z.val+p^(r+1)*k.val : ℕ):ℤ)^2 ≡ _ [ZMOD _]
  simpa [cond] using (lift_iff_linear p r A x.val y.val z.val d i j k).symm

/-- A nonsingular solution modulo p^(r+1) has exactly p² distinct lifts
solving the same ternary equation modulo p^(r+2). -/
theorem count_solution_lifts (p : ℕ) [Fact p.Prime] (r : ℕ) (A n : ℤ)
    (x y z : Fin (p^(r+1)))
    (hbase : (x.val:ℤ)^2 + (y.val:ℤ)^2 + A*(z.val:ℤ)^2 ≡ n [ZMOD (p:ℤ)^(r+1)])
    (hs : (2*(x.val : ZMod p) ≠ 0) ∨ (2*(y.val : ZMod p) ≠ 0) ∨ (2*(A : ZMod p)*z.val ≠ 0)) :
    Nat.card {w : CoordinateLift p _ x × CoordinateLift p _ y × CoordinateLift p _ z //
      (w.1.val.val : ℤ)^2 + (w.2.1.val.val : ℤ)^2 + A*(w.2.2.val.val : ℤ)^2 ≡ n
        [ZMOD (p:ℤ)^(r+2)]} = p^2 := by
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp hbase
  rw [fibre_card p r A n x y z d (by linarith)]
  exact count_regular p _ _ _ _ hs

/-- If all three derivatives vanish modulo p, the entire fibre survives
exactly when the original representatives already solve the next congruence. -/
theorem count_singular_lifts (p : ℕ) [Fact p.Prime] (r : ℕ) (A n : ℤ)
    (x y z : Fin (p^(r+1)))
    (hbase : (x.val:ℤ)^2 + (y.val:ℤ)^2 + A*(z.val:ℤ)^2 ≡ n [ZMOD (p:ℤ)^(r+1)])
    (hx : (2*x.val : ZMod p) = 0) (hy : (2*y.val : ZMod p) = 0)
    (hz : 2*(A : ZMod p)*z.val = 0) :
    Nat.card {w : CoordinateLift p _ x × CoordinateLift p _ y × CoordinateLift p _ z //
      (w.1.val.val : ℤ)^2 + (w.2.1.val.val : ℤ)^2 + A*(w.2.2.val.val : ℤ)^2 ≡ n
        [ZMOD (p:ℤ)^(r+2)]} =
      if (x.val:ℤ)^2+(y.val:ℤ)^2+A*(z.val:ℤ)^2 ≡ n [ZMOD (p:ℤ)^(r+2)] then p^3 else 0 := by
  classical
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp hbase
  have hn : n = (x.val:ℤ)^2+(y.val:ℤ)^2+A*(z.val:ℤ)^2+(p:ℤ)^(r+1)*d := by linarith
  rw [fibre_card p r A n x y z d hn]
  have htest := lift_iff_linear p r A x.val y.val z.val d 0 0 0
  simp only [ZMod.val_zero, CharP.cast_eq_zero, mul_zero, add_zero] at htest
  rw [← hn] at htest
  split_ifs with h
  · have hd0 := htest.mp h
    simp [hx, hy, hz, ← hd0, Triple, pow_succ, mul_assoc]
  · have hd0 := fun he => h (htest.mpr he)
    simp only [hx, hy, hz, zero_mul, add_zero]
    have : IsEmpty {v : Triple (ZMod p) // (0 : ZMod p) = d} := ⟨fun v => hd0 v.property⟩
    exact Nat.card_of_isEmpty

/-- Canonical triples representing n modulo m. -/
def Representations (m : ℕ) (A n : ℤ) :=
  {v : Fin m × Fin m × Fin m //
    (v.1.val : ℤ)^2 + (v.2.1.val : ℤ)^2 + A*(v.2.2.val : ℤ)^2 ≡ n [ZMOD (m:ℤ)]}

private abbrev Above (p q : ℕ) (A n : ℤ) (v : Representations q A n) :=
  {w : CoordinateLift p q v.val.1 × CoordinateLift p q v.val.2.1 × CoordinateLift p q v.val.2.2 //
    (w.1.val.val : ℤ)^2 + (w.2.1.val.val : ℤ)^2 + A*(w.2.2.val.val : ℤ)^2 ≡ n [ZMOD ((p*q:ℕ):ℤ)]}

private def allFibres (p q : ℕ) (A n : ℤ) :
    Representations (p*q) A n ≃ (v : Representations q A n) × Above p q A n v where
  toFun := by
    rintro ⟨⟨x,y,z⟩,h⟩
    have red (u : Fin (p*q)) : (u.modNat.val : ℤ) ≡ u.val [ZMOD (q:ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have hlow := (((red x).pow 2).add ((red y).pow 2)).add (((red z).pow 2).mul_left A)
    have hdvd : (q:ℤ) ∣ ((p*q:ℕ):ℤ) := by push_cast; exact dvd_mul_left _ _
    refine ⟨⟨(x.modNat,y.modNat,z.modNat), hlow.trans (h.of_dvd hdvd)⟩, ?_⟩
    exact ⟨(⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩),h⟩
  invFun v := ⟨(v.2.val.1.val,v.2.val.2.1.val,v.2.val.2.2.val),v.2.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨x,y,z⟩,hb⟩,⟨⟨⟨X,hX⟩,⟨Y,hY⟩,⟨Z,hZ⟩⟩,h⟩⟩
    change X.modNat = x at hX
    change Y.modNat = y at hY
    change Z.modNat = z at hZ
    subst x; subst y; subst z
    rfl

private theorem regular_step (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (A n : ℤ)
    (hn : ¬ (p:ℤ) ∣ n) (r : ℕ) :
    Nat.card (Representations (p^(r+2)) A n) =
      Nat.card (Representations (p^(r+1)) A n) * p^2 := by
  let q := p^(r+1)
  have hf (v : Representations q A n) : Nat.card (Above p q A n v) = p^2 := by
    obtain ⟨⟨x,y,z⟩,hv⟩ := v
    have hv' : (x.val:ℤ)^2+(y.val:ℤ)^2+A*(z.val:ℤ)^2 ≡ n [ZMOD (p:ℤ)^(r+1)] := by
      simpa [q] using hv
    have hpdiv : (p:ℤ) ∣ (p:ℤ)^(r+1) := by rw [pow_succ]; exact dvd_mul_left _ _
    have he := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hv'.of_dvd hpdiv)
    push_cast at he
    have hn' : (n : ZMod p) ≠ 0 := by simpa only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hn
    have h2 : (2 : ZMod p) ≠ 0 := by
      rw [show (2:ZMod p) = ((2:ℕ):ZMod p) by norm_num, ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    have hs : (2*x.val : ZMod p) ≠ 0 ∨ (2*y.val : ZMod p) ≠ 0 ∨ 2*(A:ZMod p)*z.val ≠ 0 := by
      by_contra! h
      have hx := (mul_eq_zero.mp h.1).resolve_left h2
      have hy := (mul_eq_zero.mp h.2.1).resolve_left h2
      have haz : (A:ZMod p)*z.val = 0 :=
        (mul_eq_zero.mp (show 2*((A:ZMod p)*z.val) = 0 by rw [← mul_assoc]; exact h.2.2)).resolve_left h2
      apply hn'
      linear_combination -he + (x.val : ZMod p)*hx + (y.val : ZMod p)*hy + (z.val : ZMod p)*haz
    simpa only [Above, q, Nat.cast_mul, Nat.cast_pow, ← pow_succ', Nat.add_assoc] using
      count_solution_lifts p r A n x y z hv' hs
  rw [show p^(r+2) = p*q from pow_succ' p (r+1), Nat.card_congr (allFibres p q A n)]
  classical
  let : Fintype (Representations q A n) := inferInstanceAs (Fintype {v : Fin q × Fin q × Fin q // _})
  rw [Nat.card_sigma]
  simp_rw [hf]
  simp [Nat.card_eq_fintype_card,q]

/-- A unit target at an odd prime makes every solution nonsingular, so
the base count determines the number of triples at all positive levels. -/
theorem count_at_unit (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (A n : ℤ)
    (hn : ¬ (p:ℤ) ∣ n) (r : ℕ) :
    Nat.card (Representations (p^(r+1)) A n) = Nat.card (Representations p A n) * (p^2)^r := by
  induction r with
  | zero => simp
  | succ r ih => rw [regular_step p hp A n hn r, ih, pow_succ (p^2), mul_assoc]

private theorem five_base_table : ∀ d : ZMod 5, d ≠ 0 →
      Fintype.card {v : Fin 5 × Fin 5 × Fin 5 //
        (v.1.val : ZMod 5)^2 + (v.2.1.val : ZMod 5)^2 = d} = 20 := by decide

/-- The local count at five for either Moroz form, and in fact whenever 5 divides A. -/
theorem count_five (A n : ℤ) (hA : 5 ∣ A) (hn : ¬ 5 ∣ n) (r : ℕ) :
    Nat.card (Representations (5^(r+1)) A n) = 20*25^r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [count_at_unit 5 (by decide) A n hn]
  have hA' : (A : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hA
  have hn' : (n : ZMod 5) ≠ 0 := fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have eqv := Equiv.subtypeEquivRight (fun v : Fin 5 × Fin 5 × Fin 5 =>
    (ZMod.intCast_eq_intCast_iff ((v.1.val:ℤ)^2+(v.2.1.val:ℤ)^2+A*(v.2.2.val:ℤ)^2) n 5).symm)
  have hbase : Nat.card (Representations 5 A n) = 20 := by
    unfold Representations
    rw [Nat.card_congr eqv]
    simpa [hA', Nat.card_eq_fintype_card] using five_base_table n hn'
  rw [hbase]
  norm_num

section FiniteField

variable {K : Type*} [Field K]

/-- Rotate the binary form by a vector of nonzero norm. -/
private def rotate (a b : K) (h : a^2+b^2 ≠ 0) : K × K ≃ K × K where
  toFun v := (a*v.1+b*v.2,b*v.1-a*v.2)
  invFun v := ((a*v.1+b*v.2)/(a^2+b^2),(b*v.1-a*v.2)/(a^2+b^2))
  left_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring

private def splitForm (A : K) (hA : A ≠ 0) (h2 : (2:K) ≠ 0) : (K × K) × K ≃ K × K × K where
  toFun v := (A*v.2+v.1.1,A*v.2-v.1.1,v.1.2)
  invFun v := (((v.1-v.2.1)/2,v.2.2),(v.1+v.2.1)/(2*A))
  left_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    apply Prod.ext
    · apply Prod.ext <;> dsimp
      field_simp
      ring
    · dsimp; field_simp; ring
  right_inv := by
    rintro ⟨u,v,w⟩
    apply Prod.ext
    · dsimp; field_simp; ring
    · apply Prod.ext <;> dsimp
      field_simp
      ring

private abbrev SplitSolutions (s : K) := {v : K × K × K // v.1*v.2.1 = s + v.2.2^2}

private def ternarySplit (A n a b : K) (hA : A ≠ 0) (h2 : (2:K) ≠ 0) (hab : a^2+b^2 = -A) :
    {v : K × K × K // v.1^2+v.2.1^2+A*v.2.2^2=n} ≃ SplitSolutions (A*n) := by
  have hnorm : a^2+b^2 ≠ 0 := hab ▸ neg_ne_zero.mpr hA
  let e := (Equiv.prodAssoc K K K).symm |>.trans ((rotate a b hnorm).prodCongr (Equiv.refl K))
    |>.trans (splitForm A hA h2)
  refine e.subtypeEquiv ?_
  rintro ⟨x,y,z⟩
  change x^2+y^2+A*z^2=n ↔ (A*z+(a*x+b*y))*(A*z-(a*x+b*y))= A*n+(b*x-a*y)^2
  have hid : (A*z+(a*x+b*y))*(A*z-(a*x+b*y))-(A*n+(b*x-a*y)^2) =
      A*(x^2+y^2+A*z^2-n) := by linear_combination -(x^2+y^2)*hab
  rw [← sub_eq_zero, ← sub_eq_zero (a := (A*z+_)*_), hid, mul_eq_zero, or_iff_right hA]

/-- Nonzero first coordinate gives a free pair (unit, w). At zero the
second coordinate is free and w must be a square root of -s. -/
private noncomputable def splitCountEquiv (s : K) :
    SplitSolutions s ≃ (Kˣ × K) ⊕ (K × {w : K // w^2 = -s}) := by
  classical
  refine Equiv.symm { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro (⟨u,w⟩ | ⟨v,w,hw⟩)
    · exact ⟨(u,(s+w^2)/(u:K),w),by field_simp⟩
    · exact ⟨(0,v,w),by dsimp; rw [hw]; ring⟩
  · rintro ⟨⟨u,v,w⟩,h⟩
    exact if hu : u = 0 then Sum.inr (v,⟨w,by simpa [hu,eq_neg_iff_add_eq_zero,add_comm] using h.symm⟩)
      else Sum.inl (Units.mk0 u hu,w)
  · rintro (⟨u,w⟩ | ⟨v,w,hw⟩) <;> simp
  · rintro ⟨⟨u,v,w⟩,h⟩
    change u*v = s+w^2 at h
    by_cases hu : u = 0
    · subst u; simp
    · simp [hu,← h]

end FiniteField

/-- Base count of the ternary form at every odd prime not dividing A.
The quadratic character is zero at the zero target. -/
theorem count_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (A n : ℤ) (hA : ¬ (p:ℤ) ∣ A) :
    (Nat.card (Representations p A n) : ℤ) =
      (p:ℤ)^2 + p * quadraticChar (ZMod p) (-(A:ZMod p)*n) := by
  classical
  let K := ZMod p
  have hA' : (A:K) ≠ 0 := fun h => hA ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have h2 : (2:K) ≠ 0 := by
    rw [show (2:K) = ((2:ℕ):K) by norm_num, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p (-(A:K))
  let e := (residueDigit p).symm
  let eqv := e.prodCongr (e.prodCongr e)
  have E : Representations p A n ≃ {v : K × K × K // v.1^2+v.2.1^2+(A:K)*v.2.2^2=n} :=
    eqv.subtypeEquiv (by
      rintro ⟨x,y,z⟩
      change _ ↔ (x.val:K)^2+(y.val:K)^2+(A:K)*(z.val:K)^2=n
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rfl)
  rw [Nat.card_congr ((E.trans (ternarySplit _ _ a b hA' h2 hab)).trans (splitCountEquiv _)),
    Nat.card_sum, Nat.card_prod, Nat.card_prod]
  have hroots := quadraticChar_card_sqrts (F := K) (by simpa only [K, ZMod.ringChar_zmod_n] using hp) (-(A:K)*(n:K))
  have hr : (Nat.card {w : K // w^2 = -((A:K)*(n:K))} : ℤ) =
      quadraticChar K (-(A:K)*(n:K)) + 1 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at hroots
    rw [← neg_mul]
    convert hroots using 2
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  push_cast
  rw [hr]
  have hu : Nat.card Kˣ = p-1 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card_units p
  have hk : Nat.card K = p := Nat.card_zmod p
  rw [hu,hk,Nat.cast_sub (Fact.out : p.Prime).one_le]
  push_cast
  ring

/-- Combining the finite-field count with regular lifting gives the
complete local count at p not dividing 2An. -/
theorem count_good_powers (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (A n : ℤ) (hA : ¬ (p:ℤ) ∣ A) (hn : ¬ (p:ℤ) ∣ n) (r : ℕ) :
    (Nat.card (Representations (p^(r+1)) A n) : ℤ) =
      ((p:ℤ)^2 + p * quadraticChar (ZMod p) (-(A:ZMod p)*n)) * ((p:ℤ)^2)^r := by
  rw [count_at_unit p hp A n hn, Nat.cast_mul, count_prime p hp A n hA]
  push_cast
  rfl

#print axioms count_good_powers
#print axioms count_prime
#print axioms count_at_unit
#print axioms count_five
#print axioms count_singular_lifts
#print axioms count_solution_lifts
#print axioms count_corrections
#print axioms linearize
end Erdos1107Lift
