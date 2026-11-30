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

/-- At least one canonical coordinate remains nonzero modulo p. -/
def PrimitiveAt (p : ℕ) {m : ℕ} (v : Fin m × Fin m × Fin m) : Prop :=
  v.1.val % p ≠ 0 ∨ v.2.1.val % p ≠ 0 ∨ v.2.2.val % p ≠ 0

abbrev PrimitiveReps (p m : ℕ) (A n : ℤ) :=
  {v : Representations m A n // PrimitiveAt p v.val}

private theorem primitive_step (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (A n : ℤ) (hA : ¬ (p:ℤ) ∣ A) (r : ℕ) :
    Nat.card (PrimitiveReps p (p^(r+2)) A n) =
      Nat.card (PrimitiveReps p (p^(r+1)) A n) * p^2 := by
  classical
  let q := p^(r+1)
  have hpq : p ∣ q := by dsimp [q]; rw [pow_succ]; exact dvd_mul_left _ _
  let e := allFibres p q A n
  have er : PrimitiveReps p (p*q) A n ≃
      (v : PrimitiveReps p q A n) × Above p q A n v.val :=
    (e.subtypeEquiv (q := fun w => PrimitiveAt p w.1.val) (by
      rintro ⟨⟨x,y,z⟩,h⟩
      change PrimitiveAt p (x,y,z) ↔ PrimitiveAt p (x.modNat,y.modNat,z.modNat)
      simp only [PrimitiveAt, Fin.modNat, Nat.mod_mod_of_dvd _ hpq])).trans
        (Equiv.subtypeSigmaEquiv (Above p q A n) (fun v => PrimitiveAt p v.val))
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [show (2:ZMod p) = ((2:ℕ):ZMod p) by norm_num, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  have hAz : (A:ZMod p) ≠ 0 := fun h => hA ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have nz {a : ℕ} (h : a % p ≠ 0) : (a:ZMod p) ≠ 0 :=
    fun h' => h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h'))
  have hf (v : PrimitiveReps p q A n) : Nat.card (Above p q A n v.val) = p^2 := by
    obtain ⟨⟨⟨x,y,z⟩,hv⟩,hprim⟩ := v
    have hv' : (x.val:ℤ)^2+(y.val:ℤ)^2+A*(z.val:ℤ)^2 ≡ n [ZMOD (p:ℤ)^(r+1)] := by
      simpa [q] using hv
    have hs : (2*x.val : ZMod p) ≠ 0 ∨ (2*y.val : ZMod p) ≠ 0 ∨ 2*(A:ZMod p)*z.val ≠ 0 := by
      rcases hprim with hx | hy | hz
      · exact Or.inl (mul_ne_zero h2 (nz hx))
      · exact Or.inr (Or.inl (mul_ne_zero h2 (nz hy)))
      · exact Or.inr (Or.inr (mul_ne_zero (mul_ne_zero h2 hAz) (nz hz)))
    simpa only [Above,q,Nat.cast_mul,Nat.cast_pow,← pow_succ',Nat.add_assoc] using
      count_solution_lifts p r A n x y z hv' hs
  rw [show p^(r+2) = p*q from pow_succ' p (r+1), Nat.card_congr er]
  let : Fintype (Representations q A n) := inferInstanceAs (Fintype {v : Fin q × Fin q × Fin q // _})
  rw [Nat.card_sigma]
  simp_rw [hf]
  simp [Nat.card_eq_fintype_card,q]

/-- For p dividing n but not 2A the primitive contribution has density 1-p⁻². -/
theorem count_primitive_at_divisor (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (A n : ℤ) (hA : ¬ (p:ℤ) ∣ A) (hn : (p:ℤ) ∣ n) (r : ℕ) :
    Nat.card (PrimitiveReps p (p^(r+1)) A n) = (p^2-1)*(p^2)^r := by
  induction r with
  | zero =>
    classical
    simp only [zero_add,pow_one,pow_zero,mul_one]
    have hzero : (n:ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
    have ht : Nat.card (Representations p A n) = p^2 := by
      have h := count_prime p hp A n hA
      simp only [hzero,mul_zero,MulChar.map_zero,add_zero] at h
      exact_mod_cast h
    let o : Representations p A n := ⟨(0,0,0),by simpa using (Int.modEq_zero_iff_dvd.mpr hn).symm⟩
    have e : PrimitiveReps p p A n ≃ {v : Representations p A n // v ≠ o} :=
      Equiv.subtypeEquivRight (by
        rintro ⟨⟨x,y,z⟩,h⟩
        change PrimitiveAt p (x,y,z) ↔ _
        simp only [PrimitiveAt,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt,Nat.mod_eq_of_lt z.isLt]
        change _ ↔ ¬ (⟨(x,y,z),h⟩ : Representations p A n) = o
        rw [Subtype.ext_iff]
        change _ ↔ (x,y,z) ≠ (0,0,0)
        simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,Fin.val_zero,not_and_or])
    let : Fintype (Representations p A n) := inferInstanceAs (Fintype {v : Fin p × Fin p × Fin p // _})
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = o),
      Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, ht]
  | succ r ih => rw [primitive_step p hp A n hA r, ih, pow_succ (p^2), mul_assoc]

private theorem primitive_of_square_not_dvd (p m : ℕ) (A n : ℤ)
    (hm : (p:ℤ)^2 ∣ (m:ℤ)) (hn : ¬ (p:ℤ)^2 ∣ n) (v : Representations m A n) :
    PrimitiveAt p v.val := by
  obtain ⟨⟨x,y,z⟩,hv⟩ := v
  by_contra h
  simp only [PrimitiveAt,not_or,not_not] at h
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero h.1
  obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero h.2.1
  obtain ⟨c,hc⟩ := Nat.dvd_of_mod_eq_zero h.2.2
  apply hn
  have he := (hv.of_dvd hm).dvd
  have hQ : (p:ℤ)^2 ∣ (x.val:ℤ)^2+(y.val:ℤ)^2+A*(z.val:ℤ)^2 := by
    refine ⟨(a:ℤ)^2+b^2+A*c^2,?_⟩
    rw [ha,hb,hc]
    push_cast
    ring
  exact (dvd_sub_left hQ).mp he

/-- A target divisible by p exactly once has no imprimitive solutions
at any level from p² on. -/
theorem count_exactly_once (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (A n : ℤ) (hA : ¬ (p:ℤ) ∣ A) (hn : (p:ℤ) ∣ n) (hn2 : ¬ (p:ℤ)^2 ∣ n) (r : ℕ) :
    Nat.card (Representations (p^(r+2)) A n) = (p^2-1)*(p^2)^(r+1) := by
  have hm : (p:ℤ)^2 ∣ ((p^(r+2):ℕ):ℤ) := by push_cast; rw [pow_add]; exact dvd_mul_left _ _
  let e := Equiv.subtypeUnivEquiv (primitive_of_square_not_dvd p _ A n hm hn2)
  exact (Nat.card_congr e).symm.trans (count_primitive_at_divisor p hp A n hA hn (r+1))

/-- One coordinate divisible by p: after dividing by p, its low digit
is modulo q, and its extra high digit modulo p is free. -/
private def scaledDigit (p q : ℕ) [NeZero p] :
    Fin p × Fin q ≃ CoordinateLift (p*q) p 0 :=
  finProdFinEquiv.trans (digitEquiv (p*q) p 0)

private def formAt (A : ℤ) {m : ℕ} (v : Fin m × Fin m × Fin m) : ℤ :=
  (v.1.val:ℤ)^2+(v.2.1.val:ℤ)^2+A*(v.2.2.val:ℤ)^2

private theorem scaled_test (p q : ℕ) [NeZero p] (A m : ℤ) (H : Triple (Fin p)) (v : Triple (Fin q)) :
    let f := scaledDigit p q
    let w := ((f (H.1,v.1)).val,(f (H.2.1,v.2.1)).val,(f (H.2.2,v.2.2)).val)
    formAt A w ≡ (p:ℤ)^2*m [ZMOD (((p*q)*p:ℕ):ℤ)] ↔ formAt A v ≡ m [ZMOD (q:ℤ)] := by
  dsimp only
  let D (h : Fin p) (x : Fin q) : ℤ := x.val + (q:ℤ)*h.val
  have hD (h : Fin p) (x : Fin q) : D h x ≡ x.val [ZMOD (q:ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-(h.val:ℤ),by dsimp [D]; ring⟩
  have vals (h : Fin p) (x : Fin q) : (((scaledDigit p q (h,x)).val.val):ℤ) = p*D h x := by
    change ((0+p*(x.val+q*h.val):ℕ):ℤ) = _
    simp [D]
  let F := (D H.1 v.1)^2+(D H.2.1 v.2.1)^2+A*(D H.2.2 v.2.2)^2
  have he : F ≡ formAt A v [ZMOD (q:ℤ)] :=
    (((hD _ _).pow 2).add ((hD _ _).pow 2)).add (((hD _ _).pow 2).mul_left A)
  simp only [formAt, vals, Nat.cast_mul]
  rw [show (p:ℤ)*q*p = (p:ℤ)^2*q by ring,
    show ((p:ℤ)*D H.1 v.1)^2+((p:ℤ)*D H.2.1 v.2.1)^2+A*((p:ℤ)*D H.2.2 v.2.2)^2 = (p:ℤ)^2*F by dsimp [F]; ring,
    Int.ModEq.mul_left_cancel_iff' (by exact pow_ne_zero _ (by exact_mod_cast (NeZero.ne p)))]
  exact ⟨fun h => he.symm.trans h,fun h => he.trans h⟩

private theorem origin_count (p q : ℕ) [NeZero p] (A m : ℤ) :
    Nat.card {v : Representations ((p*q)*p) A ((p:ℤ)^2*m) // ¬PrimitiveAt p v.val} =
      p^3 * Nat.card (Representations q A m) := by
  let f := scaledDigit p q
  let embed (h : Fin p) (x : Fin q) := (f (h,x)).val
  have hzero (h : Fin p) (x : Fin q) : (embed h x).val % p = 0 := congrArg Fin.val (f (h,x)).property
  let T := {v : Representations ((p*q)*p) A ((p:ℤ)^2*m) // ¬PrimitiveAt p v.val}
  let g (v : Triple (Fin p) × Representations q A m) : T :=
    ⟨⟨(embed v.1.1 v.2.val.1, embed v.1.2.1 v.2.val.2.1, embed v.1.2.2 v.2.val.2.2),
      (scaled_test p q A m v.1 v.2.val).mpr v.2.property⟩,by simp [PrimitiveAt,hzero]⟩
  have inj {h k : Fin p} {x y : Fin q} (e : embed h x = embed k y) : (h,x) = (k,y) :=
    f.injective (Subtype.ext e)
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨⟨i,j,k⟩,⟨⟨a,b,c⟩,hv⟩⟩ ⟨⟨I,J,K⟩,⟨⟨u,v,w⟩,hz⟩⟩ h
      have eq := congrArg (fun x : T => x.val.val) h
      have ex := inj (congrArg Prod.fst eq)
      have ey := inj (congrArg (fun z => z.2.1) eq)
      have ez := inj (congrArg (fun z => z.2.2) eq)
      cases ex; cases ey; cases ez; rfl
    · rintro ⟨⟨⟨x,y,z⟩,hv⟩,ho⟩
      simp only [PrimitiveAt,not_or,not_not] at ho
      obtain ⟨⟨i,a⟩,hx⟩ := f.surjective ⟨x,Fin.ext ho.1⟩
      obtain ⟨⟨j,b⟩,hy⟩ := f.surjective ⟨y,Fin.ext ho.2.1⟩
      obtain ⟨⟨k,c⟩,hz⟩ := f.surjective ⟨z,Fin.ext ho.2.2⟩
      have ex : embed i a = x := congrArg Subtype.val hx
      have ey : embed j b = y := congrArg Subtype.val hy
      have ez : embed k c = z := congrArg Subtype.val hz
      subst x; subst y; subst z
      exact ⟨((i,j,k),⟨(a,b,c),(scaled_test p q A m (i,j,k) (a,b,c)).mp hv⟩),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g bij)]
  simp [Triple,Nat.card_prod,pow_succ,mul_assoc]

/-- Remove two levels at the singular origin; primitive solutions form
the other, disjoint contribution. This also applies to the zero target. -/
theorem count_square_multiple (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (A m : ℤ) (hA : ¬ (p:ℤ) ∣ A) (r : ℕ) :
    Nat.card (Representations (p^(r+2)) A ((p:ℤ)^2*m)) =
      (p^2-1)*(p^2)^(r+1) + p^3*Nat.card (Representations (p^r) A m) := by
  classical
  have hd : (p:ℤ) ∣ (p:ℤ)^2*m := ⟨p*m,by ring⟩
  have prim := count_primitive_at_divisor p hp A ((p:ℤ)^2*m) hA hd (r+1)
  let : Fintype (Representations (p^(r+2)) A ((p:ℤ)^2*m)) :=
    inferInstanceAs (Fintype {v : Fin _ × Fin _ × Fin _ // _})
  let cond (v : Representations (p^(r+2)) A ((p:ℤ)^2*m)) := PrimitiveAt p v.val
  rw [← Nat.card_congr (Equiv.sumCompl cond), Nat.card_sum, prim]
  congr 1
  change Nat.card {v : Representations (p^(r+2)) A ((p:ℤ)^2*m) // ¬ PrimitiveAt p v.val} = _
  rw [show p^(r+2) = (p*p^r)*p by ring]
  exact origin_count p (p^r) A m

#print axioms count_square_multiple
#print axioms count_primitive_at_divisor
#print axioms count_exactly_once
#print axioms count_good_powers
#print axioms count_prime
#print axioms count_at_unit
#print axioms count_five
#print axioms count_singular_lifts
#print axioms count_solution_lifts
#print axioms count_corrections
#print axioms linearize
end Erdos1107Lift
