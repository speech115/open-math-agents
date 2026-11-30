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

#print axioms count_singular_lifts
#print axioms count_solution_lifts
#print axioms count_corrections
#print axioms linearize
end Erdos1107Lift
