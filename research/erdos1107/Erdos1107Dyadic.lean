import FormalConjectures.ErdosProblems.«1107»
import Mathlib

/-! Exact dyadic counts in the all-odd sector of x²+y²+A z². -/
namespace Erdos1107Dyadic

/-- For odd c, differences of 2a²+ca are differences of inputs times units. -/
private theorem permutes (r c : ℕ) (hc : Odd c) :
    Function.Bijective (fun a : ZMod (2^r) => 2*a^2+c*a) := by
  apply (Finite.injective_iff_bijective).mp
  intro a b h
  have ho : Odd (2*(a.val+b.val)+c) := by
    obtain ⟨v,hv⟩ := hc
    exact ⟨a.val+b.val+v, by omega⟩
  have hu := (ZMod.isUnit_iff_coprime _ (2^r)).mpr (ho.coprime_two_right.pow_right r)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hu
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  linear_combination h

/-- For each high bit and residue c modulo 4, precisely one middle
digit gives the prescribed square, provided t agrees with c² modulo 8. -/
private theorem unique_middle (r c h : ℕ) (hc : Odd c) (t : ℤ)
    (ht : (c:ℤ)^2 ≡ t [ZMOD 8]) :
    ∃! a : ZMod (2^r), (4*((a.val:ℤ)+2^r*h)+c)^2 ≡ t [ZMOD 8*(2:ℤ)^r] := by
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp ht
  let f (a : ZMod (2^r)) := 2*a^2+c*a
  have hiff (a : ZMod (2^r)) :
      (4*((a.val:ℤ)+2^r*h)+c)^2 ≡ t [ZMOD 8*(2:ℤ)^r] ↔ f a = d := by
    let v : ℤ := a.val + 2^r*h
    have ht' : t = (c:ℤ)^2+8*d := by linarith
    rw [ht', show (4*v+(c:ℤ))^2 = (c:ℤ)^2+8*(2*v^2+c*v) by ring]
    refine (Iff.intro (Int.ModEq.add_left_cancel' _) (Int.ModEq.add_left _)).trans ?_
    rw [Int.ModEq.mul_left_cancel_iff' (by norm_num : (8:ℤ) ≠ 0)]
    have hM : ((2 : ZMod (2^r))^r) = 0 := by exact_mod_cast (ZMod.natCast_self (2^r))
    have hv : (v : ZMod (2^r)) = a := by
      dsimp only [v]
      push_cast
      simp [hM]
    have hcast : ((2*v^2+(c:ℤ)*v : ℤ) : ZMod (2^r)) = f a := by
      push_cast
      rw [hv]
    have eqv := ZMod.intCast_eq_intCast_iff (2*v^2+c*v) d (2^r)
    rw [hcast, Nat.cast_pow, Nat.cast_ofNat] at eqv
    exact eqv.symm
  obtain ⟨a,ha⟩ := (permutes r c hc).surjective (d : ZMod (2^r))
  exact ⟨a,(hiff a).mpr ha,fun b hb => (permutes r c hc).injective (((hiff b).mp hb).trans ha.symm)⟩

/-- Canonical indices for the odd residues modulo 2^(r+3): i represents 2i+1. -/
abbrev OddIndex (r : ℕ) := Fin ((2 * 2^r)*2)

private def digit (m : ℕ) [NeZero m] : ZMod m ≃ Fin m where
  toFun a := ⟨a.val,a.val_lt⟩
  invFun a := a.val
  left_inv := ZMod.natCast_zmod_val
  right_inv a := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt])

private def splitIndex (r : ℕ) : (Fin 2 × ZMod (2^r)) × Fin 2 ≃ OddIndex r :=
  let inner := ((Equiv.refl (Fin 2)).prodCongr (digit (2^r))).trans finProdFinEquiv
  (inner.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

private theorem split_val (r : ℕ) (h b : Fin 2) (a : ZMod (2^r)) :
    ((splitIndex r ((h,a),b)).val : ℤ) = b.val + 2*((a.val:ℤ)+2^r*h.val) := by
  change ((b.val + 2*(a.val + 2^r*h.val) : ℕ) : ℤ) = _
  push_cast
  rfl

private theorem odd_square (i : ℤ) : (2*i+1)^2 ≡ 1 [ZMOD 8] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  push_cast
  generalize (i : ZMod 8) = j
  decide +revert

/-- Projection onto two freely chosen coordinates and two bits; the
remaining digit is uniquely recovered from the square congruence. -/
theorem count_odd_triples (r : ℕ) (A n : ℤ) (hn : n ≡ A+2 [ZMOD 8]) :
    Nat.card {v : OddIndex r × OddIndex r × OddIndex r //
      (2*(v.1.val:ℤ)+1)^2 + (2*(v.2.1.val:ℤ)+1)^2 + A*(2*(v.2.2.val:ℤ)+1)^2 ≡ n
        [ZMOD 8*(2:ℤ)^r]} = 4^(r+3) := by
  let Params := (Fin 2 × Fin 2) × OddIndex r × OddIndex r
  let good (w : Params) (a : ZMod (2^r)) :=
    let x := splitIndex r ((w.1.1,a),w.1.2)
    (2*(x.val:ℤ)+1)^2 + (2*(w.2.1.val:ℤ)+1)^2 + A*(2*(w.2.2.val:ℤ)+1)^2 ≡ n
      [ZMOD 8*(2:ℤ)^r]
  have hg (w : Params) : ∃! a, good w a := by
    let b := w.1.2.val
    let c := 2*b+1
    let Y := (2*(w.2.1.val:ℤ)+1)^2
    let Z := (2*(w.2.2.val:ℤ)+1)^2
    let t := n - Y - A*Z
    have h8 : (c:ℤ)^2 ≡ t [ZMOD 8] := by
      have hc := odd_square (b:ℤ)
      have hy := odd_square (w.2.1.val:ℤ)
      have hz := (odd_square (w.2.2.val:ℤ)).mul_left A
      have h := ((hn.sub hy).sub hz).symm
      dsimp [c,t,Y,Z]
      exact hc.trans (by convert h using 1; ring)
    have h := unique_middle r c w.1.1.val ⟨b,rfl⟩ t h8
    refine (existsUnique_congr ?_).mp h
    intro a
    dsimp only [good]
    rw [split_val]
    have hx : 2*((w.1.2.val:ℤ)+2*((a.val:ℤ)+2^r*w.1.1.val))+1 =
        4*((a.val:ℤ)+2^r*w.1.1.val)+(c:ℤ) := by dsimp [c,b]; ring
    rw [hx]
    change _ ↔ _ + Y + A*Z ≡ n [ZMOD _]
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    dsimp only [t]
    apply Iff.of_eq
    congr 1
    ring
  let join (w : Params) (a : ZMod (2^r)) := (splitIndex r ((w.1.1,a),w.1.2), w.2)
  let sol := {v : OddIndex r × OddIndex r × OddIndex r //
      (2*(v.1.val:ℤ)+1)^2 + (2*(v.2.1.val:ℤ)+1)^2 + A*(2*(v.2.2.val:ℤ)+1)^2 ≡ n
        [ZMOD 8*(2:ℤ)^r]}
  classical
  let proj (v : sol) : Params :=
    let xb := (splitIndex r).symm v.val.1
    ((xb.1.1,xb.2),v.val.2)
  let encode (w : Params) : sol := ⟨join w (hg w).choose, (hg w).choose_spec.1⟩
  let e : Params ≃ sol := {
    toFun := encode
    invFun := proj
    left_inv := by
      rintro ⟨⟨h,b⟩,yz⟩
      simp [proj,encode,join]
    right_inv := by
      rintro ⟨⟨x,yz⟩,hx⟩
      obtain ⟨⟨⟨h,a⟩,b⟩,rfl⟩ := (splitIndex r).surjective x
      let w : Params := ((h,b),yz)
      have ha : a = (hg w).choose := (hg w).choose_spec.2 a hx
      apply Subtype.ext
      simpa [encode,proj,join,w] using congrArg (fun u => (splitIndex r ((h,u),b),yz)) ha.symm }
  change Nat.card sol = _
  rw [← Nat.card_congr e]
  simp only [Params,OddIndex,Nat.card_prod,Nat.card_fin]
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
  ring

private theorem odd_of_mod_eight (A n : ℤ) (x y z : ℕ) (hA : A = 25 ∨ A = 125)
    (hn : n ≡ A+2 [ZMOD 8]) (hv : (x:ℤ)^2+(y:ℤ)^2+A*(z:ℤ)^2 ≡ n [ZMOD 8]) :
    x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  have table : ∀ a : ZMod 8, a = 1 ∨ a = 5 → ∀ u v w : ZMod 8,
      u^2+v^2+a*w^2 = a+2 → u.val%2=1 ∧ v.val%2=1 ∧ w.val%2=1 := by decide
  have h := (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (hv.trans hn)
  push_cast at h
  have ha : (A : ZMod 8) = 1 ∨ (A : ZMod 8) = 5 := by rcases hA with rfl | rfl <;> decide
  have e := table _ ha _ _ _ h
  simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using e

private def oddRep {r : ℕ} (i : OddIndex r) : Fin (2^(r+3)) :=
  ⟨2*i.val+1, by have hi := i.isLt; change i.val < (2*2^r)*2 at hi; rw [pow_add]; omega⟩

private theorem from_odd {r : ℕ} (x : Fin (2^(r+3))) (hx : x.val%2=1) :
    ∃ i : OddIndex r, oddRep i = x := by
  have bound : x.val < 2^r*2^3 := lt_of_lt_of_eq x.isLt (pow_add 2 r 3)
  exact ⟨⟨x.val/2,by omega⟩, Fin.ext (by change 2*(x.val/2)+1=x.val; omega)⟩

/-- The full residue count for the two Moroz forms: their admissible
classes modulo eight force all three coordinates to be odd. -/
theorem count_dyadic (k : ℕ) (hk : 3 ≤ k) (A n : ℤ)
    (hA : A = 25 ∨ A = 125) (hn : n ≡ A+2 [ZMOD 8]) :
    Nat.card {v : Fin (2^k) × Fin (2^k) × Fin (2^k) //
      (v.1.val:ℤ)^2+(v.2.1.val:ℤ)^2+A*(v.2.2.val:ℤ)^2 ≡ n [ZMOD (2:ℤ)^k]} = 4^k := by
  obtain ⟨r,rfl⟩ : ∃ r, k = r+3 := ⟨k-3,by omega⟩
  have hm : (2:ℤ)^(r+3) = 8*2^r := by ring
  rw [hm]
  let f (v : OddIndex r × OddIndex r × OddIndex r) := (oddRep v.1, oddRep v.2.1, oddRep v.2.2)
  have hf (v : OddIndex r × OddIndex r × OddIndex r) :
      ((f v).1.val:ℤ)^2+((f v).2.1.val:ℤ)^2+A*((f v).2.2.val:ℤ)^2 ≡ n [ZMOD 8*(2:ℤ)^r] ↔
      (2*(v.1.val:ℤ)+1)^2+(2*(v.2.1.val:ℤ)+1)^2+A*(2*(v.2.2.val:ℤ)+1)^2 ≡ n [ZMOD 8*(2:ℤ)^r] := by
    simp [f,oddRep]
  let S := {v : OddIndex r × OddIndex r × OddIndex r //
      (2*(v.1.val:ℤ)+1)^2+(2*(v.2.1.val:ℤ)+1)^2+A*(2*(v.2.2.val:ℤ)+1)^2 ≡ n [ZMOD 8*(2:ℤ)^r]}
  let T := {v : Fin (2^(r+3)) × Fin (2^(r+3)) × Fin (2^(r+3)) //
      (v.1.val:ℤ)^2+(v.2.1.val:ℤ)^2+A*(v.2.2.val:ℤ)^2 ≡ n [ZMOD 8*(2:ℤ)^r]}
  let F (v : S) : T := ⟨f v.val, (hf v.val).mpr v.property⟩
  have hi : Function.Injective (@oddRep r) := fun i j h => Fin.ext (by
    have e := congrArg Fin.val h; change 2*i.val+1 = 2*j.val+1 at e; omega)
  have hbij : Function.Bijective F := by
    constructor
    · intro u v h
      have e : f u.val = f v.val := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (hi (congrArg Prod.fst e)) (Prod.ext
        (hi (congrArg (fun t => t.2.1) e)) (hi (congrArg (fun t => t.2.2) e))))
    · rintro ⟨⟨x,y,z⟩,h⟩
      obtain ⟨hx,hy,hz⟩ := odd_of_mod_eight A n x.val y.val z.val hA hn
        (h.of_dvd (dvd_mul_right _ _))
      obtain ⟨i,rfl⟩ := from_odd x hx
      obtain ⟨j,rfl⟩ := from_odd y hy
      obtain ⟨l,rfl⟩ := from_odd z hz
      exact ⟨⟨(i,j,l),(hf _).mp h⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective F hbij)).symm.trans (count_odd_triples r A n hn)

#print axioms count_dyadic
#print axioms count_odd_triples
end Erdos1107Dyadic
