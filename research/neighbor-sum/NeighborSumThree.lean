import OMAStatements.S_arxiv_2201_02781

/-! Realizing prescribed neighbor sums over the field with three elements. -/

namespace NeighborSumThree

open Classical
open OMA.S_arxiv_2201_02781

variable {n : ℕ} (G : SimpleGraph (Fin n))

private noncomputable def incidence :
    (Sym2 (Fin n) → ZMod 3) →ₗ[ZMod 3] (Fin n → ZMod 3) where
  toFun w x := ∑ y ∈ Finset.univ.filter (G.Adj x), w s(x,y)
  map_add' a b := by ext; simp [Finset.sum_add_distrib]
  map_smul' a b := by ext; simp [Finset.mul_sum]

private def unitAt (v x : Fin n) : ZMod 3 := if x = v then 1 else 0

private abbrev Q := (Fin n → ZMod 3) ⧸ LinearMap.range (incidence G)

private noncomputable def image (v : Fin n) : Q G :=
  (LinearMap.range (incidence G)).mkQ (unitAt v)

private theorem edge_relation {a b : Fin n} (hab : G.Adj a b) :
    image G a = -image G b := by
  have ab : a ≠ b := hab.ne
  apply eq_neg_of_add_eq_zero_left
  change (LinearMap.range (incidence G)).mkQ _ + (LinearMap.range (incidence G)).mkQ _ = 0
  rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun e => if e = s(a,b) then 1 else 0, ?_⟩
  ext x
  change (∑ y ∈ Finset.univ.filter (G.Adj x), if s(x,y) = s(a,b) then (1 : ZMod 3) else 0) = _
  by_cases hxa : x = a
  · subst x; simp [unitAt, ab, hab]
  by_cases hxb : x = b
  · subst x; simp [unitAt, ab.symm, hab.symm]
  simp [unitAt, hxa, hxb]

private theorem walk_sign {a b : Fin n} (p : G.Walk a b) :
    image G a = image G b ∨ image G a = -image G b := by
  induction p with
  | nil => exact Or.inl rfl
  | cons h p ih =>
    rw [edge_relation G h]
    rcases ih with e | e <;> simp [e]

private theorem image_ne_neg {v : Fin n} (h : image G v ≠ 0) :
    image G v ≠ -image G v := by
  intro e
  have zero : (2 : ZMod 3) • image G v = 0 := by
    rw [show (2 : ZMod 3) = 1+1 by decide, add_smul, one_smul, ← neg_eq_iff_add_eq_zero]
    exact e.symm
  exact h ((smul_eq_zero.mp zero).resolve_left (by decide))

private theorem dimension_obstruction (connected : G.Connected) (root : Fin n)
    (h : image G root ≠ 0) : G.Colorable 2 := by
  let c (v : Fin n) : Fin 2 := if image G v = image G root then 0 else 1
  refine ⟨SimpleGraph.Coloring.mk c (fun {x y} hxy => ?_)⟩
  obtain ⟨p⟩ := connected.preconnected x root
  have hsign := walk_sign G p
  have he := edge_relation G hxy.symm
  have hn := image_ne_neg G h
  rcases hsign with hx | hx <;> simp [c, he, hx, Ne.symm hn]

private theorem decompose (w : Fin n → ZMod 3) :
    w = ∑ v : Fin n, w v • unitAt v := by
  ext x; simp [Finset.sum_apply, unitAt, mul_ite]

theorem prescribe_nonbipartite (connected : G.Connected) (nonbip : ¬ G.Colorable 2)
    (w : Fin n → ZMod 3) :
    ∃ e : Sym2 (Fin n) → ZMod 3, ∀ x, ∑ y ∈ Finset.univ.filter (G.Adj x), e s(x,y) = w x := by
  have hz (v : Fin n) : image G v = 0 := by
    by_contra h
    exact nonbip (dimension_obstruction G connected v h)
  have hw : (LinearMap.range (incidence G)).mkQ w = 0 := by
    rw [decompose w, map_sum]
    simp only [map_smul]
    change ∑ v, w v • image G v = 0
    simp [hz]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw
  obtain ⟨e,he⟩ := hw
  exact ⟨e, fun x => congrFun he x⟩

private def label (z : ZMod 3) : ℕ := if z = 0 then 3 else z.val

private theorem cast_label (z : ZMod 3) : (label z : ZMod 3) = z := by
  by_cases h : z = 0
  · subst z
    change ((if (0 : ZMod 3) = 0 then 3 else (0 : ZMod 3).val : ℕ) : ZMod 3) = 0
    simp only [if_true, Nat.cast_ofNat]
    exact ZMod.natCast_self 3
  · simp [label, h]

private theorem label_bounds (z : ZMod 3) : label z ∈ Finset.Icc 1 3 := by
  fin_cases z <;> decide

/-- Lift residue weights to the three positive labels in the catalogue.
Subtracting one on each edge cancels the unit contribution of its neighbor. -/
theorem lift_coloring {w : Fin n → ZMod 3} (valid : ∀ {x y}, G.Adj x y → w x ≠ w y)
    (e : Sym2 (Fin n) → ZMod 3)
    (he : ∀ x, ∑ y ∈ Finset.univ.filter (G.Adj x), e s(x,y) = w x) :
    ∃ (fv : Fin n → ℕ) (fe : Sym2 (Fin n) → ℕ),
      (∀ v, fv v ∈ Finset.Icc 1 3) ∧ (∀ x y, G.Adj x y → fe s(x,y) ∈ Finset.Icc 1 3) ∧
      ∀ x y, G.Adj x y → phi G fv fe x ≠ phi G fv fe y := by
  let fe (t : Sym2 (Fin n)) := label (e t - 1)
  have weight (x : Fin n) : (phi G (fun _ => 1) fe x : ZMod 3) = 1+w x := by
    simp [phi, fe, cast_label, he]
  refine ⟨fun _ => 1, fe, (fun _ => show (1 : ℕ) ∈ Finset.Icc 1 3 by decide), fun _ _ _ => label_bounds _, ?_⟩
  intro x y hxy same
  exact valid hxy (add_left_cancel ((weight x).symm.trans ((congrArg (fun z : ℕ => (z : ZMod 3)) same).trans (weight y))))

theorem nonbipartite_three_colorable (connected : G.Connected) (nonbip : ¬ G.Colorable 2)
    (colorable : G.Colorable 3) :
    ∃ (fv : Fin n → ℕ) (fe : Sym2 (Fin n) → ℕ),
      (∀ v, fv v ∈ Finset.Icc 1 3) ∧ (∀ x y, G.Adj x y → fe s(x,y) ∈ Finset.Icc 1 3) ∧
      ∀ x y, G.Adj x y → phi G fv fe x ≠ phi G fv fe y := by
  obtain ⟨c⟩ := colorable
  let w : Fin n → ZMod 3 := fun x => c x
  obtain ⟨e,he⟩ := prescribe_nonbipartite G connected nonbip w
  exact lift_coloring G (fun h => c.valid h) e he

#print axioms lift_coloring
#print axioms prescribe_nonbipartite
#print axioms nonbipartite_three_colorable
end NeighborSumThree
