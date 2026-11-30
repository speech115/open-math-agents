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
/-- Remove the contribution shared by the two endpoints before bounding the remaining sum. -/
private theorem endpoint_bounds {x y : Fin n} (h : G.Adj x y)
    (fe : Sym2 (Fin n) → ℕ) (bounds : ∀ t, fe t ∈ Finset.Icc 1 3) :
    ∃ s, phi G (fun _ => 3) fe x = 3 + s + (fe s(x,y) + 3) ∧
      4 * (G.degree x - 1) ≤ s ∧ s ≤ 6 * (G.degree x - 1) := by
  let N := G.neighborFinset x
  have hy : y ∈ N := (G.mem_neighborFinset x y).mpr h
  let f (v : Fin n) := fe s(x,v) + 3
  refine ⟨∑ v ∈ N.erase y, f v, ?_, ?_, ?_⟩
  · unfold phi
    rw [← G.neighborFinset_eq_filter]
    have hs := Finset.sum_erase_add (s := N) f hy
    change 3 + ∑ v ∈ N, f v = 3 + (∑ v ∈ N.erase y, f v) + f y
    omega
  · have hs : (∑ _v ∈ N.erase y, 4 : ℕ) ≤ ∑ v ∈ N.erase y, f v := by
      apply Finset.sum_le_sum
      intro v _
      have hb := (Finset.mem_Icc.mp (bounds s(x,v))).1
      dsimp [f]; omega
    simpa [Finset.card_erase_of_mem hy, N, Nat.mul_comm] using hs
  · have hs : (∑ v ∈ N.erase y, f v) ≤ ∑ _v ∈ N.erase y, (6 : ℕ) := by
      apply Finset.sum_le_sum
      intro v _
      have hb := (Finset.mem_Icc.mp (bounds s(x,v))).2
      dsimp [f]; omega
    simpa [Finset.card_erase_of_mem hy, N, Nat.mul_comm] using hs

/-- Any exact tie forces the degrees at the ends of the edge to be close. -/
theorem degree_of_tie {x y : Fin n} (h : G.Adj x y) (fe : Sym2 (Fin n) → ℕ)
    (bounds : ∀ t, fe t ∈ Finset.Icc 1 3)
    (tie : phi G (fun _ => 3) fe x = phi G (fun _ => 3) fe y) :
    2 * G.degree x < 3 * G.degree y := by
  obtain ⟨sx, ex, lo, _⟩ := endpoint_bounds G h fe bounds
  obtain ⟨sy, ey, _, hi⟩ := endpoint_bounds G h.symm fe bounds
  rw [Sym2.eq_swap] at ey
  have dx : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).mpr ⟨y,h⟩
  have dy : 0 < G.degree y := (G.degree_pos_iff_exists_adj y).mpr ⟨x,h.symm⟩
  omega

/-- Only edges with degrees strictly within a factor of 3/2 need three colors. -/
theorem degree_filtered_coloring (connected : G.Connected) (nonbip : ¬ G.Colorable 2)
    (w : Fin n → ZMod 3)
    (valid : ∀ {x y}, G.Adj x y → 2 * G.degree x < 3 * G.degree y →
      2 * G.degree y < 3 * G.degree x → w x ≠ w y) :
    ∃ fe : Sym2 (Fin n) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, G.Adj x y → phi G (fun _ => 3) fe x ≠ phi G (fun _ => 3) fe y := by
  obtain ⟨e, he⟩ := prescribe_nonbipartite G connected nonbip w
  let fe (t : Sym2 (Fin n)) := label (e t)
  have bounds (t) : fe t ∈ Finset.Icc 1 3 := label_bounds _
  have weight (x : Fin n) : (phi G (fun _ => 3) fe x : ZMod 3) = w x := by
    have three : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    simp [phi, fe, cast_label, three, he]
  refine ⟨fe, bounds, ?_⟩
  intro x y h tie
  exact valid h (degree_of_tie G h fe bounds tie) (degree_of_tie G h.symm fe bounds tie.symm)
    ((weight x).symm.trans ((congrArg (fun z : ℕ => (z : ZMod 3)) tie).trans (weight y)))

#print axioms degree_of_tie
#print axioms degree_filtered_coloring

/-- Three-coloring after deletion of a vertex whose neighbors all have sufficiently
small degree gives full-sum labels, including when the original graph needs four colors. -/
theorem apex_coloring (connected : G.Connected) (nonbip : ¬ G.Colorable 2) (a : Fin n)
    (colorable : (G.induce {x | x ≠ a}).Colorable 3)
    (gap : ∀ y, G.Adj a y → 3 * G.degree y ≤ 2 * G.degree a) :
    ∃ fe : Sym2 (Fin n) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, G.Adj x y → phi G (fun _ => 3) fe x ≠ phi G (fun _ => 3) fe y := by
  obtain ⟨c⟩ := colorable
  let w (x : Fin n) : Fin 3 := if h : x ≠ a then c ⟨x, h⟩ else 0
  apply degree_filtered_coloring G connected nonbip w
  intro x y hxy h₁ h₂
  have hx : x ≠ a := by
    intro eq
    subst x
    exact (Nat.not_lt_of_ge (gap y hxy)) h₁
  have hy : y ≠ a := by
    intro eq
    subst y
    exact (Nat.not_lt_of_ge (gap x hxy.symm)) h₂
  dsimp only [w]
  rw [dif_pos hx, dif_pos hy]
  exact
    (c.valid (show (G.induce {x | x ≠ a}).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy))

#print axioms apex_coloring

/-- Prescribe colors using only the edges of the connected spanning subgraph H.
Edges outside H receive weight three. At most two units of the maximum full sum
are lost per H-edge at x. -/
theorem sparse_coloring (H : SimpleGraph (Fin n)) (sub : H ≤ G)
    (connected : H.Connected) (nonbip : ¬ H.Colorable 2) (w : Fin n → ZMod 3)
    (valid : ∀ {x y}, G.Adj x y → 6 * G.degree x ≤ 6 * G.degree y + 2 * H.degree x →
      6 * G.degree y ≤ 6 * G.degree x + 2 * H.degree y → w x ≠ w y) :
    ∃ fe : Sym2 (Fin n) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, G.Adj x y → phi G (fun _ => 3) fe x ≠ phi G (fun _ => 3) fe y := by
  obtain ⟨e, he⟩ := prescribe_nonbipartite H connected nonbip w
  let fe (t : Sym2 (Fin n)) := if t ∈ H.edgeSet then label (e t) else 3
  have bounds (t) : fe t ∈ Finset.Icc 1 3 := by
    dsimp [fe]; split <;> first | exact label_bounds _ | decide
  have sets (x) : (G.neighborFinset x).filter (H.Adj x) = H.neighborFinset x := by
    ext v
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  have three : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have residue (x) : (phi G (fun _ => 3) fe x : ZMod 3) = w x := by
    simp only [phi, Nat.cast_add, Nat.cast_ofNat, three, zero_add, Nat.cast_sum,
      ← SimpleGraph.neighborFinset_eq_filter]
    simp only [fe, apply_ite Nat.cast, cast_label, Nat.cast_ofNat, three,
      SimpleGraph.mem_edgeSet, add_zero, ← Finset.sum_filter, sets]
    simpa only [← SimpleGraph.neighborFinset_eq_filter] using he x
  have interval (x) :
      3 + 6 * G.degree x ≤ phi G (fun _ => 3) fe x + 2 * H.degree x ∧
      phi G (fun _ => 3) fe x ≤ 3 + 6 * G.degree x := by
    let N := G.neighborFinset x
    let f (y : Fin n) := fe s(x,y) + 3
    have sumloss : (∑ y ∈ N, if H.Adj x y then 2 else 0 : ℕ) = 2 * H.degree x := by
      simp [← Finset.sum_filter, N, sets, Nat.mul_comm]
    have low : (∑ _y ∈ N, 6 : ℕ) ≤ ∑ y ∈ N, (f y + if H.Adj x y then 2 else 0) := by
      apply Finset.sum_le_sum
      intro y _
      have hb := (Finset.mem_Icc.mp (bounds s(x,y))).1
      by_cases h : H.Adj x y
      · simp only [f, if_pos h]; omega
      · simp [f, fe, h]
    have high : (∑ y ∈ N, f y) ≤ ∑ _y ∈ N, (6 : ℕ) := by
      apply Finset.sum_le_sum
      intro y _
      have hb := (Finset.mem_Icc.mp (bounds s(x,y))).2
      dsimp [f]; omega
    rw [Finset.sum_add_distrib, sumloss] at low
    have card : N.card = G.degree x := rfl
    simp only [Finset.sum_const, smul_eq_mul, card, Nat.mul_comm (G.degree x)] at low high
    unfold phi
    rw [← G.neighborFinset_eq_filter]
    change 3 + 6 * G.degree x ≤ 3 + (∑ y ∈ N, f y) + 2 * H.degree x ∧
      3 + (∑ y ∈ N, f y) ≤ 3 + 6 * G.degree x
    omega
  refine ⟨fe,bounds,?_⟩
  intro x y h tie
  have hx := interval x
  have hy := interval y
  exact valid h (by omega) (by omega)
    ((residue x).symm.trans ((congrArg (fun z : ℕ => (z : ZMod 3)) tie).trans (residue y)))

#print axioms sparse_coloring

/-- If the adjustable spanning subgraph has at most two edges at the apex,
a strictly greater degree than each neighbor is enough. -/
theorem sparse_apex_coloring (H : SimpleGraph (Fin n)) (sub : H ≤ G)
    (connected : H.Connected) (nonbip : ¬ H.Colorable 2) (a : Fin n)
    (thin : H.degree a ≤ 2) (gap : ∀ y, G.Adj a y → G.degree y < G.degree a)
    (colorable : (G.induce {x | x ≠ a}).Colorable 3) :
    ∃ fe : Sym2 (Fin n) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, G.Adj x y → phi G (fun _ => 3) fe x ≠ phi G (fun _ => 3) fe y := by
  obtain ⟨c⟩ := colorable
  let w (x : Fin n) : Fin 3 := if h : x ≠ a then c ⟨x,h⟩ else 0
  apply sparse_coloring G H sub connected nonbip w
  intro x y hxy h₁ h₂
  have hx : x ≠ a := by
    rintro rfl
    have := gap y hxy
    omega
  have hy : y ≠ a := by
    rintro rfl
    have := gap x hxy.symm
    omega
  dsimp only [w]
  rw [dif_pos hx, dif_pos hy]
  exact c.valid (show (G.induce {x | x ≠ a}).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)

#print axioms sparse_apex_coloring
end NeighborSumThree
