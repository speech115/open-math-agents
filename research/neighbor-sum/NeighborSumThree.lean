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

private def extendPair (f : Sym2 (Fin n) → ℕ) :
    Fin (n+1) → Fin (n+1) → ℕ :=
  Fin.cases (fun _ => 3) (fun i => Fin.cases 3 (fun j => f s(i,j)))

private def extendEdges (f : Sym2 (Fin n) → ℕ) : Sym2 (Fin (n+1)) → ℕ :=
  Sym2.lift ⟨extendPair f, by
    intro x y
    cases x using Fin.cases <;> cases y using Fin.cases <;> simp [extendPair, Sym2.eq_swap]⟩

/-- Freeze every edge incident to vertex zero at three. Prescribe residues on its
complement; every neighbor of equal degree must avoid residue zero. -/
theorem frozen_apex_coloring (F : SimpleGraph (Fin (n+1)))
    (core : ∀ i j : Fin n, F.Adj i.succ j.succ ↔ G.Adj i j)
    (connected : G.Connected) (nonbip : ¬ G.Colorable 2) (w : Fin n → ZMod 3)
    (proper : ∀ {i j}, G.Adj i j → w i ≠ w j)
    (maximum : ∀ i : Fin n, F.Adj 0 i.succ → F.degree i.succ ≤ F.degree 0)
    (avoid : ∀ i : Fin n, F.Adj 0 i.succ → F.degree i.succ = F.degree 0 → w i ≠ 0) :
    ∃ fe : Sym2 (Fin (n+1)) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, F.Adj x y → phi F (fun _ => 3) fe x ≠ phi F (fun _ => 3) fe y := by
  obtain ⟨e, he⟩ := prescribe_nonbipartite G connected nonbip w
  let fe := extendEdges (fun t => label (e t))
  have bounds (t) : fe t ∈ Finset.Icc 1 3 := by
    induction t using Sym2.inductionOn with
    | _ x y =>
      cases x using Fin.cases <;> cases y using Fin.cases <;>
        simp only [fe, extendEdges, Sym2.lift_mk, extendPair, Fin.cases_zero, Fin.cases_succ] <;>
        first | exact label_bounds _ | decide
  have root : phi F (fun _ => 3) fe 0 = 3 + 6 * F.degree 0 := by
    simp [phi, fe, extendEdges, extendPair, ← F.neighborFinset_eq_filter, Nat.mul_comm]
  have upper (x) : phi F (fun _ => 3) fe x ≤ 3 + 6 * F.degree x := by
    unfold phi
    rw [← F.neighborFinset_eq_filter]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _y ∈ F.neighborFinset x, (6 : ℕ) := by
        apply Finset.sum_le_sum
        intro y _
        have := (Finset.mem_Icc.mp (bounds s(x,y))).2
        change fe s(x,y) + 3 ≤ 6
        omega
      _ = _ := by simp [Nat.mul_comm]
  have three : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have residues (i : Fin n) : (phi F (fun _ => 3) fe i.succ : ZMod 3) = w i := by
    rw [← he i]
    simp only [phi, Nat.cast_add, Nat.cast_ofNat, three, zero_add, Nat.cast_sum,
      Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp [fe, extendEdges, extendPair, cast_label, three, core, show (6 : ZMod 3) = 0 by decide]
  have apart (i : Fin n) (h : F.Adj 0 i.succ) :
      phi F (fun _ => 3) fe 0 ≠ phi F (fun _ => 3) fe i.succ := by
    intro tie
    have up := upper i.succ
    have le := maximum i h
    have eq : F.degree i.succ = F.degree 0 := by omega
    apply avoid i h eq
    rw [← residues, ← tie, root]
    simp [three, show (6 : ZMod 3) = 0 by decide]
  refine ⟨fe, bounds, ?_⟩
  intro x y h
  cases x using Fin.cases <;> cases y using Fin.cases
  · exact (F.loopless.irrefl _ h).elim
  · exact apart _ h
  · exact (apart _ h.symm).symm
  · intro tie
    exact proper ((core _ _).mp h)
      ((residues _).symm.trans ((congrArg (fun z : ℕ => (z : ZMod 3)) tie).trans (residues _)))

#print axioms frozen_apex_coloring

/-- Cone over a connected three-chromatic core with two nonadjacent vertices. -/
theorem cone_coloring (F : SimpleGraph (Fin (n+1)))
    (core : ∀ i j : Fin n, F.Adj i.succ j.succ ↔ G.Adj i j)
    (apex : F.IsUniversal 0) (connected : G.Connected) (nonbip : ¬ G.Colorable 2)
    (colorable : G.Colorable 3) {p q : Fin n} (different : p ≠ q) (missing : ¬ G.Adj p q) :
    ∃ fe : Sym2 (Fin (n+1)) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, F.Adj x y → phi F (fun _ => 3) fe x ≠ phi F (fun _ => 3) fe y := by
  obtain ⟨c⟩ := colorable
  let col : Fin n → ZMod 3 := fun i => c i
  have deg := (F.degree_eq_card_sub_one 0).mpr apex
  apply frozen_apex_coloring G F core connected nonbip (fun i => col i - col p)
  · intro i j h
    exact fun eq => c.valid h (sub_left_inj.mp eq)
  · intro i _
    have hi := F.degree_lt_card_verts i.succ
    omega
  · intro i _ same zero
    have all := (F.degree_eq_card_sub_one i.succ).mp (same.trans deg)
    have ip : i ≠ p := by
      rintro rfl
      exact missing ((core _ _).mp (all fun h => different (Fin.succ_injective _ h)))
    have adj := (core i p).mp (all fun h => ip (Fin.succ_injective _ h))
    exact c.valid adj (sub_eq_zero.mp zero)

#print axioms cone_coloring

private def fourWeight : Sym2 (Fin 4) → ℕ := Sym2.lift
  ⟨fun i j => if max i.val j.val = 3 then min 3 (1 + min i.val j.val) else 1,
   fun i j => by simp [max_comm i.val j.val, min_comm i.val j.val]⟩

private theorem complete_four :
    ∃ fe : Sym2 (Fin 4) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, (⊤ : SimpleGraph (Fin 4)).Adj x y →
        phi ⊤ (fun _ => 3) fe x ≠ phi ⊤ (fun _ => 3) fe y := by
  refine ⟨fourWeight, ?_, ?_⟩
  · intro t
    induction t using Sym2.inductionOn with
    | _ i j =>
      simp only [fourWeight, Sym2.lift_mk, Finset.mem_Icc]
      split <;> omega
  · have score (x : Fin 4) : phi ⊤ (fun _ => 3) fourWeight x = 15 + x.val := by
      unfold phi
      rw [Finset.sum_filter]
      simp only [SimpleGraph.top_adj, fourWeight, Sym2.lift_mk]
      fin_cases x <;> decide
    intro x y adj eq
    rw [score, score] at eq
    exact adj.ne (Fin.ext (Nat.add_left_cancel eq))

/-- Adding a universal vertex to any connected graph of chromatic number exactly
three gives a four-chromatic graph satisfying the catalogue conclusion. -/
theorem cone_three_chromatic (F : SimpleGraph (Fin (n+1)))
    (core : ∀ i j : Fin n, F.Adj i.succ j.succ ↔ G.Adj i j)
    (apex : F.IsUniversal 0) (connected : G.Connected) (nonbip : ¬ G.Colorable 2)
    (colorable : G.Colorable 3) :
    ∃ fe : Sym2 (Fin (n+1)) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, F.Adj x y → phi F (fun _ => 3) fe x ≠ phi F (fun _ => 3) fe y := by
  by_cases missing : ∃ p q, p ≠ q ∧ ¬ G.Adj p q
  · obtain ⟨p,q,hpq,h⟩ := missing
    exact cone_coloring G F core apex connected nonbip colorable hpq h
  have full {i j} (ij : i ≠ j) : G.Adj i j := by
    by_contra h
    exact missing ⟨i,j,ij,h⟩
  obtain ⟨c⟩ := colorable
  have inj : Function.Injective c := fun i j e => by
    by_contra h
    exact c.valid (full h) e
  have hi := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at hi
  have ncol : G.Colorable n := by simpa using G.colorable_of_fintype
  have lo : ¬ n ≤ 2 := fun h => nonbip (ncol.mono h)
  have size : n = 3 := by omega
  subst n
  have top : F = ⊤ := by
    ext x y
    change F.Adj x y ↔ x ≠ y
    refine ⟨fun h => h.ne, ?_⟩
    intro ne
    cases x using Fin.cases <;> cases y using Fin.cases
    · exact (ne rfl).elim
    · exact apex ne
    · exact (apex ne.symm).symm
    · exact (core _ _).mpr (full fun e => ne (congrArg Fin.succ e))
  subst F
  exact complete_four

#print axioms cone_three_chromatic
end NeighborSumThree
