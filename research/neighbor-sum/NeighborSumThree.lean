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

private def rowPair (row : Fin n → ℕ) (e : Sym2 (Fin n) → ℕ) :
    Fin (n+1) → Fin (n+1) → ℕ :=
  Fin.cases (Fin.cases 3 row) (fun i => Fin.cases (row i) (fun j => e s(i,j)))

private def rowEdges (row : Fin n → ℕ) (e : Sym2 (Fin n) → ℕ) : Sym2 (Fin (n+1)) → ℕ :=
  Sym2.lift ⟨rowPair row e, by
    intro x y
    cases x using Fin.cases <;> cases y using Fin.cases <;> simp [rowPair, Sym2.eq_swap]⟩

private theorem row_bounds (row : Fin n → ℕ) (e : Sym2 (Fin n) → ℕ)
    (hr : ∀ i, row i ∈ Finset.Icc 1 3) (he : ∀ t, e t ∈ Finset.Icc 1 3) :
    ∀ t, rowEdges row e t ∈ Finset.Icc 1 3 := by
  intro t
  induction t using Sym2.inductionOn with
  | _ x y =>
    cases x using Fin.cases <;> cases y using Fin.cases <;>
      simp only [rowEdges, Sym2.lift_mk, rowPair, Fin.cases_zero, Fin.cases_succ] <;>
      first | apply he | apply hr | decide

private theorem row_scores (F : SimpleGraph (Fin (n+1))) (apex : F.IsUniversal 0)
    (core : ∀ i j : Fin n, F.Adj i.succ j.succ ↔ G.Adj i j)
    (row : Fin n → ℕ) (e : Sym2 (Fin n) → ℕ) :
    phi F (fun _ => 3) (rowEdges row e) 0 = 3 + ∑ i, (row i + 3) ∧
    ∀ i : Fin n, phi F (fun _ => 3) (rowEdges row e) i.succ =
      phi G (fun _ => 3) e i + (row i + 3) := by
  have ha (i : Fin n) : F.Adj 0 i.succ := apex (Fin.succ_ne_zero i).symm
  constructor
  · unfold phi
    simp only [Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp [ha, rowEdges, rowPair]
  · intro i
    unfold phi
    simp only [Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp [rowEdges, rowPair, (ha i).symm, core, add_left_comm, add_assoc, add_comm]

/-- The two universal vertices have distinct scores, both zero modulo three.
The lighter row loses three units spread over two spokes. -/
theorem double_cone_noncomplete (B : SimpleGraph (Fin (n+1))) (F : SimpleGraph (Fin (n+2)))
    (base : ∀ i j : Fin n, B.Adj i.succ j.succ ↔ G.Adj i j)
    (outer : ∀ i j : Fin (n+1), F.Adj i.succ j.succ ↔ B.Adj i j)
    (btip : B.IsUniversal 0) (ftip : F.IsUniversal 0)
    (connected : G.Connected) (nonbip : ¬ G.Colorable 2) (colorable : G.Colorable 3)
    {p q : Fin n} (pq : p ≠ q) (missing : ¬ G.Adj p q) :
    ∃ fe : Sym2 (Fin (n+2)) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, F.Adj x y → phi F (fun _ => 3) fe x ≠ phi F (fun _ => 3) fe y := by
  obtain ⟨c⟩ := colorable
  let col : Fin n → ZMod 3 := fun i => c i
  let row (i : Fin n) : ℕ := if i = p then 1 else if i = q then 2 else 3
  have rb (i) : row i ∈ Finset.Icc 1 3 := by
    dsimp [row]; split <;> first | decide | split <;> decide
  let w (i) := col i - col p
  obtain ⟨e,he⟩ := prescribe_nonbipartite G connected nonbip (fun i => w i - row i)
  let ec (t) := label (e t)
  let eb := rowEdges row ec
  let ef := rowEdges (fun _ => 3) eb
  have bb := row_bounds row ec rb (fun _ => label_bounds _)
  have fb := row_bounds (fun _ => 3) eb (fun _ => by decide) bb
  obtain ⟨b0,bs⟩ := row_scores G B btip base row ec
  obtain ⟨f0,fs⟩ := row_scores B F ftip outer (fun _ => 3) eb
  let score := phi F (fun _ => 3) ef
  have big : score 0 = 9 + 6*n := by
    change phi F _ _ _ = _
    rw [f0]
    simp [Nat.add_mul, Nat.mul_comm]
    omega
  have rowloss (i) : row i + 3 + ((if i=p then 2 else 0) + (if i=q then 1 else 0)) = 6 := by
    by_cases hp : i = p <;> by_cases hq : i = q <;> simp_all [row]
  have sums := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => rowloss i)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at sums
  have small : score (0 : Fin (n+1)).succ = 6 + 6*n := by
    change phi F _ _ _ = _
    rw [fs, show phi B (fun _ => 3) eb 0 = _ from b0]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have old (i : Fin n) : score i.succ.succ = phi G (fun _ => 3) ec i + (row i + 3) + 6 := by
    change phi F _ _ _ = _
    rw [fs, show phi B (fun _ => 3) eb i.succ = _ from bs i]
  have three : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have six : (6 : ZMod 3) = 0 := by decide
  have res (i : Fin n) : (score i.succ.succ : ZMod 3) = w i := by
    rw [old]
    simp [phi, ec, cast_label, three, six, he]
  have proper {i j} (h : G.Adj i j) : w i ≠ w j :=
    fun eq => c.valid h (sub_left_inj.mp eq)
  have below (i) (hz : w i = 0) : score i.succ.succ < 6 + 6*n := by
    have nu : ¬ G.IsUniversal i := by
      intro all
      have ip : i ≠ p := by rintro rfl; exact missing (all pq)
      exact proper (all ip) (by simpa [w] using hz)
    have deg := (G.degree_lt_card_sub_one i).mpr nu
    simp only [Fintype.card_fin] at deg
    have bound : phi G (fun _ => 3) ec i ≤ 3 + 6 * G.degree i := by
      unfold phi
      rw [← G.neighborFinset_eq_filter]
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _j ∈ G.neighborFinset i, (6 : ℕ) := by
          apply Finset.sum_le_sum
          intro j _
          have := (Finset.mem_Icc.mp (label_bounds (e s(i,j)))).2
          change label (e s(i,j)) + 3 ≤ 6
          omega
        _ = _ := by simp [Nat.mul_comm]
    have r := (Finset.mem_Icc.mp (rb i)).2
    rw [old]
    omega
  have apart (i : Fin n) (v : Fin (n+2)) (hv : score v = 9+6*n ∨ score v = 6+6*n) :
      score v ≠ score i.succ.succ := by
    intro eq
    have hz : w i = 0 := by
      rw [← res, ← eq]
      rcases hv with h|h <;> rw [h] <;> simp [six, show (9 : ZMod 3) = 0 by decide]
    have lt := below i hz
    omega
  have tips : score 0 ≠ score (0 : Fin (n+1)).succ := by omega
  refine ⟨ef,fb,?_⟩
  intro x y h
  change score x ≠ score y
  cases x using Fin.cases <;> cases y using Fin.cases
  · exact (h.ne rfl).elim
  · rename_i j
    cases j using Fin.cases
    · exact tips
    · exact apart _ _ (.inl big)
  · rename_i i
    cases i using Fin.cases
    · exact tips.symm
    · exact (apart _ _ (.inl big)).symm
  · rename_i i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h.ne rfl).elim
    · exact apart _ _ (.inr small)
    · exact (apart _ _ (.inr small)).symm
    · intro eq
      exact proper ((base _ _).mp ((outer _ _).mp h))
        ((res _).symm.trans ((congrArg (fun z : ℕ => (z : ZMod 3)) eq).trans (res _)))

#print axioms double_cone_noncomplete

private def fiveWeight : Sym2 (Fin 5) → ℕ := Sym2.lift
  ⟨fun i j => 1 + (if 3 ≤ i.val+j.val then 1 else 0) + (if 5 ≤ i.val+j.val then 1 else 0),
   fun i j => by simp [Nat.add_comm i.val j.val]⟩

private theorem complete_five :
    ∃ fe : Sym2 (Fin 5) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, (⊤ : SimpleGraph (Fin 5)).Adj x y →
        phi ⊤ (fun _ => 3) fe x ≠ phi ⊤ (fun _ => 3) fe y := by
  refine ⟨fiveWeight, ?_, ?_⟩
  · intro t
    induction t using Sym2.inductionOn with
    | _ i j =>
      simp only [fiveWeight, Sym2.lift_mk, Finset.mem_Icc]
      split <;> split <;> decide
  · let s (x : Fin 5) := 21 + x.val + (if x = 0 then 0 else 1)
    have score (x : Fin 5) : phi ⊤ (fun _ => 3) fiveWeight x = s x := by
      unfold phi
      rw [Finset.sum_filter]
      simp only [SimpleGraph.top_adj, fiveWeight, Sym2.lift_mk]
      fin_cases x <;> decide
    have inj : Function.Injective s := by decide
    intro x y adj eq
    exact adj.ne (inj ((score x).symm.trans (eq.trans (score y))))

private theorem top_cone (F : SimpleGraph (Fin (n+1)))
    (core : ∀ i j : Fin n, F.Adj i.succ j.succ ↔ G.Adj i j)
    (apex : F.IsUniversal 0) (full : ∀ {i j}, i ≠ j → G.Adj i j) : F = ⊤ := by
  ext x y
  change F.Adj x y ↔ x ≠ y
  refine ⟨fun h => h.ne, ?_⟩
  intro ne
  cases x using Fin.cases <;> cases y using Fin.cases
  · exact (ne rfl).elim
  · exact apex ne
  · exact (apex ne.symm).symm
  · exact (core _ _).mpr (full fun e => ne (congrArg Fin.succ e))

theorem double_cone_three_chromatic (B : SimpleGraph (Fin (n+1))) (F : SimpleGraph (Fin (n+2)))
    (base : ∀ i j : Fin n, B.Adj i.succ j.succ ↔ G.Adj i j)
    (outer : ∀ i j : Fin (n+1), F.Adj i.succ j.succ ↔ B.Adj i j)
    (btip : B.IsUniversal 0) (ftip : F.IsUniversal 0)
    (connected : G.Connected) (nonbip : ¬ G.Colorable 2) (colorable : G.Colorable 3) :
    ∃ fe : Sym2 (Fin (n+2)) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, F.Adj x y → phi F (fun _ => 3) fe x ≠ phi F (fun _ => 3) fe y := by
  by_cases missing : ∃ p q, p ≠ q ∧ ¬ G.Adj p q
  · obtain ⟨p,q,hpq,h⟩ := missing
    exact double_cone_noncomplete G B F base outer btip ftip connected nonbip colorable hpq h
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
  have tb := top_cone G B base btip @full
  subst B
  have tf := top_cone ⊤ F outer ftip (fun h => h)
  subst F
  exact complete_five

#print axioms double_cone_three_chromatic

/-- The lower bound on the old scores reproduces itself after adjoining two
universal vertices. Old scores all increase by ten. -/
theorem iterated_pair_step (B : SimpleGraph (Fin (n+1))) (F : SimpleGraph (Fin (n+2)))
    (base : ∀ i j : Fin n, B.Adj i.succ j.succ ↔ G.Adj i j)
    (outer : ∀ i j : Fin (n+1), F.Adj i.succ j.succ ↔ B.Adj i j)
    (btip : B.IsUniversal 0) (ftip : F.IsUniversal 0) (positive : 0 < n)
    (e : Sym2 (Fin n) → ℕ) (bounds : ∀ t, e t ∈ Finset.Icc 1 3)
    (proper : ∀ i j, G.Adj i j → phi G (fun _ => 3) e i ≠ phi G (fun _ => 3) e j)
    (floor : ∀ i, 4*n ≤ phi G (fun _ => 3) e i + 1) :
    ∃ fe : Sym2 (Fin (n+2)) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      (∀ x y, F.Adj x y → phi F (fun _ => 3) fe x ≠ phi F (fun _ => 3) fe y) ∧
      ∀ x, 4*(n+2) ≤ phi F (fun _ => 3) fe x := by
  let eb := rowEdges (fun _ => 1) e
  let r : Fin (n+1) → ℕ := Fin.cases 2 (fun _ => 3)
  let ef := rowEdges r eb
  have bb := row_bounds (fun _ => 1) e (fun _ => by decide) bounds
  have rb (i) : r i ∈ Finset.Icc 1 3 := by cases i using Fin.cases <;> simp [r]
  obtain ⟨b0,bs⟩ := row_scores G B btip base (fun _ => 1) e
  obtain ⟨f0,fs⟩ := row_scores B F ftip outer r eb
  let score := phi F (fun _ => 3) ef
  have high : score 0 = 6*n+8 := by
    change phi F _ _ _ = _
    rw [f0, Fin.sum_univ_succ]
    simp [r, Nat.mul_comm]
    omega
  have low : score (0 : Fin (n+1)).succ = 4*n+8 := by
    change phi F _ _ _ = _
    rw [fs, show phi B (fun _ => 3) eb 0 = _ from b0]
    simp [r, Nat.mul_comm]
    omega
  have old (i : Fin n) : score i.succ.succ = phi G (fun _ => 3) e i + 10 := by
    change phi F _ _ _ = _
    rw [fs, show phi B (fun _ => 3) eb i.succ = _ from bs i]
    simp [r, Nat.add_assoc]
  have sep (i : Fin n) : 4*n+8 < score i.succ.succ ∧ score i.succ.succ < 6*n+8 := by
    have hi : phi G (fun _ => 3) e i ≤ 3 + 6*G.degree i := by
      unfold phi
      rw [← G.neighborFinset_eq_filter]
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _j ∈ G.neighborFinset i, (6 : ℕ) := by
          apply Finset.sum_le_sum
          intro j _
          have h := (Finset.mem_Icc.mp (bounds s(i,j))).2
          change e s(i,j) + 3 ≤ 6
          omega
        _ = _ := by simp [Nat.mul_comm]
    have d := G.degree_lt_card_verts i
    simp only [Fintype.card_fin] at d
    have l := floor i
    rw [old]
    omega
  refine ⟨ef, row_bounds r eb rb bb, ?_, ?_⟩
  · intro x y h
    change score x ≠ score y
    cases x using Fin.cases <;> cases y using Fin.cases
    · exact (h.ne rfl).elim
    · rename_i j
      cases j using Fin.cases with
      | zero => omega
      | succ j => have := sep j; omega
    · rename_i i
      cases i using Fin.cases with
      | zero => omega
      | succ i => have := sep i; omega
    · rename_i i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (h.ne rfl).elim
      · rename_i j; have := sep j; omega
      · rename_i i; have := sep i; omega
      · rw [old, old]
        exact fun eq => proper _ _ ((base _ _).mp ((outer _ _).mp h)) (Nat.add_right_cancel eq)
  · intro x
    change 4*(n+2) ≤ score x
    cases x using Fin.cases with
    | zero => omega
    | succ i =>
      cases i using Fin.cases with
      | zero => omega
      | succ i => have := sep i; omega

#print axioms iterated_pair_step
private def pathCliqueWeight (i j : Fin n) : ℕ :=
  if max i.val j.val < 4 then (if min i.val j.val = 2 then 2 else 1)
  else if min i.val j.val < 4 then 3
  else 1 + (if n+2 ≤ i.val+j.val then 1 else 0) + (if n+4 ≤ i.val+j.val then 1 else 0)

private def pathCliqueScore (i : Fin n) : ℕ :=
  3 + ∑ j : Fin n, if i ≠ j ∧ (4 ≤ max i.val j.val ∨ max i.val j.val = min i.val j.val + 1)
    then pathCliqueWeight i j + 3 else 0

/-- Two initial cases for iteration, the joins of a four-vertex path with K4 or K5. -/
theorem path_clique_seed (size : n = 8 ∨ n = 9)
    (edges : ∀ i j, G.Adj i j ↔ i ≠ j ∧
      (4 ≤ max i.val j.val ∨ max i.val j.val = min i.val j.val + 1)) :
    ∃ fe : Sym2 (Fin n) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      (∀ x y, G.Adj x y → phi G (fun _ => 3) fe x ≠ phi G (fun _ => 3) fe y) ∧
      ∀ x, 4*n ≤ phi G (fun _ => 3) fe x + 1 := by
  let e : Sym2 (Fin n) → ℕ := Sym2.lift ⟨pathCliqueWeight,
    fun i j => by simp [pathCliqueWeight, min_comm i.val j.val, max_comm i.val j.val,
      Nat.add_comm i.val j.val]⟩
  have score (i) : phi G (fun _ => 3) e i = pathCliqueScore i := by
    simp [phi, Finset.sum_filter, edges, e, pathCliqueScore]
  have data : Function.Injective (@pathCliqueScore n) ∧
      ∀ x : Fin n, 4*n ≤ pathCliqueScore x + 1 := by
    rcases size with rfl | rfl <;> decide
  refine ⟨e, ?_, ?_, ?_⟩
  · intro t
    induction t using Sym2.inductionOn with
    | _ i j =>
      simp only [e, Sym2.lift_mk, pathCliqueWeight, Finset.mem_Icc]
      repeat' split
      all_goals decide
  · intro x y h eq
    exact h.ne (data.1 ((score x).symm.trans (eq.trans (score y))))
  · intro x
    rw [score]
    exact data.2 x

#print axioms path_clique_seed

/-- Starting from either path-clique seed, any even number of further universal
vertices may be adjoined. The two seeds cover every clique size at least four. -/
theorem path_clique_family (graphs : (k : ℕ) → SimpleGraph (Fin (n+k)))
    (size : n = 8 ∨ n = 9)
    (seed : ∀ i j, (graphs 0).Adj i j ↔ i ≠ j ∧
      (4 ≤ max i.val j.val ∨ max i.val j.val = min i.val j.val + 1))
    (core : ∀ k (i j : Fin (n+k)), (graphs (k+1)).Adj i.succ j.succ ↔ (graphs k).Adj i j)
    (tip : ∀ k, (graphs (k+1)).IsUniversal 0) (k : ℕ) (even : k % 2 = 0) :
    ∃ fe : Sym2 (Fin (n+k)) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      (∀ x y, (graphs k).Adj x y →
        phi (graphs k) (fun _ => 3) fe x ≠ phi (graphs k) (fun _ => 3) fe y) ∧
      ∀ x, 4*(n+k) ≤ phi (graphs k) (fun _ => 3) fe x + 1 := by
  induction k using Nat.twoStepInduction with
  | zero => exact path_clique_seed (graphs 0) size seed
  | one => omega
  | more k ih _ =>
    obtain ⟨e,hb,hp,hf⟩ := ih (by omega)
    obtain ⟨f,fb,fp,ff⟩ := iterated_pair_step (graphs k) (graphs (k+1)) (graphs (k+2))
      (core k) (core (k+1)) (tip k) (tip (k+1)) (by omega) e hb hp hf
    exact ⟨f,fb,fp,fun x => Nat.le_succ_of_le (ff x)⟩

#print axioms path_clique_family

private def smallCliqueWeight (i j : Fin n) := min 3 (max 1 (i.val + j.val))

/-- Complete graphs of order at least three admit distinct scores, all at least 4k. -/
theorem clique_floor (k : ℕ) (hk : 3 ≤ k) :
    ∃ e : Sym2 (Fin k) → ℕ, (∀ t, e t ∈ Finset.Icc 1 3) ∧
      (∀ x y, (⊤ : SimpleGraph (Fin k)).Adj x y →
        phi ⊤ (fun _ => 3) e x ≠ phi ⊤ (fun _ => 3) e y) ∧
      ∀ x, 4*k ≤ phi ⊤ (fun _ => 3) e x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k ≤ 4
    · let e : Sym2 (Fin k) → ℕ := Sym2.lift ⟨smallCliqueWeight,
        fun i j => by simp [smallCliqueWeight, Nat.add_comm i.val j.val]⟩
      have score (x : Fin k) : phi ⊤ (fun _ => 3) e x = 6*k-6+x.val := by
        unfold phi
        rw [Finset.sum_filter]
        simp only [SimpleGraph.top_adj, e, Sym2.lift_mk]
        have cases : k = 3 ∨ k = 4 := by omega
        rcases cases with rfl | rfl <;> fin_cases x <;> decide
      refine ⟨e,?_,?_,?_⟩
      · intro t
        induction t using Sym2.inductionOn with
        | _ i j => simp [e, smallCliqueWeight]
      · intro x y adj eq
        rw [score, score] at eq
        exact adj.ne (Fin.ext (Nat.add_left_cancel eq))
      · intro x
        rw [score]
        omega
    · obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
      obtain ⟨e, bounds, proper, floor⟩ := ih j (by omega) (by omega)
      exact iterated_pair_step (⊤ : SimpleGraph (Fin j)) ⊤ ⊤
        (fun i l => by simp) (fun i l => by simp) (fun _ h => h) (fun _ h => h)
        (by omega) e bounds proper (fun x => Nat.le_succ_of_le (floor x))

private def joinPair {k : ℕ} (a : Sym2 (Fin n) → ℕ) (b : Sym2 (Fin k) → ℕ)
    (c : ℕ) : Fin (n+k) → Fin (n+k) → ℕ :=
  Fin.addCases (fun i => Fin.addCases (fun j => a s(i,j)) (fun _ => c))
    (fun i => Fin.addCases (fun _ => c) (fun j => b s(i,j)))

private def joinEdges {k : ℕ} (a : Sym2 (Fin n) → ℕ) (b : Sym2 (Fin k) → ℕ)
    (c : ℕ) : Sym2 (Fin (n+k)) → ℕ :=
  Sym2.lift ⟨joinPair a b c, by
    intro x y
    cases x using Fin.addCases <;> cases y using Fin.addCases <;> simp [joinPair, Sym2.eq_swap]⟩

/-- A constant label on all cross edges shifts the scores within each part uniformly. -/
theorem join_coloring {k : ℕ} (H : SimpleGraph (Fin k)) (F : SimpleGraph (Fin (n+k)))
    (left : ∀ i j, F.Adj (Fin.castAdd k i) (Fin.castAdd k j) ↔ G.Adj i j)
    (right : ∀ i j, F.Adj (Fin.natAdd n i) (Fin.natAdd n j) ↔ H.Adj i j)
    (cross : ∀ i j, F.Adj (Fin.castAdd k i) (Fin.natAdd n j))
    (a : Sym2 (Fin n) → ℕ) (b : Sym2 (Fin k) → ℕ) (c : ℕ)
    (ha : ∀ t, a t ∈ Finset.Icc 1 3) (hb : ∀ t, b t ∈ Finset.Icc 1 3)
    (hc : c ∈ Finset.Icc 1 3)
    (pa : ∀ x y, G.Adj x y → phi G (fun _ => 3) a x ≠ phi G (fun _ => 3) a y)
    (pb : ∀ x y, H.Adj x y → phi H (fun _ => 3) b x ≠ phi H (fun _ => 3) b y)
    (apart : ∀ x y, phi G (fun _ => 3) a x + k*(c+3) ≠ phi H (fun _ => 3) b y + n*(c+3)) :
    ∃ fe : Sym2 (Fin (n+k)) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, F.Adj x y → phi F (fun _ => 3) fe x ≠ phi F (fun _ => 3) fe y := by
  let fe := joinEdges a b c
  have ls (i) : phi F (fun _ => 3) fe (Fin.castAdd k i) =
      phi G (fun _ => 3) a i + k*(c+3) := by
    unfold phi
    simp only [Finset.sum_filter]
    rw [Fin.sum_univ_add]
    simp [fe, joinEdges, joinPair, left, cross, Nat.add_assoc]
  have rs (i) : phi F (fun _ => 3) fe (Fin.natAdd n i) =
      phi H (fun _ => 3) b i + n*(c+3) := by
    unfold phi
    simp only [Finset.sum_filter]
    rw [Fin.sum_univ_add]
    simp [fe, joinEdges, joinPair, right, fun x y => (cross x y).symm, Nat.add_comm,
      Nat.add_left_comm]
  refine ⟨fe,?_,?_⟩
  · intro t
    induction t using Sym2.inductionOn with
    | _ x y =>
      cases x using Fin.addCases <;> cases y using Fin.addCases <;>
        simp only [fe, joinEdges, Sym2.lift_mk, joinPair, Fin.addCases_left, Fin.addCases_right] <;>
        first | apply ha | apply hb | exact hc
  · intro x y adj eq
    cases x using Fin.addCases <;> cases y using Fin.addCases
    · rw [ls, ls] at eq
      exact pa _ _ ((left _ _).mp adj) (Nat.add_right_cancel eq)
    · rw [ls, rs] at eq; exact apart _ _ eq
    · rw [rs, ls] at eq; exact apart _ _ eq.symm
    · rw [rs, rs] at eq
      exact pb _ _ ((right _ _).mp adj) (Nat.add_right_cancel eq)

#print axioms clique_floor
#print axioms join_coloring

private theorem split_residue (s : ZMod 3) :
    ∃ u v : ZMod 3, u ≠ 0 ∧ v ≠ 0 ∧ u+v+s = 0 := by
  fin_cases s <;> decide

/-- When a unit survives in the incidence cokernel, its two signs partition
the graph. Put nonzero residues on the larger side, with their sum zero. -/
private theorem signed_target (connected : G.Connected) (size : 3 ≤ n)
    (root : Fin n) (survives : image G root ≠ 0) :
    ∃ w : Fin n → ZMod 3, (∀ {x y}, G.Adj x y → w x ≠ w y) ∧
      (LinearMap.range (incidence G)).mkQ w = 0 := by
  have signs (x y : Fin n) := walk_sign G (connected.preconnected x y).some
  let side (i : Fin n) : Fin 2 := if image G i = image G root then 0 else 1
  have pair : ∃ p q, p ≠ q ∧ side p = side q := by
    by_contra! h
    have inj : Function.Injective side := fun p q eq => by
      by_contra ne
      exact h p q ne eq
    have card := Fintype.card_le_of_injective side inj
    simp only [Fintype.card_fin] at card
    omega
  obtain ⟨p,q,pq,same⟩ := pair
  have equal : image G q = image G p := by
    rcases signs p root with hp | hp <;> rcases signs q root with hq | hq <;>
      simp_all [side, Ne.symm (image_ne_neg G survives)]
  have hp : image G p ≠ 0 := by rcases signs p root with h|h <;> simp [h, survives]
  let S := Finset.univ.filter (fun i => image G i = image G p ∧ i ≠ p ∧ i ≠ q)
  obtain ⟨u,v,hu,hv,total⟩ := split_residue (S.card : ZMod 3)
  let w := u • unitAt p + v • unitAt q + ∑ i ∈ S, unitAt i
  have value (x : Fin n) : w x =
      if image G x = image G p then (if x=p then u else if x=q then v else 1) else 0 := by
    by_cases a : x=p
    · subst x; simp [w, unitAt, Finset.sum_apply, S, pq]
    by_cases b : x=q
    · subst x; simp [w, unitAt, Finset.sum_apply, S, a, equal]
    by_cases c : image G x = image G p <;> simp [w, unitAt, Finset.sum_apply, S, a,b,c]
  have vanishes (x) : w x = 0 ↔ image G x ≠ image G p := by
    rw [value]
    have hone : (1 : ZMod 3) ≠ 0 := one_ne_zero
    split_ifs <;> tauto
  refine ⟨w,?_,?_⟩
  · intro x y h eq
    have he := edge_relation G h.symm
    have hn := image_ne_neg G hp
    rcases signs x p with hx | hx
    · have hy : image G y ≠ image G p := by rw [he,hx]; exact Ne.symm hn
      exact (vanishes x).mp (eq.trans ((vanishes y).mpr hy)) hx
    · have hy : image G y = image G p := by simp [he,hx]
      have nx : image G x ≠ image G p := by rw [hx]; exact Ne.symm hn
      exact (vanishes y).mp (eq.symm.trans ((vanishes x).mpr nx)) hy
  · simp only [w, map_add, map_smul, map_sum]
    change u • image G p + v • image G q + ∑ i ∈ S, image G i = 0
    have sum : (∑ i ∈ S, image G i) = ∑ _i ∈ S, image G p :=
      Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2.1)
    rw [equal, sum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (R := ZMod 3),
      ← add_smul, ← add_smul, total, zero_smul]

theorem three_colorable_core (connected : G.Connected) (size : 3 ≤ n)
    (colors : G.Colorable 3) :
    ∃ e : Sym2 (Fin n) → ℕ, (∀ t, e t ∈ Finset.Icc 1 3) ∧
      ∀ x y, G.Adj x y → phi G (fun _ => 3) e x ≠ phi G (fun _ => 3) e y := by
  have target : ∃ w : Fin n → ZMod 3, (∀ {x y}, G.Adj x y → w x ≠ w y) ∧
      (LinearMap.range (incidence G)).mkQ w = 0 := by
    by_cases h : ∀ v, image G v = 0
    · obtain ⟨c⟩ := colors
      let w : Fin n → ZMod 3 := fun x => c x
      refine ⟨w, (fun h => c.valid h), ?_⟩
      rw [decompose w, map_sum]
      simp only [map_smul]
      change ∑ v, w v • image G v = 0
      simp [h]
    · push Not at h
      obtain ⟨v,hv⟩ := h
      exact signed_target G connected size v hv
  obtain ⟨w,hw,range⟩ := target
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at range
  obtain ⟨e,eq⟩ := range
  let f (t) := label (e t)
  have weight (x) : (phi G (fun _ => 3) f x : ZMod 3) = w x := by
    have he := congrFun eq x
    change ∑ y ∈ Finset.univ.filter (G.Adj x), e s(x,y) = w x at he
    simp [phi,f,cast_label, show (3 : ZMod 3) = 0 from ZMod.natCast_self 3, he]
  exact ⟨f,fun _ => label_bounds _, fun x y adj tie =>
    hw adj ((weight x).symm.trans ((congrArg (fun z : ℕ => (z : ZMod 3)) tie).trans (weight y)))⟩

#print axioms three_colorable_core
/-- Choosing all cross labels equal to one cancels the clique order in the
separation bound. With cross label three there is a second bound for smaller cliques. -/
theorem sparse_core_clique {k : ℕ} (hk : 3 ≤ k) (F : SimpleGraph (Fin (n+k)))
    (left : ∀ i j, F.Adj (Fin.castAdd k i) (Fin.castAdd k j) ↔ G.Adj i j)
    (right : ∀ i j, F.Adj (Fin.natAdd n i) (Fin.natAdd n j) ↔ i ≠ j)
    (cross : ∀ i j, F.Adj (Fin.castAdd k i) (Fin.natAdd n j))
    (connected : G.Connected) (size : 3 ≤ n) (colors : G.Colorable 3)
    (gap : (∀ x, 3 + 6*G.degree x < 4*n) ∨ (∀ x, 3 + 6*G.degree x + 2*k < 6*n)) :
    ∃ fe : Sym2 (Fin (n+k)) → ℕ, (∀ t, fe t ∈ Finset.Icc 1 3) ∧
      ∀ x y, F.Adj x y → phi F (fun _ => 3) fe x ≠ phi F (fun _ => 3) fe y := by
  obtain ⟨a,ha,pa⟩ := three_colorable_core G connected size colors
  obtain ⟨b,hb,pb,floor⟩ := clique_floor k hk
  have upper (x) : phi G (fun _ => 3) a x ≤ 3 + 6*G.degree x := by
    unfold phi
    rw [← G.neighborFinset_eq_filter]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _y ∈ G.neighborFinset x, (6 : ℕ) := by
        apply Finset.sum_le_sum
        intro y _
        have := (Finset.mem_Icc.mp (ha s(x,y))).2
        change a s(x,y) + 3 ≤ 6
        omega
      _ = _ := by simp [Nat.mul_comm]
  rcases gap with low | high
  · apply join_coloring G ⊤ F left right cross a b 1 ha hb (by decide) pa pb
    intro x y
    have := low x
    have := upper x
    have := floor y
    omega
  · apply join_coloring G ⊤ F left right cross a b 3 ha hb (by decide) pa pb
    intro x y
    have := high x
    have := upper x
    have := floor y
    omega

#print axioms sparse_core_clique

end NeighborSumThree
