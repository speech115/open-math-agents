import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

open Finset
open scoped Classical

namespace DenseNeighborhoodCut

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def arc (x y : V) : ℕ := if G.Adj x y then 1 else 0

/-- The coloring whose first side is the open neighborhood of v. -/
noncomputable def color (v x : V) : Bool := decide (G.Adj v x)

/-- Number of ordered monochromatic edges, with the convention of the target. -/
noncomputable def loss (c : V → Bool) : ℕ :=
  ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0

omit [Fintype V] in
private theorem arc_symm (x y : V) : arc G x y = arc G y x := by
  unfold arc
  rw [G.adj_comm x y]

private theorem arc_sum (x : V) : ∑ y, arc G x y = G.degree x := by
  classical
  have e : (univ.filter (fun y => G.Adj x y)) = G.neighborFinset x := by ext; simp
  simp only [arc, sum_boole, Nat.cast_id, e, SimpleGraph.card_neighborFinset_eq_degree]

private noncomputable def score (v : V) : ℕ := ∑ x, arc G v x * G.degree x

/-- Summing the neighbor-degree score counts each degree once per incident edge. -/
theorem sum_scores : ∑ v, score G v = ∑ x, G.degree x * G.degree x := by
  classical
  unfold score
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  simp_rw [arc_symm G _ x]
  rw [arc_sum]

/-- Every edge touching the neighborhood is cut, with exactly one endpoint inside it. -/
theorem neighborhood_identity (ht : G.CliqueFree 3) (v : V) :
    loss G (color G v) + 2 * score G v = 2 * G.edgeFinset.card := by
  classical
  have each (x y : V) :
      (if G.Adj x y ∧ color G v x = color G v y then 1 else 0) +
      arc G v x * arc G x y + arc G v y * arc G y x = arc G x y := by
    by_cases hxy : G.Adj x y
    · have hyx := hxy.symm
      by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y
      · exact (ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx,hy,hxy⟩)).elim
      all_goals simp [arc,color,hxy,hyx,hx,hy]
    · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
      simp [arc,hxy,hyx]
  have ordered : (∑ x, ∑ y, arc G v x * arc G x y) = score G v := by
    unfold score
    simp_rw [← mul_sum, arc_sum]
  have reverse : (∑ x, ∑ y, arc G v y * arc G y x) = score G v := (sum_comm.trans ordered)
  have total := congrArg (fun t : V → V → ℕ => ∑ x, ∑ y, t x y)
    (funext fun x => funext fun y => each x y)
  simp only [sum_add_distrib, ordered, reverse, arc_sum, G.sum_degrees_eq_twice_card_edges] at total
  unfold loss
  omega

/-- The degree histogram alone suffices if its second moment beats the uncut budget. -/
theorem score_certificate (ht : G.CliqueFree 3) (b : ℕ)
    (enough : Fintype.card V * (G.edgeFinset.card - (b+1)) <
      ∑ x, G.degree x * G.degree x) :
    ∃ v, loss G (color G v) ≤ 2*b := by
  classical
  by_contra! bad
  have bound (v : V) : score G v ≤ G.edgeFinset.card - (b+1) := by
    have := neighborhood_identity G ht v
    have := bad v
    omega
  have le := sum_le_sum (s := (univ : Finset V)) (fun v _ => bound v)
  rw [sum_scores] at le
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul] at le
  exact enough.not_ge le

private theorem tangent (d : ℕ) : 18 * d ≤ d * d + 81 := by
  have sq := sq_nonneg ((d : ℤ) - 9)
  exact_mod_cast (show 18 * (d : ℤ) ≤ (d : ℤ) * d + 81 by nlinarith)

private theorem tangent_strict {d : ℕ} (hd : d ≠ 9) : 18 * d < d * d + 81 := by
  have hd' : (d : ℤ) - 9 ≠ 0 := by omega
  have sq := sq_pos_of_ne_zero hd'
  exact_mod_cast (show 18 * (d : ℤ) < (d : ℤ) * d + 81 by nlinarith)

/-- Any triangle-free graph on 22 vertices and at least 100 edges admits a
neighborhood cut with at most 17 monochromatic edges. -/
theorem dense22 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (hm : 100 ≤ G.edgeFinset.card) : ∃ v, loss G (color G v) ≤ 34 := by
  classical
  apply score_certificate G ht 17
  have total := sum_le_sum (s := (univ : Finset V)) (fun x _ => tangent (G.degree x))
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_add_distrib] at total
  simp only [sum_const, card_univ, hn, Nat.nsmul_eq_mul] at total
  rw [hn]
  omega

/-- The triangle-free Andrásfai–Erdős–Sós threshold at order 22. -/
theorem min_degree22 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (hm : 9 ≤ G.minDegree) : ∃ c : V → Bool, loss G c = 0 := by
  classical
  have hc : G.Colorable 2 := SimpleGraph.colorable_of_cliqueFree_lt_minDegree ht (by
    rw [hn]
    exact hm)
  let c : G.Coloring Bool := hc.toColoring (by decide)
  refine ⟨c,?_⟩
  unfold loss
  have no (x y : V) : ¬ (G.Adj x y ∧ c x = c y) := fun h => c.valid h.1 h.2
  simp [no]

/-- For 99 edges the averaging bound can be tight only when all degrees
are nine. Andrásfai–Erdős–Sós gives a proper two-coloring in that case. -/
theorem at_least_99 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (hm : 99 ≤ G.edgeFinset.card) : ∃ c : V → Bool, loss G c ≤ 34 := by
  classical
  by_cases high : 100 ≤ G.edgeFinset.card
  · obtain ⟨v,hv⟩ := dense22 G ht hn high
    exact ⟨color G v,hv⟩
  have edges : G.edgeFinset.card = 99 := by omega
  by_cases reg : ∀ x : V, G.degree x = 9
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨c,hc⟩ := min_degree22 G ht hn (G.le_minDegree_of_forall_le_degree _ fun x => (reg x).ge)
    exact ⟨c,by omega⟩
  push Not at reg
  obtain ⟨x,hx⟩ := reg
  have strict := sum_lt_sum (s := (univ : Finset V)) (fun y _ => tangent (G.degree y))
    ⟨x,mem_univ x,tangent_strict hx⟩
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_add_distrib] at strict
  simp only [sum_const, card_univ, hn, Nat.nsmul_eq_mul, edges] at strict
  obtain ⟨v,hv⟩ := score_certificate G ht 17 (by rw [hn, edges]; omega)
  exact ⟨color G v,hv⟩

/-- Weight contributed by the degrees missing from nine among the neighbors. -/
private noncomputable def missing (v : V) : ℕ :=
  ∑ x, arc G v x * (9 - G.degree x)

private theorem missing_sum : ∑ v, missing G v = ∑ x, G.degree x * (9 - G.degree x) := by
  unfold missing
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  simp_rw [arc_symm G _ x]
  rw [arc_sum]

private theorem neighbor_nine (v : V) : 9 * G.degree v ≤ score G v + missing G v := by
  classical
  have point (x : V) : 9 * arc G v x ≤ arc G v x * G.degree x + arc G v x * (9 - G.degree x) := by
    by_cases h : G.Adj v x <;> simp [arc,h]; omega
  have total := sum_le_sum (s := (univ : Finset V)) (fun x _ => point x)
  rwa [← mul_sum, arc_sum, sum_add_distrib] at total

/-- With 98 edges the deficit from degree nine has total mass at most eight
if all neighborhood cuts fail. This rules out degree ten, leaving exactly
two units of deficit, too few to touch every degree-nine vertex. -/
theorem exactly_98 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (hm : G.edgeFinset.card = 98) : ∃ v, loss G (color G v) ≤ 34 := by
  classical
  by_contra! bad
  have cap (v : V) : score G v ≤ 80 := by
    have e := neighborhood_identity G ht v
    have b := bad v
    rw [hm] at e
    omega
  have squares := sum_le_sum (s := (univ : Finset V)) (fun v _ => cap v)
  rw [sum_scores] at squares
  simp only [sum_const,card_univ,hn,Nat.nsmul_eq_mul] at squares
  have ds := G.sum_degrees_eq_twice_card_edges
  rw [hm] at ds
  have poly (d : ℕ) (hd : d < 22) : 19*d + 2*(9-d) ≤ d*d + 90 := by
    interval_cases d <;> decide
  have moment := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
    poly (G.degree v) (hn ▸ G.degree_lt_card_verts v))
  simp only [sum_add_distrib, ← mul_sum, ds, sum_const, card_univ, hn, Nat.nsmul_eq_mul] at moment
  have budget : (∑ v, (9 - G.degree v)) ≤ 8 := by omega
  have deg_cap (v : V) : G.degree v ≤ 9 := by
    have miss : missing G v ≤ ∑ x, (9 - G.degree x) := by
      apply sum_le_sum; intro x _
      by_cases h : G.Adj v x <;> simp [arc,h]
    have lo := neighbor_nine G v
    have hi := cap v
    omega
  have deficit : (∑ v, (9 - G.degree v)) + ∑ v, G.degree v = 22*9 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v : V, 9 := sum_congr rfl fun v _ => Nat.sub_add_cancel (deg_cap v)
      _ = _ := by simp [hn]
  have two : (∑ v, (9 - G.degree v)) = 2 := by omega
  have cover (v : V) : 1 ≤ (9 - G.degree v) + missing G v := by
    have lo := neighbor_nine G v
    have hi := cap v
    omega
  have all := sum_le_sum (s := (univ : Finset V)) (fun v _ => cover v)
  simp only [sum_add_distrib, missing_sum, two, sum_const, card_univ, hn, Nat.nsmul_eq_mul] at all
  have upper := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
    Nat.mul_le_mul_right (9 - G.degree v) (deg_cap v))
  rw [← mul_sum,two] at upper
  omega

theorem at_least_98 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (hm : 98 ≤ G.edgeFinset.card) : ∃ c : V → Bool, loss G c ≤ 34 := by
  by_cases h : 99 ≤ G.edgeFinset.card
  · exact at_least_99 G ht hn h
  obtain ⟨v,hv⟩ := exactly_98 G ht hn (by omega)
  exact ⟨color G v,hv⟩

/-- The dense case in precisely the ordered-pair convention of the active target. -/
theorem fin22 (G : SimpleGraph (Fin 22)) (ht : G.CliqueFree 3)
    (hm : 98 ≤ G.edgeFinset.card) : ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 :=
  at_least_98 G ht (Fintype.card_fin 22) hm

end DenseNeighborhoodCut

#print axioms DenseNeighborhoodCut.neighborhood_identity
#print axioms DenseNeighborhoodCut.score_certificate
#print axioms DenseNeighborhoodCut.dense22
#print axioms DenseNeighborhoodCut.min_degree22
#print axioms DenseNeighborhoodCut.at_least_99
#print axioms DenseNeighborhoodCut.exactly_98
#print axioms DenseNeighborhoodCut.at_least_98
#print axioms DenseNeighborhoodCut.fin22
