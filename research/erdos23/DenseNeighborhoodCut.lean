import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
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

/-- Putting all vertices of an independent set on one side cuts as many
edges as the sum of its vertex degrees. -/
theorem independent_identity (S : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    loss G (fun x => decide (x ∈ S)) + 2 * ∑ x ∈ S, G.degree x = 2 * G.edgeFinset.card := by
  classical
  let mark (x : V) := decide (x ∈ S)
  let w (x : V) : ℕ := if x ∈ S then 1 else 0
  have each (x y : V) :
      (if G.Adj x y ∧ mark x = mark y then (1 : ℕ) else 0) +
      w x * arc G x y + w y * arc G y x = arc G x y := by
    by_cases hxy : G.Adj x y
    · have hyx := hxy.symm
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · exact (ind x hx y hy hxy).elim
      all_goals simp [arc,mark,w,hxy,hyx,hx,hy]
    · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
      simp [arc,hxy,hyx]
  have ordered : (∑ x, ∑ y, w x * arc G x y) = ∑ x ∈ S, G.degree x := by
    simp_rw [← mul_sum, arc_sum]
    simp [w,ite_mul]
  have reverse : (∑ x, ∑ y, w y * arc G y x) = ∑ x ∈ S, G.degree x := sum_comm.trans ordered
  have total := congrArg (fun t : V → V → ℕ => ∑ x, ∑ y, t x y)
    (funext fun x => funext fun y => each x y)
  simp only [sum_add_distrib, ordered, reverse, arc_sum, G.sum_degrees_eq_twice_card_edges] at total
  change loss G mark + _ = _
  unfold loss
  omega

private theorem score_eq_sum (v : V) : score G v = ∑ x ∈ G.neighborFinset v, G.degree x := by
  classical
  unfold score arc
  have e : (univ.filter (fun x => G.Adj v x)) = G.neighborFinset v := by ext; simp
  rw [← e, sum_filter]
  simp only [ite_mul,one_mul,zero_mul]

/-- Every edge touching the neighborhood is cut, with exactly one endpoint inside it. -/
theorem neighborhood_identity (ht : G.CliqueFree 3) (v : V) :
    loss G (color G v) + 2 * score G v = 2 * G.edgeFinset.card := by
  classical
  have ind (x) (hx : x ∈ G.neighborFinset v) (y) (hy : y ∈ G.neighborFinset v) :
      ¬ G.Adj x y := fun h => ht _ (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(G.mem_neighborFinset v x).mp hx,(G.mem_neighborFinset v y).mp hy,h⟩)
  rw [score_eq_sum]
  have he : (fun x => decide (x ∈ G.neighborFinset v)) = color G v := by
    funext x; by_cases hx : G.Adj v x <;> simp [color,hx]
  rw [← he]
  exact independent_identity G _ ind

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

/-- For a failed family of neighborhood cuts, adjacent roots have disjoint
neighborhoods and at least 36 units of degree outside their union. -/
private theorem adjacent_degree_bound (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (hi : ∀ x, G.degree x ≤ 11) (cap : ∀ x, score G x + 18 ≤ G.edgeFinset.card)
    {u v : V} (uv : G.Adj u v) : G.degree u + G.degree v ≤ 18 := by
  classical
  let W := G.neighborFinset u ∪ G.neighborFinset v
  have disj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨uv,(G.mem_neighborFinset u x).mp hx,(G.mem_neighborFinset v x).mp hy⟩)
  have cardW : W.card = G.degree u + G.degree v := by
    simp only [W, card_union_of_disjoint disj, SimpleGraph.card_neighborFinset_eq_degree]
  have eq := sum_add_sum_compl W (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges] at eq
  change (∑ x ∈ G.neighborFinset u ∪ G.neighborFinset v, G.degree x) + _ = _ at eq
  rw [sum_union disj, ← score_eq_sum, ← score_eq_sum] at eq
  have rem := sum_le_sum (s := Wᶜ) (fun x _ => hi x)
  simp only [sum_const, Nat.nsmul_eq_mul, card_compl, hn, cardW] at rem
  have hu := cap u
  have hv := cap v
  omega

private theorem missing_le_total (v : V) : missing G v ≤ ∑ x, (9 - G.degree x) := by
  classical
  apply sum_le_sum; intro x _
  by_cases h : G.Adj v x <;> simp [arc,h]

omit [Fintype V] in
/-- In any three vertices of a triangle-free graph some pair is independent. -/
private theorem independent_pair (ht : G.CliqueFree 3) (S : Finset V) (hs : 2 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp hs
  by_cases a : G.Adj x y
  · by_cases b : G.Adj x z
    · exact ⟨y,hy,z,hz,hyz,fun c => ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨a,b,c⟩)⟩
    · exact ⟨x,hx,z,hz,hxz,b⟩
  · exact ⟨x,hx,y,hy,hxy,a⟩

/-- At 97 edges, the degree-ten vertices would have to be independent, with
at least seven of them. If exactly seven, add two nonadjacent degree-nine
vertices to get an independent set whose incident edges exceed the cut budget. -/
theorem exactly_97 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (hm : G.edgeFinset.card = 97) : ∃ c : V → Bool, loss G c ≤ 34 := by
  classical
  by_contra! bad
  have indcap (S : Finset V) (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
      ∑ x ∈ S, G.degree x ≤ 79 := by
    have e := independent_identity G S hS
    have b := bad (fun x => decide (x ∈ S))
    rw [hm] at e
    omega
  have cap (v : V) : score G v ≤ 79 := by
    have e := neighborhood_identity G ht v
    have b := bad (color G v)
    rw [hm] at e
    omega
  have ds := G.sum_degrees_eq_twice_card_edges
  rw [hm] at ds
  let D := ∑ x, (9 - G.degree x)
  have squares := sum_le_sum (s := (univ : Finset V)) (fun v _ => cap v)
  rw [sum_scores] at squares
  simp only [sum_const,card_univ,hn,Nat.nsmul_eq_mul] at squares
  have poly (d : ℕ) (hd : d < 22) : 19*d + 2*(9-d) ≤ d*d + 90 := by
    interval_cases d <;> decide
  have moment := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
    poly (G.degree v) (hn ▸ G.degree_lt_card_verts v))
  simp only [sum_add_distrib, ← mul_sum, ds, sum_const, card_univ, hn, Nat.nsmul_eq_mul] at moment
  have budget : D ≤ 16 := by dsimp [D]; omega
  have deg_cap (v : V) : G.degree v ≤ 10 := by
    have lo := neighbor_nine G v
    have hi := cap v
    have miss : missing G v ≤ D := missing_le_total G v
    omega
  let A := univ.filter (fun x => G.degree x = 10)
  let B := univ.filter (fun x => G.degree x = 9)
  have memA (x : V) : x ∈ A ↔ G.degree x = 10 := by simp [A]
  have memB (x : V) : x ∈ B ↔ G.degree x = 9 := by simp [B]
  have part (v : V) : (9 - G.degree v) + G.degree v = 9 + (if G.degree v = 10 then 1 else 0) := by
    have := deg_cap v
    split <;> omega
  have deficit : D = A.card + 4 := by
    have e := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => part v)
    simp only [sum_add_distrib,ds,sum_const,card_univ,hn,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id] at e
    dsimp [D,A]
    omega
  have existsTen : A.Nonempty := by
    by_contra h
    have az := Finset.not_nonempty_iff_eq_empty.mp h
    have four : D = 4 := by simpa [az] using deficit
    have cover (v : V) : 2 ≤ 2*(9-G.degree v) + missing G v := by
      have lo := neighbor_nine G v
      have hi := cap v
      omega
    have all := sum_le_sum (s := (univ : Finset V)) (fun v _ => cover v)
    simp only [sum_add_distrib,missing_sum,← mul_sum,sum_const,card_univ,hn,Nat.nsmul_eq_mul] at all
    have lim (d : ℕ) : d*(9-d) ≤ 8*(9-d) := by
      by_cases low : d ≤ 8
      · exact Nat.mul_le_mul_right _ low
      · have zero : 9-d = 0 := by omega
        simp [zero]
    have up := sum_le_sum (s := (univ : Finset V)) (fun v _ => lim (G.degree v))
    rw [← mul_sum] at up
    dsimp [D] at four
    omega
  obtain ⟨t,htA⟩ := existsTen
  have enoughA : 7 ≤ A.card := by
    have lo := neighbor_nine G t
    have hi := cap t
    have miss : missing G t ≤ D := missing_le_total G t
    rw [(memA t).mp htA] at lo
    omega
  have sep {x y : V} (xy : G.Adj x y) := adjacent_degree_bound G ht hn
    (fun v => (deg_cap v).trans (by decide)) (fun v => by rw [hm]; have := cap v; omega) xy
  have indA (x) (hx : x ∈ A) (y) (hy : y ∈ A) : ¬ G.Adj x y := by
    intro xy
    have e := sep xy
    rw [(memA x).mp hx,(memA y).mp hy] at e
    omega
  have sumA : ∑ x ∈ A, G.degree x = A.card * 10 := by
    calc
      _ = ∑ _x ∈ A, 10 := sum_congr rfl fun x hx => (memA x).mp hx
      _ = _ := by simp
  have seven : A.card = 7 := by
    have up := indcap A indA
    rw [sumA] at up
    omega
  have count (v : V) : 1 ≤ (if G.degree v = 10 then 1 else 0) +
      (if G.degree v = 9 then 1 else 0) + (9 - G.degree v) := by
    have := deg_cap v
    split <;> split <;> omega
  have manyB : 2 < B.card := by
    have total := sum_le_sum (s := (univ : Finset V)) (fun v _ => count v)
    simp only [sum_add_distrib,sum_const,card_univ,hn,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id] at total
    change 22 * 1 ≤ A.card + B.card + D at total
    omega
  obtain ⟨u,hu,v,hv,ne,nonedge⟩ := independent_pair G ht B manyB
  have du := (memB u).mp hu
  have dv := (memB v).mp hv
  have addIndependent {S : Finset V} {w : V}
      (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
      (hw : ∀ x ∈ S, ¬ G.Adj w x) : ∀ x ∈ insert w S, ∀ y ∈ insert w S, ¬ G.Adj x y := by
    intro x hx y hy
    rcases mem_insert.mp hx with ex | sx
    · subst x
      rcases mem_insert.mp hy with ey | sy
      · subst y; exact G.loopless.irrefl _
      · exact hw y sy
    · rcases mem_insert.mp hy with ey | sy
      · subst y; exact fun xy => hw x sx xy.symm
      · exact hS x sx y sy
  have separates {w} (dw : G.degree w = 9) (x) (hx : x ∈ A) : ¬ G.Adj w x := by
    intro wx
    have e := sep wx
    rw [dw,(memA x).mp hx] at e
    omega
  have joint := indcap (insert u (insert v A)) (addIndependent (addIndependent indA (separates dv))
    (by intro x hx; rcases mem_insert.mp hx with rfl | hx; exact nonedge; exact separates du x hx))
  have nu : u ∉ insert v A := by simp [ne,memA,du]
  have nv : v ∉ A := by simp [memA,dv]
  rw [sum_insert nu,sum_insert nv,sumA,seven,du,dv] at joint
  omega

theorem at_least_97 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (hm : 97 ≤ G.edgeFinset.card) : ∃ c : V → Bool, loss G c ≤ 34 := by
  by_cases hi : 98 ≤ G.edgeFinset.card
  · exact at_least_98 G ht hn hi
  exact exactly_97 G ht hn (by omega)

/-- The dense case in precisely the ordered-pair convention of the active target. -/
theorem fin22_from_97 (G : SimpleGraph (Fin 22)) (ht : G.CliqueFree 3)
    (hm : 97 ≤ G.edgeFinset.card) : ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 :=
  at_least_97 G ht (Fintype.card_fin 22) hm

theorem fin22 (G : SimpleGraph (Fin 22)) (ht : G.CliqueFree 3)
    (hm : 98 ≤ G.edgeFinset.card) : ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 :=
  fin22_from_97 G ht (by omega)

/-- Count crossing edges from their endpoint in S, once per edge. -/
theorem cut_identity (S : Finset V) :
    loss G (fun x => decide (x ∈ S)) + 2 * ∑ x ∈ S, (G.neighborFinset x \ S).card =
      2 * G.edgeFinset.card := by
  classical
  let c (x : V) := decide (x ∈ S)
  let e (x y : V) : ℕ := if x ∈ S ∧ y ∉ S ∧ G.Adj x y then 1 else 0
  have each (x y : V) :
      (if G.Adj x y ∧ c x = c y then 1 else 0) + e x y + e y x = arc G x y := by
    by_cases a : G.Adj x y <;> by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [arc, e, c, G.adj_comm y x, a, hx, hy]
  have row (x : V) : (∑ y, e x y) = if x ∈ S then (G.neighborFinset x \ S).card else 0 := by
    by_cases hx : x ∈ S
    · have eq : univ.filter (fun y => y ∉ S ∧ G.Adj x y) = G.neighborFinset x \ S := by
        ext; simp [and_comm]
      simp only [e,hx,true_and,if_true,sum_boole,Nat.cast_id,eq]
    · simp [e,hx]
  have base : (∑ x, ∑ y, e x y) = ∑ x ∈ S, (G.neighborFinset x \ S).card := by simp_rw [row]; simp
  have rev : (∑ x, ∑ y, e y x) = ∑ x ∈ S, (G.neighborFinset x \ S).card := sum_comm.trans base
  have total := congrArg (fun t : V → V → ℕ => ∑ x, ∑ y, t x y)
    (funext fun x => funext fun y => each x y)
  simp only [sum_add_distrib,base,rev,arc_sum,G.sum_degrees_eq_twice_card_edges] at total
  change loss G c + _ = _
  unfold loss
  omega

/-- Two disjoint classes of high-degree vertices. The vertices in A
have no neighbors in A ∪ B, while a vertex of B can meet at most the
other |B|-1 vertices there. -/
private theorem two_class_cut (A B : Finset V) (disj : Disjoint A B)
    (da : ∀ x ∈ A, G.degree x = 10) (db : ∀ x ∈ B, G.degree x = 9)
    (sep : ∀ x ∈ A, ∀ y ∈ A ∪ B, ¬ G.Adj x y) :
    A.card*10 + B.card*(10-B.card) ≤ ∑ x ∈ A ∪ B, (G.neighborFinset x \ (A ∪ B)).card := by
  classical
  rw [sum_union disj]
  apply Nat.add_le_add
  · have h (x) (hx : x ∈ A) : 10 ≤ (G.neighborFinset x \ (A ∪ B)).card := by
      have s : G.neighborFinset x ⊆ G.neighborFinset x \ (A ∪ B) := fun y hy =>
        mem_sdiff.mpr ⟨hy,fun h => sep x hx y h ((G.mem_neighborFinset x y).mp hy)⟩
      simpa [da x hx] using card_le_card s
    simpa using sum_le_sum (s := A) h
  · have h (x) (hx : x ∈ B) : 10-B.card ≤ (G.neighborFinset x \ (A ∪ B)).card := by
      have sub : G.neighborFinset x ∩ (A ∪ B) ⊆ B.erase x := by
        intro y hy
        obtain ⟨ng,inU⟩ := mem_inter.mp hy
        have edge := (G.mem_neighborFinset x y).mp ng
        refine mem_erase.mpr ⟨edge.ne.symm,?_⟩
        rcases mem_union.mp inU with ha | hb
        · exact (sep y ha x (mem_union_right _ hx) edge.symm).elim
        · exact hb
      have bd := card_le_card sub
      rw [card_erase_of_mem hx] at bd
      have eq := card_sdiff_add_card_inter (G.neighborFinset x) (A ∪ B)
      rw [SimpleGraph.card_neighborFinset_eq_degree, db x hx] at eq
      have pos := card_pos.mpr ⟨x,hx⟩
      omega
    simpa using sum_le_sum (s := B) h

private theorem sharp_at {f g : V → ℕ} (le : ∀ x, f x ≤ g x)
    (eq : ∑ x, f x = ∑ x, g x) (v : V) : f v = g v := by
  by_contra h
  have lt := sum_lt_sum (s := (univ : Finset V)) (fun x _ => le x)
    ⟨v,mem_univ _,lt_of_le_of_ne (le v) h⟩
  omega

private theorem arc_on (x : V) (S : Finset V) :
    ∑ y ∈ S, arc G x y = (G.neighborFinset x ∩ S).card := by
  classical
  have e : S.filter (fun y => G.Adj x y) = G.neighborFinset x ∩ S := by ext; simp [and_comm]
  simp only [arc,sum_boole,Nat.cast_id,e]

private theorem disjoint_neighborhoods (ht : G.CliqueFree 3) {x y : V} (h : G.Adj x y) :
    Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
  classical
  apply disjoint_left.mpr
  intro z hz hy
  exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨h,(G.mem_neighborFinset x z).mp hz,(G.mem_neighborFinset y z).mp hy⟩)

/-- In the equality case, two degree-eight vertices have disjoint neighborhoods.
Indeed, if they share a neighbor, that neighbor has six high-degree neighbors
outside their union, so the two neighborhoods overlap in at least six vertices.
Double counting gives only 24 intersections across all six low-degree vertices. -/
private theorem low_pair (ht : G.CliqueFree 3) (L : Finset V) (size : L.card = 6)
    (big : Lᶜ.card = 16) (dl : ∀ u ∈ L, G.degree u = 8)
    (nbrs : ∀ u ∈ L, G.neighborFinset u ⊆ Lᶜ)
    (three : ∀ x ∈ Lᶜ, (G.neighborFinset x ∩ L).card = 3)
    (six : ∀ x ∈ Lᶜ, (G.neighborFinset x \ L).card = 6) :
    ∃ u ∈ L, ∃ v ∈ L, Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  classical
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < L.card by omega)
  let U := G.neighborFinset u
  have cu : U.card = 8 := (G.card_neighborFinset_eq_degree u).trans (dl u hu)
  refine ⟨u,hu,?_⟩
  by_contra! bad
  have overlap (v) (hv : v ∈ L) : 6 ≤ (G.neighborFinset v ∩ U).card := by
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (bad v hv)
    have xu := ((G.mem_neighborFinset u x).mp hx).symm
    have xv := ((G.mem_neighborFinset v x).mp hy).symm
    have xhigh := nbrs u hu hx
    let T := G.neighborFinset x \ L
    let W := G.neighborFinset v ∪ U
    have dis : Disjoint T W := by
      apply disjoint_left.mpr
      intro z hz hw
      have hz' := (mem_sdiff.mp hz).1
      rcases mem_union.mp hw with hvz | huz
      · exact disjoint_left.mp (disjoint_neighborhoods G ht xv) hz' hvz
      · exact disjoint_left.mp (disjoint_neighborhoods G ht xu) hz' huz
    have sub : T ∪ W ⊆ Lᶜ := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · exact mem_compl.mpr (mem_sdiff.mp h).2
      · rcases mem_union.mp h with h | h
        · exact nbrs v hv h
        · exact nbrs u hu h
    have bound := card_le_card sub
    rw [card_union_of_disjoint dis, big] at bound
    have ct : T.card = 6 := six x xhigh
    have unionSize := card_union_add_card_inter (G.neighborFinset v) U
    change W.card + _ = _ at unionSize
    rw [cu, SimpleGraph.card_neighborFinset_eq_degree,dl v hv] at unionSize
    omega
  have count : (∑ v ∈ L, (G.neighborFinset v ∩ U).card) = 24 := by
    simp_rw [← arc_on]
    rw [sum_comm]
    calc
      _ = ∑ x ∈ U, (G.neighborFinset x ∩ L).card := by
        apply sum_congr rfl; intro x _
        rw [← arc_on]
        exact sum_congr rfl fun y _ => arc_symm G y x
      _ = ∑ _x ∈ U, 3 := sum_congr rfl fun x hx => three x (nbrs u hu hx)
      _ = 24 := by simp [cu]
  have bound := sum_le_sum overlap
  rw [count] at bound
  simp [size] at bound

private theorem degree_nine_96 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (deg : ∀ v, G.degree v ≤ 9) (ds : ∑ v, G.degree v = 192) (cap : ∀ v, score G v ≤ 78)
    (indcap : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → ∑ x ∈ S, G.degree x ≤ 78) :
    False := by
  classical
  have add (v : V) : (9-G.degree v) + G.degree v = 9 := Nat.sub_add_cancel (deg v)
  have mass : ∑ v, (9 - G.degree v) = 6 := by
    have e := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => add v)
    simp only [sum_add_distrib,ds,sum_const,card_univ,hn,Nat.nsmul_eq_mul] at e
    omega
  have cover (v : V) : 3 ≤ 3*(9-G.degree v) + missing G v := by
    have lo := neighbor_nine G v
    have hi := cap v
    omega
  have lim (x : V) : G.degree x * (9-G.degree x) ≤ 8 * (9-G.degree x) := by
    by_cases low : G.degree x ≤ 8
    · exact Nat.mul_le_mul_right _ low
    · have zero : 9 - G.degree x = 0 := by omega
      simp [zero]
  have lb := sum_le_sum (s := (univ : Finset V)) (fun v _ => cover v)
  have ub := sum_le_sum (s := (univ : Finset V)) (fun v _ => lim v)
  simp only [sum_add_distrib,missing_sum,← mul_sum,mass,sum_const,card_univ,hn,Nat.nsmul_eq_mul] at lb ub
  have tight (v : V) := sharp_at cover (by
    simp only [sum_add_distrib,missing_sum,← mul_sum,mass,sum_const,card_univ,hn,Nat.nsmul_eq_mul]
    omega) v
  have prod (v : V) := sharp_at lim (by rw [← mul_sum,mass]; omega) v
  have profile (v : V) : G.degree v = 8 ∨ G.degree v = 9 := by
    have h := deg v
    by_contra! h'
    have strict := Nat.mul_lt_mul_of_pos_right (show G.degree v < 8 by omega)
      (show 0 < 9-G.degree v by omega)
    have := prod v
    omega
  let L := univ.filter (fun x => G.degree x = 8)
  have memL (x : V) : x ∈ L ↔ G.degree x = 8 := by simp [L]
  have low (v) (hv : v ∈ L) := (memL v).mp hv
  have high (v) (hv : v ∈ Lᶜ) : G.degree v = 9 := (profile v).resolve_left
    (fun e => (mem_compl.mp hv) ((memL v).mpr e))
  have deficit (v : V) : (9 - G.degree v) = if G.degree v = 8 then 1 else 0 := by
    rcases profile v with h | h <;> simp [h]
  have size : L.card = 6 := by
    simp_rw [deficit] at mass
    simpa only [sum_boole,Nat.cast_id,L] using mass
  have visit (v) : missing G v = (G.neighborFinset v ∩ L).card := by
    calc
      _ = ∑ x, if x ∈ G.neighborFinset v ∩ L then 1 else 0 := by
        apply sum_congr rfl; intro x _
        rw [deficit]
        by_cases a : G.Adj v x <;> by_cases b : G.degree x = 8 <;> simp [arc,memL,a,b]
      _ = _ := by
        have eq : univ.filter (fun x => x ∈ G.neighborFinset v ∩ L) = G.neighborFinset v ∩ L := by
          ext; simp
        simpa only [sum_boole,Nat.cast_id] using congrArg Finset.card eq
  have nbrs (u) (hu : u ∈ L) : G.neighborFinset u ⊆ Lᶜ := by
    have e := tight u
    rw [visit,low u hu] at e
    have z : G.neighborFinset u ∩ L = ∅ := card_eq_zero.mp (by omega)
    intro x hx
    exact mem_compl.mpr (fun h => by have := mem_inter.mpr ⟨hx,h⟩; rw [z] at this; exact notMem_empty x this)
  have three (x) (hx : x ∈ Lᶜ) : (G.neighborFinset x ∩ L).card = 3 := by
    have e := tight x
    rw [visit,high x hx] at e
    omega
  have six (x) (hx : x ∈ Lᶜ) : (G.neighborFinset x \ L).card = 6 := by
    have e := card_sdiff_add_card_inter (G.neighborFinset x) L
    rw [three x hx,SimpleGraph.card_neighborFinset_eq_degree,high x hx] at e
    omega
  obtain ⟨u,hu,v,hv,dis⟩ := low_pair G ht L size (by rw [card_compl,hn,size]) low nbrs three six
  have nv : v ∉ G.neighborFinset u := fun h => (mem_compl.mp (nbrs u hu h)) hv
  have independent : ∀ x ∈ insert v (G.neighborFinset u), ∀ y ∈ insert v (G.neighborFinset u), ¬ G.Adj x y := by
    intro x hx y hy edge
    rcases mem_insert.mp hx with ex | sx
    · subst x
      rcases mem_insert.mp hy with ey | sy
      · subst y; exact G.loopless.irrefl _ edge
      · exact disjoint_left.mp dis sy ((G.mem_neighborFinset v y).mpr edge)
    · rcases mem_insert.mp hy with ey | sy
      · subst y; exact disjoint_left.mp dis sx ((G.mem_neighborFinset v x).mpr edge.symm)
      · exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨(G.mem_neighborFinset u x).mp sx,(G.mem_neighborFinset u y).mp sy,edge⟩)
  have sumN : (∑ x ∈ G.neighborFinset u, G.degree x) = 72 := by
    calc
      _ = ∑ _x ∈ G.neighborFinset u, 9 := sum_congr rfl fun x hx => high x (nbrs u hu hx)
      _ = 72 := by simp [low u hu]
  have tooMany := indcap _ independent
  rw [sum_insert nv,sumN,low v hv] at tooMany
  omega

/-- Every triangle-free graph of order 22 with 96 edges has a cut retaining at least 79 edges. -/
theorem exactly_96 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (hm : G.edgeFinset.card = 96) : ∃ c : V → Bool, loss G c ≤ 34 := by
  classical
  by_contra! bad
  have indcap (S : Finset V) (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
      ∑ x ∈ S, G.degree x ≤ 78 := by
    have e := independent_identity G S hS
    have b := bad (fun x => decide (x ∈ S))
    rw [hm] at e
    omega
  have cap (v : V) : score G v ≤ 78 := by
    have e := neighborhood_identity G ht v
    have b := bad (color G v)
    rw [hm] at e
    omega
  have ds : ∑ x, G.degree x = 192 := by rw [G.sum_degrees_eq_twice_card_edges,hm]
  let D := ∑ x, (9 - G.degree x)
  have squares := sum_le_sum (s := (univ : Finset V)) (fun v _ => cap v)
  rw [sum_scores] at squares
  simp only [sum_const,card_univ,hn,Nat.nsmul_eq_mul] at squares
  have poly (d : ℕ) (hd : d < 22) : 19*d + 2*(9-d) ≤ d*d + 90 := by
    interval_cases d <;> decide
  have moment := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
    poly (G.degree v) (hn ▸ G.degree_lt_card_verts v))
  simp only [sum_add_distrib, ← mul_sum, ds, sum_const, card_univ, hn, Nat.nsmul_eq_mul] at moment
  have budget : D ≤ 24 := by dsimp [D]; omega
  have eleven (v : V) : G.degree v ≤ 11 := by
    have lo := neighbor_nine G v
    have hi := cap v
    have miss : missing G v ≤ D := missing_le_total G v
    omega
  have sep {x y : V} (xy : G.Adj x y) := adjacent_degree_bound G ht hn eleven
    (fun v => by rw [hm]; have := cap v; omega) xy
  have poly2 (d : ℕ) (hd : d < 22) :
      18*d + 4*(if d ≤ 7 then 1 else 0) ≤ d*d + 81 := by interval_cases d <;> decide
  have var := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
    poly2 (G.degree v) (hn ▸ G.degree_lt_card_verts v))
  simp only [sum_add_distrib,← mul_sum,ds,sum_const,card_univ,hn,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id] at var
  have deg_cap (v : V) : G.degree v ≤ 10 := by
    by_contra! above
    have dv : G.degree v = 11 := by have := eleven v; omega
    have sub : G.neighborFinset v ⊆ univ.filter (fun x => G.degree x ≤ 7) := by
      intro x hx
      have e := sep ((G.mem_neighborFinset v x).mp hx)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have cnt := card_le_card sub
    rw [SimpleGraph.card_neighborFinset_eq_degree,dv] at cnt
    omega
  by_cases nine : ∀ v, G.degree v ≤ 9
  · exact degree_nine_96 G ht hn nine ds cap indcap
  push Not at nine
  obtain ⟨t,dt⟩ := nine
  have ten : G.degree t = 10 := by have := deg_cap t; omega
  let A := univ.filter (fun x => G.degree x = 10)
  let B := univ.filter (fun x => G.degree x = 9)
  have memA (x : V) : x ∈ A ↔ G.degree x = 10 := by simp [A]
  have memB (x : V) : x ∈ B ↔ G.degree x = 9 := by simp [B]
  have dis : Disjoint A B := disjoint_left.mpr (fun x ha hb => by
    have := (memA x).mp ha; have := (memB x).mp hb; omega)
  have no (x) (hx : x ∈ A) (y) (hy : y ∈ A ∪ B) : ¬ G.Adj x y := by
    intro edge
    have e := sep edge
    rw [(memA x).mp hx] at e
    rcases mem_union.mp hy with h | h
    · rw [(memA y).mp h] at e; omega
    · rw [(memB y).mp h] at e; omega
  have part (v : V) : (9 - G.degree v) + G.degree v = 9 + (if G.degree v = 10 then 1 else 0) := by
    have := deg_cap v
    split <;> omega
  have deficit : D = A.card + 6 := by
    have e := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => part v)
    simp only [sum_add_distrib,ds,sum_const,card_univ,hn,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id] at e
    dsimp [D,A]
    omega
  have enough : 6 ≤ A.card := by
    have lo := neighbor_nine G t
    have hi := cap t
    have miss : missing G t ≤ D := missing_le_total G t
    rw [ten] at lo
    omega
  have cardAB : A.card + B.card ≤ 12 := by
    have sub : A ∪ B ⊆ (G.neighborFinset t)ᶜ := fun x hx => mem_compl.mpr
      (fun h => no t ((memA t).mpr ten) x hx ((G.mem_neighborFinset t x).mp h))
    have e := card_le_card sub
    rw [card_union_of_disjoint dis,card_compl,hn,SimpleGraph.card_neighborFinset_eq_degree,ten] at e
    omega
  have count (v : V) : 1 ≤ (if G.degree v = 10 then 1 else 0) +
      (if G.degree v = 9 then 1 else 0) + (9 - G.degree v) := by
    have := deg_cap v
    split <;> split <;> omega
  have total := sum_le_sum (s := (univ : Finset V)) (fun v _ => count v)
  simp only [sum_add_distrib,sum_const,card_univ,hn,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id] at total
  change 22 * 1 ≤ A.card + B.card + D at total
  have cross := two_class_cut G A B dis (fun x => (memA x).mp) (fun x => (memB x).mp) no
  have eq := cut_identity G (A ∪ B)
  rw [hm] at eq
  have fails := bad (fun x => decide (x ∈ A ∪ B))
  have num (a b : ℕ) (ha : 6 ≤ a) (hs : a+b ≤ 12) (hc : 22 ≤ 2*a+b+6) :
      79 ≤ a*10 + b*(10-b) := by
    by_cases high : 8 ≤ a
    · omega
    · have sa : a ≤ 7 := by omega
      have sb : b ≤ 6 := by omega
      interval_cases a <;> interval_cases b <;> omega
  have large := num A.card B.card enough cardAB (by omega)
  omega

theorem fin22_from_96 (G : SimpleGraph (Fin 22)) (ht : G.CliqueFree 3)
    (hm : 96 ≤ G.edgeFinset.card) : ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 := by
  by_cases hi : 97 ≤ G.edgeFinset.card
  · exact fin22_from_97 G ht hi
  exact exactly_96 G ht (Fintype.card_fin 22) (by omega)


/-- At order nine, eighteen triangle-free edges force bipartiteness. -/
theorem dense_nine_bipartite (ht : G.CliqueFree 3) (hn : Fintype.card V = 9)
    (hm : 18 ≤ G.edgeFinset.card) : ∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y := by
  classical
  by_cases full : ∃ u v, G.Adj u v ∧ 9 ≤ G.degree u + G.degree v
  · obtain ⟨u,v,uv,large⟩ := full
    have dis := disjoint_neighborhoods G ht uv
    have all : G.neighborFinset u ∪ G.neighborFinset v = univ := by
      apply eq_univ_of_card _
      rw [card_union_of_disjoint dis, G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,hn]
      have bound := card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
      rw [card_union_of_disjoint dis,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,hn] at bound
      omega
    have cover (x : V) : G.Adj u x ∨ G.Adj v x := by
      have h : x ∈ G.neighborFinset u ∪ G.neighborFinset v := all ▸ mem_univ x
      simpa using h
    refine ⟨fun x => decide (G.Adj u x),?_⟩
    intro x y edge eq
    have same : G.Adj u x ↔ G.Adj u y := by simpa using eq
    by_cases ux : G.Adj u x
    · exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨ux,same.mp ux,edge⟩)
    · exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(cover x).resolve_left ux,(cover y).resolve_left (fun h => ux (same.mpr h)),edge⟩)
  have bound {x y} (edge : G.Adj x y) : G.degree x + G.degree y ≤ 8 := by
    have h : ¬ 9 ≤ G.degree x + G.degree y := fun z => full ⟨x,y,edge,z⟩
    omega
  have point (x : V) : score G x + G.degree x * G.degree x ≤ 8*G.degree x := by
    have h := sum_le_sum (s := G.neighborFinset x) (fun y hy =>
      bound ((G.mem_neighborFinset x y).mp hy))
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,← score_eq_sum] at h
    rw [Nat.mul_comm 8]
    omega
  have lim := sum_le_sum (s := (univ : Finset V)) (fun x _ => point x)
  rw [sum_add_distrib,sum_scores,← mul_sum] at lim
  have tangent4 (x : V) : 8*G.degree x ≤ G.degree x * G.degree x + 16 := by
    have sq := sq_nonneg ((G.degree x : ℤ)-4)
    exact_mod_cast (show 8*(G.degree x : ℤ) ≤ (G.degree x : ℤ)*G.degree x + 16 by nlinarith)
  have lower := sum_le_sum (s := (univ : Finset V)) (fun x _ => tangent4 x)
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,hn,Nat.nsmul_eq_mul] at lower
  have ds := G.sum_degrees_eq_twice_card_edges
  have sharp (x : V) := sharp_at tangent4 (by
    simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,hn,Nat.nsmul_eq_mul]
    omega) x
  have reg (x) : G.degree x = 4 := by
    have e := sharp x
    have small := hn ▸ G.degree_lt_card_verts x
    generalize G.degree x = d at e small ⊢
    interval_cases d <;> omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hc : G.Colorable 2 := SimpleGraph.colorable_of_cliqueFree_lt_minDegree ht (by
    rw [hn]; exact G.le_minDegree_of_forall_le_degree 4 (fun x => (reg x).ge))
  let c : G.Coloring Bool := hc.toColoring (by decide)
  exact ⟨c,fun _ _ => c.valid⟩

private noncomputable def rect (A B : Finset V) : ℕ := ∑ x ∈ A, ∑ y ∈ B, arc G x y

omit [Fintype V] in
private theorem rect_symm (A B : Finset V) : rect G A B = rect G B A := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => arc_symm G y x

omit [Fintype V] in
private theorem induced_rect (R : Finset V) :
    rect G R R = 2 * (G.comap (Subtype.val : R → V)).edgeFinset.card := by
  classical
  let H := G.comap (Subtype.val : R → V)
  calc
    _ = ∑ x : R, ∑ y : R, arc G x y := by
      unfold rect
      rw [← Finset.sum_coe_sort R (fun x => ∑ y ∈ R, arc G x y)]
      exact sum_congr rfl fun x _ => (Finset.sum_coe_sort R (arc G x)).symm
    _ = ∑ x : R, H.degree x := by
      apply sum_congr rfl; intro x _
      exact arc_sum H x
    _ = _ := H.sum_degrees_eq_twice_card_edges

omit [Fintype V] in
private theorem rect_independent (A : Finset V) (h : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    rect G A A = 0 := by
  apply sum_eq_zero; intro x hx
  apply sum_eq_zero; intro y hy
  simp [arc,h x hx y hy]

omit [Fintype V] in
private theorem rect_union_square (A B : Finset V) (dis : Disjoint A B) :
    rect G (A ∪ B) (A ∪ B) = rect G A A + rect G B B + 2*rect G A B := by
  have h := rect_symm G B A
  unfold rect at *
  simp_rw [sum_union dis]
  rw [sum_add_distrib,sum_add_distrib]
  omega

omit [Fintype V] in
private theorem rect_partition (A B : Finset V) (dis : Disjoint A B)
    (ha : rect G A A = 0) (hb : rect G B B = 0) :
    rect G (A ∪ B) (A ∪ B) = 2 * rect G A B := by
  rw [rect_union_square G A B dis,ha,hb,zero_add,zero_add]

private noncomputable def holes (P Q : Finset V) :=
  (P ×ˢ Q).filter (fun z => ¬ G.Adj z.1 z.2)

omit [Fintype V] in
private theorem count_holes (P Q : Finset V) :
    rect G P Q + (holes G P Q).card = P.card*Q.card := by
  classical
  have edges : rect G P Q = ((P ×ˢ Q).filter (fun z => G.Adj z.1 z.2)).card := by
    calc
      _ = ∑ z ∈ P ×ˢ Q, (if G.Adj z.1 z.2 then 1 else 0) := (sum_product _ _ _).symm
      _ = _ := by simp only [sum_boole,Nat.cast_id]
  have eq := (P ×ˢ Q).card_filter_add_card_filter_not (fun z => G.Adj z.1 z.2)
  rw [← edges,card_product] at eq
  exact eq

omit [Fintype V] in
/-- At most two absent cross pairs can be concentrated in a single column
or else every column already has at most one. -/
private theorem orient_holes (P Q : Finset V)
    (few : P.card * Q.card ≤ rect G P Q + 2) :
    (∀ q ∈ Q, (P.filter (fun p => ¬ G.Adj p q)).card ≤ 1) ∨
    (∀ p ∈ P, (Q.filter (fun q => ¬ G.Adj q p)).card ≤ 1) := by
  classical
  let F := (P ×ˢ Q).filter (fun z => ¬ G.Adj z.1 z.2)
  have eq : rect G P Q + F.card = P.card * Q.card := count_holes G P Q
  have cap : F.card ≤ 2 := by omega
  by_cases good : ∀ q ∈ Q, (P.filter fun p => ¬ G.Adj p q).card ≤ 1
  · exact Or.inl good
  push Not at good
  obtain ⟨q,hq,large⟩ := good
  let C := P.filter (fun p => ¬ G.Adj p q)
  have sub : C ×ˢ {q} ⊆ F := by
    rintro ⟨x,y⟩ h
    have ⟨cx,cy⟩ := mem_product.mp h
    have ey : y = q := mem_singleton.mp cy
    subst y
    obtain ⟨px,non⟩ := mem_filter.mp cx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨px,hq⟩,non⟩
  have equal : C ×ˢ {q} = F := eq_of_subset_of_card_le sub (by simp [C]; omega)
  right
  intro p hp
  have single : Q.filter (fun y => ¬ G.Adj y p) ⊆ {q} := by
    intro y hy
    obtain ⟨qy,non⟩ := mem_filter.mp hy
    have hit : (p,y) ∈ F := mem_filter.mpr ⟨mem_product.mpr ⟨hp,qy⟩,fun a => non a.symm⟩
    rw [← equal] at hit
    exact (mem_product.mp hit).2
  simpa using card_le_card single

private def monoGraph (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private theorem loss_twice (c : V → Bool) :
    loss G c = 2 * (monoGraph G c).edgeFinset.card := by
  classical
  calc
    _ = ∑ x, ∑ y, arc (monoGraph G c) x y := by
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      by_cases h : G.Adj x y ∧ c x = c y <;> simp [arc,monoGraph,h]
    _ = ∑ x, (monoGraph G c).degree x := sum_congr rfl fun x _ => arc_sum _ x
    _ = _ := (monoGraph G c).sum_degrees_eq_twice_card_edges

/-- Decompose the loss at a vertex into the loss on the vertices outside
its closed neighborhood and the monochromatic edges incident to its neighbors. -/
private theorem root_loss (ht : G.CliqueFree 3) (v : V) (c : V → Bool) :
    let U := G.neighborFinset v
    let R := Uᶜ.erase v
    loss G c = rect (monoGraph G c) R R + 2*rect (monoGraph G c) U Uᶜ := by
  classical
  intro U R
  let M := monoGraph G c
  have vr : v ∉ R := notMem_erase _ _
  have uv : v ∈ Uᶜ := by simp [U]
  have er : insert v R = Uᶜ := insert_erase uv
  have uind : rect M U U = 0 := rect_independent M U (by
    intro x hx y hy h
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v x).mp hx,(G.mem_neighborFinset v y).mp hy,h.1⟩))
  have cell : rect M {v} R = 0 := by
    unfold rect
    rw [sum_singleton]
    apply sum_eq_zero; intro x hx
    have n : ¬ G.Adj v x := fun a => (mem_compl.mp (mem_erase.mp hx).2) ((G.mem_neighborFinset v x).mpr a)
    simp [arc,M,monoGraph,n]
  have solo : rect M {v} {v} = 0 := by simp [rect,arc]
  have close := rect_union_square M {v} R (disjoint_singleton_left.mpr vr)
  rw [singleton_union,er,solo,cell] at close
  have total := rect_union_square M U Uᶜ disjoint_compl_right
  rw [union_compl,uind] at total
  have orig : loss G c = rect M univ univ := by
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y ∧ c x = c y <;> simp [arc,monoGraph,M,h]
  change loss G c = rect M R R + 2 * rect M U Uᶜ
  omega

private theorem sparse_root (ht : G.CliqueFree 3) (v : V)
    (small : rect G ((G.neighborFinset v)ᶜ.erase v) ((G.neighborFinset v)ᶜ.erase v) ≤ 34) :
    ∃ c, loss G c ≤ 34 := by
  classical
  let U := G.neighborFinset v
  let R := Uᶜ.erase v
  let c := fun x => decide (x ∈ U)
  have hR (x) (hx : x ∈ R) : c x = false := by simp [c,mem_compl.mp (mem_erase.mp hx).2]
  have a : rect (monoGraph G c) R R = rect G R R := by
    apply sum_congr rfl; intro x hx
    apply sum_congr rfl; intro y hy
    simp [arc,monoGraph,hR x hx,hR y hy]
  have b : rect (monoGraph G c) U Uᶜ = 0 := by
    apply sum_eq_zero; intro x hx
    apply sum_eq_zero; intro y hy
    simp [arc,monoGraph,c,hx,mem_compl.mp hy]
  have total := root_loss G ht v c
  change loss G c = rect (monoGraph G c) R R + 2 * rect (monoGraph G c) U Uᶜ at total
  rw [a,b] at total
  change rect G R R ≤ 34 at small
  exact ⟨c,by omega⟩

private theorem extend_parts (ht : G.CliqueFree 3) (v : V) (P Q : Finset V)
    (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pind : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (holes : ∀ q ∈ Q, (P.filter (fun p => ¬ G.Adj p q)).card ≤ 1) :
    ∃ c, loss G c ≤ 2*G.degree v := by
  classical
  let U := G.neighborFinset v
  let R := Uᶜ.erase v
  let c := fun x => if x ∈ U then decide (∀ q ∈ Q, ¬ G.Adj x q) else decide (x = v ∨ x ∈ Q)
  change P ∪ Q = R at parts
  have inR {x} (h : x ∈ R) := mem_erase.mp h
  have cp {x} (hx : x ∈ P) : c x = false := by
    have h := inR (parts ▸ mem_union_left Q hx)
    simp [c,mem_compl.mp h.2,h.1,disjoint_left.mp dis hx]
  have cq {x} (hx : x ∈ Q) : c x = true := by
    have h := inR (parts ▸ mem_union_right P hx)
    simp [c,mem_compl.mp h.2,hx]
  have cv : c v = true := by simp [c,U]
  have residual : rect (monoGraph G c) R R = 0 := by
    apply rect_independent
    intro x hx y hy edge
    have same := edge.2
    rw [← parts] at hx hy
    rcases mem_union.mp hx with ax | ax <;> rcases mem_union.mp hy with ay | ay
    · exact pind x ax y ay edge.1
    · rw [cp ax,cq ay] at same; contradiction
    · rw [cq ax,cp ay] at same; contradiction
    · exact qind x ax y ay edge.1
  have row (x) (hx : x ∈ U) : (∑ y ∈ Uᶜ, arc (monoGraph G c) x y) ≤ 1 := by
    rw [arc_on]
    by_cases none : ∀ q ∈ Q, ¬ G.Adj x q
    · have cx : c x = true := by simpa only [c,if_pos hx,decide_eq_true_eq] using none
      have sub : (monoGraph G c).neighborFinset x ∩ Uᶜ ⊆ {v} := by
        intro y hy
        obtain ⟨my,uy⟩ := mem_inter.mp hy
        have edge := ((monoGraph G c).mem_neighborFinset x y).mp my
        by_contra nv
        have ry : y ∈ R := mem_erase.mpr ⟨fun e => nv (mem_singleton.mpr e),uy⟩
        rw [← parts] at ry
        rcases mem_union.mp ry with py | qy
        · have e := edge.2; rw [cx,cp py] at e; contradiction
        · exact none y qy edge.1
      simpa using card_le_card sub
    · push Not at none
      obtain ⟨q,hq,xq⟩ := none
      have cx : c x = false := by
        have n : ¬ ∀ q ∈ Q, ¬ G.Adj x q := fun h => h q hq xq
        simp [c,hx,n]
      apply le_trans _ (holes q hq)
      apply card_le_card
      intro y hy
      obtain ⟨my,uy⟩ := mem_inter.mp hy
      have edge := ((monoGraph G c).mem_neighborFinset x y).mp my
      have cy := edge.2
      rw [cx] at cy
      have nv : y ≠ v := by rintro rfl; rw [cv] at cy; contradiction
      have ry : y ∈ R := mem_erase.mpr ⟨nv,uy⟩
      rw [← parts] at ry
      rcases mem_union.mp ry with py | qy
      · exact mem_filter.mpr ⟨py,fun yq => ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨edge.1,xq,yq⟩)⟩
      · rw [cq qy] at cy; contradiction
  have cap : rect (monoGraph G c) U Uᶜ ≤ G.degree v := by
    simpa [rect,U] using sum_le_sum row
  have total := root_loss G ht v c
  change loss G c = rect (monoGraph G c) R R + 2 * rect (monoGraph G c) U Uᶜ at total
  rw [residual] at total
  exact ⟨c,by omega⟩

/-- A vertex of degree at least twelve suffices at every edge density.
Its neighbors are independent. Outside its closed neighborhood, a sparse
graph already meets the deletion budget; a dense graph on nine vertices
is bipartite with at most two missing cross pairs. -/
theorem high_degree_22 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (large : 12 ≤ G.degree v) : ∃ c, loss G c ≤ 34 := by
  classical
  let U := G.neighborFinset v
  let R := Uᶜ.erase v
  have vu : v ∈ Uᶜ := by simp [U]
  have size : R.card + G.degree v + 1 = 22 := by
    change (Uᶜ.erase v).card + _ + 1 = _
    rw [card_erase_of_mem vu,card_compl,hn]
    have du : U.card = G.degree v := G.card_neighborFinset_eq_degree v
    have less := G.degree_lt_card_verts v
    rw [hn] at less
    omega
  by_cases small : rect G R R ≤ 34
  · exact sparse_root G ht v small
  let H := G.comap (Subtype.val : R → V)
  have tri : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      (show G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val from ⟨xy,xz,yz⟩))
  have twice : rect G R R = 2*H.edgeFinset.card := induced_rect G R
  have edges : 18 ≤ H.edgeFinset.card := by omega
  have mant := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) tri
  dsimp only at mant
  rw [Fintype.card_coe] at mant
  have nine : R.card = 9 := by
    by_contra wrong
    have bound (n : ℕ) (h : n ≤ 8) :
        (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 ≤ 16 := by
      interval_cases n <;> decide
    have cap := mant.trans (bound R.card (by omega))
    omega
  obtain ⟨d,proper⟩ := dense_nine_bipartite H tri (by rwa [Fintype.card_coe]) edges
  let c (x : V) := if h : x ∈ R then d ⟨x,h⟩ else false
  let P := R.filter (fun x => c x = false)
  let Q := R.filter (fun x => c x = true)
  have part : P ∪ Q = R := by
    ext x; cases e : c x <;> simp [P,Q,e]
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x px qx
    have f := (mem_filter.mp px).2
    have t := (mem_filter.mp qx).2
    change c x = false at f
    change c x = true at t
    rw [f] at t; contradiction
  have independent (b : Bool) : ∀ x ∈ R.filter (fun y => c y = b),
      ∀ y ∈ R.filter (fun y => c y = b), ¬ G.Adj x y := by
    intro x hx y hy xy
    obtain ⟨rx,ex⟩ := mem_filter.mp hx
    obtain ⟨ry,ey⟩ := mem_filter.mp hy
    have ne := proper ⟨x,rx⟩ ⟨y,ry⟩ xy
    exact ne (by simpa only [c,dif_pos rx,dif_pos ry] using ex.trans ey.symm)
  have divided := rect_partition G P Q dis (rect_independent G P (independent false))
    (rect_independent G Q (independent true))
  rw [part] at divided
  have enough : 18 ≤ rect G P Q := by omega
  have sizes := card_union_of_disjoint dis
  rw [part,nine] at sizes
  have prod (a b : ℕ) (h : a+b = 9) : a*b ≤ 20 := by
    have ha : a ≤ 9 := by omega
    interval_cases a <;> simp_all <;> omega
  have bound := prod P.card Q.card sizes.symm
  have oriented := orient_holes G P Q (by omega)
  have works : ∃ c, loss G c ≤ 2*G.degree v := by
    rcases oriented with ok | ok
    · exact extend_parts G ht v P Q part dis (independent false) (independent true) ok
    · exact extend_parts G ht v Q P (by rw [union_comm]; exact part) dis.symm
        (independent true) (independent false) ok
  obtain ⟨cut,hc⟩ := works
  exact ⟨cut,by omega⟩

theorem fin22_high_degree (G : SimpleGraph (Fin 22)) (ht : G.CliqueFree 3) (v : Fin 22)
    (degree : 12 ≤ G.degree v) : ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 :=
  high_degree_22 G ht (Fintype.card_fin 22) v degree

/-- Number of incident edges lost by choosing color b at a neighbor x
of the root, while the colors outside its neighborhood are fixed. -/
noncomputable def sideCost (v : V) (d : V → Bool) (x : V) (b : Bool) : ℕ :=
  ((G.neighborFinset v)ᶜ.filter (fun y => G.Adj x y ∧ b = d y)).card

/-- Doubled loss of the cheapest extension of an exterior coloring. -/
noncomputable def extensionCost (v : V) (d : V → Bool) : ℕ :=
  let U := G.neighborFinset v
  let R := Uᶜ.erase v
  rect (monoGraph G d) R R + 2*∑ x ∈ U, min (sideCost G v d x false) (sideCost G v d x true)

private theorem extension_identity (ht : G.CliqueFree 3) (v : V) (c d : V → Bool)
    (agree : ∀ x ∈ (G.neighborFinset v)ᶜ, c x = d x) :
    let U := G.neighborFinset v
    let R := Uᶜ.erase v
    loss G c = rect (monoGraph G d) R R + 2*∑ x ∈ U, sideCost G v d x (c x) := by
  classical
  intro U R
  have residual : rect (monoGraph G c) R R = rect (monoGraph G d) R R := by
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    by_cases h : G.Adj x y ∧ d x = d y <;>
      simp [arc,monoGraph,agree x (mem_erase.mp hx).2,agree y (mem_erase.mp hy).2,h]
  have across : rect (monoGraph G c) U Uᶜ = ∑ x ∈ U, sideCost G v d x (c x) := by
    apply sum_congr rfl; intro x _
    calc
      _ = ∑ y ∈ Uᶜ, if G.Adj x y ∧ c x = d y then 1 else 0 := by
        apply sum_congr rfl; intro y hy; simp only [arc,monoGraph,agree y hy]
      _ = _ := by simp only [sideCost,sum_boole,Nat.cast_id,U]
  have e := root_loss G ht v c
  change loss G c = rect (monoGraph G c) R R + 2*rect (monoGraph G c) U Uᶜ at e
  rwa [residual,across] at e

/-- For fixed exterior colors the bound is attained, and every other
extension costs at least as much. The choice at each neighbor is independent. -/
theorem best_extension (ht : G.CliqueFree 3) (v : V) (d : V → Bool) :
    (∃ c, (∀ x ∈ (G.neighborFinset v)ᶜ, c x = d x) ∧ loss G c = extensionCost G v d) ∧
    (∀ c, (∀ x ∈ (G.neighborFinset v)ᶜ, c x = d x) → extensionCost G v d ≤ loss G c) := by
  classical
  let U := G.neighborFinset v
  constructor
  · let c := fun x => if x ∈ U then decide (sideCost G v d x true ≤ sideCost G v d x false) else d x
    have agree (x) (hx : x ∈ Uᶜ) : c x = d x := by simp [c,mem_compl.mp hx]
    refine ⟨c,agree,?_⟩
    rw [extension_identity G ht v c d agree]
    unfold extensionCost
    congr 2
    apply sum_congr rfl; intro x hx
    change x ∈ U at hx
    by_cases h : sideCost G v d x true ≤ sideCost G v d x false
    · simp [c,hx,h]
    · simp [c,hx,h,min_eq_left (le_of_not_ge h)]
  · intro c agree
    rw [extension_identity G ht v c d agree]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply sum_le_sum; intro x _
    cases c x <;> simp

/-- Up to global color reversal the root has color false. Only subsets
of the residual vertex set need be tested (1024 when the root has degree 11
in a graph of order 22). -/
theorem residual_threshold (ht : G.CliqueFree 3) (v : V) (k : ℕ) :
    (∃ c, loss G c ≤ k) ↔ ∃ P ∈ ((G.neighborFinset v)ᶜ.erase v).powerset,
      extensionCost G v (fun x => decide (x ∈ P)) ≤ k := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    let d := fun x => decide (c x ≠ c v)
    have same (x y : V) : d x = d y ↔ c x = c y := by
      cases h : c v <;> cases hx : c x <;> cases hy : c y <;> simp [d,h,hx,hy]
    have eq : loss G d = loss G c := by
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
      simp only [same]
    let R := (G.neighborFinset v)ᶜ.erase v
    let P := R.filter (fun x => d x = true)
    refine ⟨P,mem_powerset.mpr (filter_subset _ _),?_⟩
    have agree (x) (hx : x ∈ (G.neighborFinset v)ᶜ) : d x = decide (x ∈ P) := by
      by_cases h : x = v
      · subst x; simp [P,R,d]
      · have hr : x ∈ R := mem_erase.mpr ⟨h,hx⟩
        cases hd : d x <;> simp [P,hr,hd]
    exact ((best_extension G ht v _).2 d agree).trans (eq.trans_le hc)
  · rintro ⟨P,_,hp⟩
    obtain ⟨c,_,hc⟩ := (best_extension G ht v (fun x => decide (x ∈ P))).1
    exact ⟨c,hc.trans_le hp⟩

/-- In a maximal triangle-free graph each neighbor's attachment to the
residual is independent and dominates every residual vertex outside it. -/
theorem maximal_attachment (hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (v x : V) (vx : G.Adj v x) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let S := G.neighborFinset x ∩ R
    (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) ∧
    (∀ y ∈ R, y ∉ S → ∃ z ∈ S, G.Adj y z) := by
  classical
  intro R S
  constructor
  · intro a ha b hb ab
    exact hmax.1 _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset x a).mp (mem_inter.mp ha).1,
       (G.mem_neighborFinset x b).mp (mem_inter.mp hb).1,ab⟩)
  · intro y hy out
    have vy : ¬ G.Adj v y := fun a => (mem_compl.mp (mem_erase.mp hy).2) ((G.mem_neighborFinset v y).mpr a)
    have xy : ¬ G.Adj x y := fun a => out (mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr a,hy⟩)
    have ne : x ≠ y := fun e => vy (e ▸ vx)
    obtain ⟨s,xs,ys,cx,cy⟩ := SimpleGraph.exists_of_maximal_cliqueFree_not_adj (n := 2) hmax ne xy
    have sz : s.card = 1 := by have n := cx.card_eq; rw [card_insert_of_notMem xs] at n; omega
    obtain ⟨z,rfl⟩ := card_eq_one.mp sz
    have xz : G.Adj x z := cx.isClique (by simp) (by simp) (by simpa using xs)
    have yz : G.Adj y z := cy.isClique (by simp) (by simp) (by simpa using ys)
    have zv : z ≠ v := fun e => vy (e ▸ yz.symm)
    have vz : ¬ G.Adj v z := fun a => hmax.1 _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨vx,a,xz⟩)
    refine ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr xz,mem_erase.mpr ⟨zv,mem_compl.mpr ?_⟩⟩,yz⟩
    exact fun h => vz ((G.mem_neighborFinset v z).mp h)

omit [Fintype V] in
private theorem induced_tri (ht : G.CliqueFree 3) (R : Finset V) :
    (G.comap (Subtype.val : R → V)).CliqueFree 3 := by
  intro s hs
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
    (show G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val from ⟨xy,xz,yz⟩))

omit [Fintype V] in
private theorem lift_parts (R : Finset V) (d : R → Bool)
    (proper : ∀ x y : R, G.Adj x y → d x ≠ d y) :
    ∃ P Q, P ∪ Q = R ∧ Disjoint P Q ∧
      (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) ∧ (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) := by
  classical
  let c (x : V) := if h : x ∈ R then d ⟨x,h⟩ else false
  let F (b : Bool) := R.filter (fun x => c x = b)
  have independent (b : Bool) (x) (hx : x ∈ F b) (y) (hy : y ∈ F b) : ¬ G.Adj x y := by
    obtain ⟨rx,ex⟩ := mem_filter.mp hx
    obtain ⟨ry,ey⟩ := mem_filter.mp hy
    exact fun xy => proper ⟨x,rx⟩ ⟨y,ry⟩ xy
      (by simpa only [c,dif_pos rx,dif_pos ry] using ex.trans ey.symm)
  refine ⟨F false,F true,?_,?_,independent false,independent true⟩
  · ext x; cases h : c x <;> simp [F,h]
  · apply disjoint_left.mpr; intro x px qx
    have a : c x = false := (mem_filter.mp px).2
    have b : c x = true := (mem_filter.mp qx).2
    rw [a] at b; contradiction

private theorem attachment_holes (ht : G.CliqueFree 3) (P Q : Finset V) (x : V) :
    (G.neighborFinset x ∩ P) ×ˢ (G.neighborFinset x ∩ Q) ⊆ holes G P Q := by
  rintro ⟨p,q⟩ h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨xp,pm⟩ := mem_inter.mp hp
  obtain ⟨xq,qm⟩ := mem_inter.mp hq
  exact mem_filter.mpr ⟨mem_product.mpr ⟨pm,qm⟩,fun pq => ht _ (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨(G.mem_neighborFinset x _).mp xp,(G.mem_neighborFinset x _).mp xq,pq⟩)⟩

private theorem pair_holes (ht : G.CliqueFree 3) (P Q : Finset V) (x : V) :
    (G.neighborFinset x ∩ P).card * (G.neighborFinset x ∩ Q).card + rect G P Q ≤ P.card*Q.card := by
  have count := card_le_card (attachment_holes G ht P Q x)
  rw [card_product] at count
  have eq := count_holes G P Q
  omega

private theorem erase_vertex_edges (v : V) :
    rect G (univ.erase v) (univ.erase v) + 2 * G.degree v = 2*G.edgeFinset.card := by
  classical
  let R := (univ : Finset V).erase v
  have decomp (f : V → ℕ) : (∑ x, f x) = f v + ∑ x ∈ R, f x := by
    rw [add_comm]; exact (sum_erase_add _ _ (mem_univ v)).symm
  have row : ∑ x ∈ R, arc G v x = G.degree v := by
    have e := decomp (arc G v)
    rw [arc_sum] at e
    simpa [arc] using e.symm
  have col : ∑ x ∈ R, arc G x v = G.degree v := by simpa only [arc_symm G _ v] using row
  have total : (∑ x, ∑ y, arc G x y) = 2*G.edgeFinset.card := by
    simp_rw [arc_sum]; exact G.sum_degrees_eq_twice_card_edges
  rw [decomp (fun x => ∑ y, arc G x y),arc_sum] at total
  have rows (x : V) : (∑ y, arc G x y) = arc G x v + ∑ y ∈ R, arc G x y := decomp _
  simp_rw [rows] at total
  rw [sum_add_distrib,col] at total
  change (∑ x ∈ R, ∑ y ∈ R, arc G x y) + 2 * G.degree v = _
  omega

/-- If deleting a vertex gives a bipartition, neighbors on both sides force
a rectangle of missing edges. At sufficiently high density this leaves
one side free for the deleted vertex. -/
private theorem reinsert_dense_vertex (ht : G.CliqueFree 3) (v : V)
    (d : ((univ : Finset V).erase v) → Bool)
    (proper : ∀ x y : ((univ : Finset V).erase v), G.Adj x y → d x ≠ d y)
    (dense : ∀ a b : ℕ, a+b+1 = Fintype.card V → a*b+1 < G.edgeFinset.card) :
    ∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y := by
  classical
  let R := (univ : Finset V).erase v
  obtain ⟨P,Q,parts,dis,pi,qi⟩ := lift_parts G R d proper
  have e := rect_partition G P Q dis (rect_independent G P pi) (rect_independent G Q qi)
  rw [parts] at e
  have residual := erase_vertex_edges G v
  change rect G R R + _ = _ at residual
  have sizes := card_union_of_disjoint dis
  rw [parts] at sizes
  have rn : R.card + 1 = Fintype.card V := by
    simpa [R] using card_erase_add_one (mem_univ v)
  have bound := dense P.card Q.card (by omega)
  let A := G.neighborFinset v ∩ P
  let B := G.neighborFinset v ∩ Q
  have nb : A ∪ B = G.neighborFinset v := by
    ext x; change x ∈ (_ ∩ P) ∪ (_ ∩ Q) ↔ _
    rw [← inter_union_distrib_left,parts]
    simp only [R,mem_inter,mem_erase,mem_univ,and_true,G.mem_neighborFinset,and_iff_left_iff_imp]
    exact fun h => h.ne.symm
  have ab : A.card + B.card = G.degree v := by
    have disj : Disjoint A B := dis.mono (inter_subset_right) (inter_subset_right)
    rw [← card_union_of_disjoint disj, nb,G.card_neighborFinset_eq_degree]
  have holes := pair_holes G ht P Q v
  change A.card * B.card + _ ≤ _ at holes
  have side : A.card = 0 ∨ B.card = 0 := by
    by_contra! both
    have lin (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : a+b ≤ a*b+1 := by
      cases a <;> cases b <;> simp_all [Nat.succ_mul,Nat.mul_succ]; omega
    have le := lin A.card B.card (by omega) (by omega)
    omega
  have split (x : V) (hx : x ≠ v) : x ∈ P ∨ x ∈ Q := mem_union.mp
    (parts ▸ (show x ∈ R from mem_erase.mpr ⟨hx,mem_univ _⟩))
  have extend (S T : Finset V)
      (cover : ∀ x, x ≠ v → x ∈ S ∨ x ∈ T)
      (si : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y)
      (empty : (G.neighborFinset v ∩ S).card = 0) :
      ∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y := by
    have none {x} (hx : x ∈ S) (vx : G.Adj v x) := (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp empty)).le_bot
      (mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr vx,hx⟩)
    refine ⟨fun x => decide (x ∈ T),?_⟩
    intro x y edge same
    have eq : x ∈ T ↔ y ∈ T := by simpa using same
    by_cases tx : x ∈ T
    · exact ti x tx y (eq.mp tx) edge
    · have ty := fun h => tx (eq.mpr h)
      by_cases xv : x = v
      · subst x
        exact (notMem_empty y) (none ((cover y edge.ne.symm).resolve_right ty) edge)
      · have sx := (cover x xv).resolve_right tx
        by_cases yv : y = v
        · subst y; exact (notMem_empty x) (none sx edge.symm)
        · exact si x sx y ((cover y yv).resolve_right ty) edge
  rcases side with a | b
  · exact extend P Q split pi qi a
  · exact extend Q P (fun x hx => (split x hx).symm) qi pi b

/-- A triangle-free graph on ten vertices with at least 22 edges is bipartite. -/
theorem dense_ten_bipartite (ht : G.CliqueFree 3) (hn : Fintype.card V = 10)
    (hm : 22 ≤ G.edgeFinset.card) : ∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y := by
  classical
  by_cases large : ∀ v, 5 ≤ G.degree v
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hc : G.Colorable 2 := SimpleGraph.colorable_of_cliqueFree_lt_minDegree ht (by
      rw [hn]; exact G.le_minDegree_of_forall_le_degree 5 large)
    let c : G.Coloring Bool := hc.toColoring (by decide)
    exact ⟨c,fun _ _ => c.valid⟩
  push Not at large
  obtain ⟨v,small⟩ := large
  let R := (univ : Finset V).erase v
  let H := G.comap (Subtype.val : R → V)
  have rn : R.card = 9 := by simp [R,hn]
  have residual := erase_vertex_edges G v
  change rect G R R + _ = _ at residual
  have twice : rect G R R = 2*H.edgeFinset.card := induced_rect G R
  have many : 18 ≤ H.edgeFinset.card := by omega
  obtain ⟨d,proper⟩ := dense_nine_bipartite H (induced_tri G ht R) (by rwa [Fintype.card_coe]) many
  apply reinsert_dense_vertex G ht v d proper
  intro a b size
  have ha : a ≤ 9 := by omega
  interval_cases a <;> simp_all <;> omega

/-- A triangle-free graph on eleven vertices with at least 27 edges is bipartite. -/
theorem dense_eleven_bipartite (ht : G.CliqueFree 3) (hn : Fintype.card V = 11)
    (hm : 27 ≤ G.edgeFinset.card) : ∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y := by
  classical
  by_cases large : ∀ v, 5 ≤ G.degree v
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hc : G.Colorable 2 := SimpleGraph.colorable_of_cliqueFree_lt_minDegree ht (by
      rw [hn]; exact G.le_minDegree_of_forall_le_degree 5 large)
    let c : G.Coloring Bool := hc.toColoring (by decide)
    exact ⟨c,fun _ _ => c.valid⟩
  push Not at large
  obtain ⟨v,small⟩ := large
  let R := (univ : Finset V).erase v
  let H := G.comap (Subtype.val : R → V)
  have rn : R.card = 10 := by simp [R,hn]
  have residual := erase_vertex_edges G v
  change rect G R R + _ = _ at residual
  have twice : rect G R R = 2*H.edgeFinset.card := induced_rect G R
  have many : 22 ≤ H.edgeFinset.card := by omega
  obtain ⟨d,proper⟩ := dense_ten_bipartite H (induced_tri G ht R) (by rwa [Fintype.card_coe]) many
  apply reinsert_dense_vertex G ht v d proper
  intro a b size
  have ha : a ≤ 10 := by omega
  interval_cases a <;> simp_all <;> omega

private noncomputable def splitTerm (P Q : Finset V) (b : Bool) (x : V) :=
  min ((if b then 0 else 1) + (G.neighborFinset x ∩ P).card)
      ((if b then 1 else 0) + (G.neighborFinset x ∩ Q).card)

private theorem split_extension (ht : G.CliqueFree 3) (v : V) (P Q : Finset V)
    (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q) (b : Bool) :
    ∃ c, loss G c = rect G P P + rect G Q Q +
      2 * ∑ x ∈ G.neighborFinset v, splitTerm G P Q b x := by
  classical
  let U := G.neighborFinset v
  let R := Uᶜ.erase v
  change P ∪ Q = R at parts
  let d (b : Bool) (y : V) := if y=v then b else decide (y ∈ Q)
  have cp (b) (y) (hy : y ∈ P) : d b y = false := by
    have hr : y ∈ R := parts ▸ mem_union_left Q hy
    simp [d,(mem_erase.mp hr).1,disjoint_left.mp dis hy]
  have cq (b) (y) (hy : y ∈ Q) : d b y = true := by
    have hr : y ∈ R := parts ▸ mem_union_right P hy
    simp [d,(mem_erase.mp hr).1,hy]
  have residual : rect (monoGraph G (d b)) R R = rect G P P + rect G Q Q := by
    let M := monoGraph G (d b)
    have same (S : Finset V) (t : Bool) (coloring : ∀ y ∈ S, d b y = t) :
        rect M S S = rect G S S := by
      apply sum_congr rfl; intro x hx
      apply sum_congr rfl; intro y hy
      simp [arc,M,monoGraph,coloring x hx,coloring y hy]
    have cross : rect M P Q = 0 := by
      apply sum_eq_zero; intro x hx
      apply sum_eq_zero; intro y hy
      simp [arc,M,monoGraph,cp b x hx,cq b y hy]
    change rect M R R = _
    rw [← parts,rect_union_square M P Q dis,same P false (cp b),same Q true (cq b),cross]
    omega
  let n (S : Finset V) (x : V) := (G.neighborFinset x ∩ S).card
  have row (x) (hx : x ∈ U) (b t : Bool) : sideCost G v (d b) x t =
      (if t=b then 1 else 0) + (if t then n Q x else n P x) := by
    let f (y : V) : ℕ := if G.Adj x y ∧ t = d b y then 1 else 0
    have grouped (S : Finset V) (k : Bool) (h : ∀ y ∈ S, d b y = k) :
        ∑ y ∈ S, f y = if t=k then n S x else 0 := by
      by_cases eq : t=k
      · rw [if_pos eq,show n S x = ∑ y ∈ S, arc G x y from (arc_on G x S).symm]
        apply sum_congr rfl; intro y hy; simp [f,arc,h y hy,eq]
      · rw [if_neg eq]; apply sum_eq_zero; intro y hy; simp [f,h y hy,eq]
    have sumP := grouped P false (cp b)
    have sumQ := grouped Q true (cq b)
    have xv := ((G.mem_neighborFinset v x).mp hx).symm
    have vr : v ∉ R := notMem_erase _ _
    have eq : insert v R = Uᶜ := insert_erase (by simp [U])
    calc
      _ = ∑ y ∈ Uᶜ, f y := by simp only [sideCost,U,f,sum_boole,Nat.cast_id]
      _ = _ := by
        rw [← eq,sum_insert vr,← parts,sum_union dis,sumP,sumQ]
        cases t <;> cases b <;> simp [f,d,xv]
  obtain ⟨c,_,eq⟩ := (best_extension G ht v (d b)).1
  refine ⟨c,eq.trans ?_⟩
  change rect (monoGraph G (d b)) R R + 2 * ∑ x ∈ U, min (sideCost G v (d b) x false) (sideCost G v (d b) x true) = _
  rw [residual]
  congr 2
  apply sum_congr rfl; intro x hx
  rw [row x hx b false,row x hx b true]
  cases b <;> rfl

private theorem thin_split (ht : G.CliqueFree 3) (v : V) (P Q : Finset V)
    (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (thin : ∀ x ∈ G.neighborFinset v, (G.neighborFinset x ∩ P).card ≤ 1 ∨
      (G.neighborFinset x ∩ Q).card ≤ 1) : ∃ c, loss G c ≤ rect G P P + rect G Q Q + 3 * G.degree v := by
  classical
  obtain ⟨c₀,e₀⟩ := split_extension G ht v P Q parts dis false
  obtain ⟨c₁,e₁⟩ := split_extension G ht v P Q parts dis true
  have bounded (x) (hx : x ∈ G.neighborFinset v) :
      splitTerm G P Q false x + splitTerm G P Q true x ≤ 3 := by
    have small := thin x hx
    simp [splitTerm]
    omega
  have total := sum_le_sum (s := G.neighborFinset v) bounded
  rw [sum_add_distrib] at total
  simp only [sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree] at total
  by_contra! bad
  have := bad c₀
  have := bad c₁
  omega

/-- Averaging the two colors of the root after optimizing its independent
neighbors loses at most 3/2 edges per neighbor if each one touches at
most one vertex on one of the two sides of the bipartite residual. -/
theorem thin_attachment_extension (ht : G.CliqueFree 3) (v : V) (P Q : Finset V)
    (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (thin : ∀ x ∈ G.neighborFinset v, (G.neighborFinset x ∩ P).card ≤ 1 ∨
      (G.neighborFinset x ∩ Q).card ≤ 1) : ∃ c, loss G c ≤ 3 * G.degree v := by
  simpa [rect_independent G P pi,rect_independent G Q qi] using thin_split G ht v P Q parts dis thin

/-- Averaging the two colors of the root after optimizing its independent
neighbors loses at most 3/2 edges per neighbor whenever the bipartite
residual has at most three missing cross pairs. -/
private theorem three_hole_extension (ht : G.CliqueFree 3) (v : V) (P Q : Finset V)
    (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (few : P.card*Q.card ≤ rect G P Q + 3) : ∃ c, loss G c ≤ 3 * G.degree v := by
  apply thin_attachment_extension G ht v P Q parts dis pi qi
  intro x _
  have miss := pair_holes G ht P Q x
  by_contra! both
  have lower := Nat.mul_le_mul both.1 both.2
  omega

/-- For degree eleven, only residuals with 18 through 21 edges remain:
sparse residuals use the neighborhood cut, and dense residuals use an
optimized bipartite extension. -/
theorem degree_eleven_residual (ht : G.CliqueFree 3) (hn : Fintype.card V = 22) (v : V)
    (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    (H.edgeFinset.card ≤ 17 ∨ 22 ≤ H.edgeFinset.card) → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H regime
  have e : rect G R R = 2*H.edgeFinset.card := induced_rect G R
  rcases regime with low | high
  · exact sparse_root G ht v (show rect G R R ≤ 34 by omega)
  have sz : R.card = 10 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  obtain ⟨d,proper⟩ := dense_ten_bipartite H (induced_tri G ht R) (by rwa [Fintype.card_coe]) high
  obtain ⟨P,Q,parts,dis,pi,qi⟩ := lift_parts G R d proper
  have split := rect_partition G P Q dis (rect_independent G P pi) (rect_independent G Q qi)
  rw [parts] at split
  have sizes := card_union_of_disjoint dis
  rw [parts,sz] at sizes
  have bound (a b : ℕ) (h : a+b=10) : a*b ≤ 25 := by
    have ha : a ≤ 10 := by omega
    interval_cases a <;> simp_all <;> omega
  have lim := bound _ _ sizes.symm
  obtain ⟨c,hc⟩ := three_hole_extension G ht v P Q parts dis pi qi (by omega)
  exact ⟨c,by omega⟩

theorem degree_eleven_masks (ht : G.CliqueFree 3) (hn : Fintype.card V = 22) (v : V)
    (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    R.powerset.card = 1024 ∧ ((∃ c, loss G c ≤ 34) ↔
      ∃ P ∈ R.powerset, extensionCost G v (fun x => decide (x ∈ P)) ≤ 34) := by
  classical
  intro R
  refine ⟨?_,residual_threshold G ht v 34⟩
  change ((G.neighborFinset v)ᶜ.erase v).powerset.card = 1024
  rw [card_powerset,card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  decide

private theorem move_block (ht : G.CliqueFree 3) (v : V) (P Q A B : Finset V)
    (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (sa : A ⊆ P) (sb : B ⊆ Q) (block : A ×ˢ B ⊆ holes G P Q) :
    ∃ c, loss G c ≤ 2*(B.card*(P.card-A.card)) +
      2*∑ x ∈ G.neighborFinset v, splitTerm G (Q \ B) (B ∪ P) true x := by
  classical
  have cover : (Q \ B) ∪ (B ∪ P) = (G.neighborFinset v)ᶜ.erase v := by
    rw [← union_assoc,sdiff_union_of_subset sb,union_comm,parts]
  have dj : Disjoint (Q \ B) (B ∪ P) := disjoint_union_right.mpr
    ⟨sdiff_disjoint,dis.symm.mono_left sdiff_subset⟩
  have row (q) (hq : q ∈ B) : ∑ p ∈ P, arc G q p ≤ P.card-A.card := by
    rw [arc_on,← card_sdiff_of_subset sa]
    apply card_le_card; intro p hp
    apply mem_sdiff.mpr
    refine ⟨(mem_inter.mp hp).2,fun ha => ?_⟩
    have absent := block (show (p,q) ∈ A ×ˢ B from mem_product.mpr ⟨ha,hq⟩)
    exact (mem_filter.mp absent).2 ((G.mem_neighborFinset q p).mp (mem_inter.mp hp).1).symm
  have cross := sum_le_sum (s := B) row
  simp only [sum_const,Nat.nsmul_eq_mul] at cross
  change rect G B P ≤ _ at cross
  obtain ⟨c,eq⟩ := split_extension G ht v (Q \ B) (B ∪ P) cover dj true
  have ic := rect_independent G (Q \ B) (fun i hi j hj => qi i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1)
  have ib := rect_independent G B (fun i hi j hj => qi i (sb hi) j (sb hj))
  rw [ic,rect_partition G B P (dis.symm.mono_left sb) ib (rect_independent G P pi)] at eq
  exact ⟨c,by omega⟩

/-- A thick attachment uses a two-by-two rectangle of missing pairs.
With at most one further missing pair, moving those two vertices across
still bounds the sum of the extension costs of three cuts. -/
private theorem five_hole_cut (ht : G.CliqueFree 3) (v : V) (dv : G.degree v ≤ 11)
    (P Q : Finset V) (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (q5 : Q.card ≤ 5) (few : (holes G P Q).card ≤ 5) : ∃ c, loss G c ≤ 32 := by
  classical
  let R := (G.neighborFinset v)ᶜ.erase v
  change P ∪ Q = R at parts
  have ip := rect_independent G P pi
  have iq := rect_independent G Q qi
  let nbr (x : V) (S : Finset V) := G.neighborFinset x ∩ S
  by_cases thin : ∀ x ∈ G.neighborFinset v, (nbr x P).card ≤ 1 ∨ (nbr x Q).card ≤ 1
  · obtain ⟨c,h⟩ := thin_attachment_extension G ht v P Q parts dis pi qi thin
    have even := loss_twice G c
    exact ⟨c,by omega⟩
  push Not at thin
  obtain ⟨w,_,bigL,bigR⟩ := thin
  let A := nbr w P
  let B := nbr w Q
  have subA : A ⊆ P := inter_subset_right
  have subB : B ⊆ Q := inter_subset_right
  have subH : A ×ˢ B ⊆ holes G P Q := attachment_holes G ht P Q w
  have missing := card_le_card subH
  rw [card_product] at missing
  change 1 < A.card at bigL
  change 1 < B.card at bigR
  have a2 : A.card = 2 := by
    by_contra! h
    have := Nat.mul_le_mul (show 3 ≤ A.card by omega) bigR
    omega
  have b2 : B.card = 2 := by
    by_contra! h
    have := Nat.mul_le_mul bigL (show 3 ≤ B.card by omega)
    omega
  let F := holes G P Q \ (A ×ˢ B)
  have extra : F.card ≤ 1 := by
    dsimp only [F]; rw [card_sdiff_of_subset subH,card_product,a2,b2]; omega
  let C := P \ A
  let D := A ∪ Q
  have moving : 2*(A.card*(Q.card-B.card)) ≤ 12 := by rw [a2,b2]; omega
  have bound (x : V) : splitTerm G P Q false x + splitTerm G P Q true x +
      splitTerm G C D true x ≤ 4 := by
    have lc : (nbr x C).card ≤ (nbr x P).card :=
      card_le_card (inter_subset_inter (Subset.rfl) sdiff_subset)
    have rd : (nbr x D).card ≤ 2 + (nbr x Q).card := by
      have s := card_union_le (nbr x A) (nbr x Q)
      have a : (nbr x A).card ≤ A.card := card_le_card inter_subset_right
      change (G.neighborFinset x ∩ (A ∪ Q)).card ≤ _
      rw [inter_union_distrib_left]
      change (nbr x A ∪ nbr x Q).card ≤ _
      omega
    simp only [splitTerm,Bool.false_eq_true,if_false,if_true,zero_add]
    change min (1+(nbr x P).card) (nbr x Q).card + min (nbr x P).card (1+(nbr x Q).card) +
      min (nbr x C).card (1+(nbr x D).card) ≤ 4
    by_cases lp : (nbr x P).card = 0
    · omega
    by_cases rq : (nbr x Q).card = 0
    · omega
    let E := Q \ B
    have outsideL : nbr x C ×ˢ nbr x Q ⊆ F := by
      rintro ⟨p,q⟩ h
      obtain ⟨hp,hq⟩ := mem_product.mp h
      obtain ⟨xp,pc⟩ := mem_inter.mp hp
      apply mem_sdiff.mpr
      refine ⟨attachment_holes G ht P Q x (mem_product.mpr ⟨mem_inter.mpr ⟨xp,(mem_sdiff.mp pc).1⟩,hq⟩),?_⟩
      exact fun bad => (mem_sdiff.mp pc).2 (mem_product.mp bad).1
    have outsideR : nbr x P ×ˢ nbr x E ⊆ F := by
      rintro ⟨p,q⟩ h
      obtain ⟨hp,hq⟩ := mem_product.mp h
      obtain ⟨xq,qe⟩ := mem_inter.mp hq
      apply mem_sdiff.mpr
      refine ⟨attachment_holes G ht P Q x (mem_product.mpr ⟨hp,mem_inter.mpr ⟨xq,(mem_sdiff.mp qe).1⟩⟩),?_⟩
      exact fun bad => (mem_sdiff.mp qe).2 (mem_product.mp bad).2
    have leL := card_le_card outsideL
    have leR := card_le_card outsideR
    rw [card_product] at leL leR
    have c1 : (nbr x C).card ≤ 1 := by
      have h := Nat.mul_le_mul_left (nbr x C).card (show 1 ≤ (nbr x Q).card by omega)
      omega
    by_cases smallP : (nbr x P).card ≤ 1
    · omega
    by_cases smallQ : (nbr x Q).card ≤ 1
    · omega
    have zero (a b : ℕ) (big : 2 ≤ b) (h : a*b ≤ 1) : a = 0 := by
      have k := Nat.mul_le_mul_left a big
      omega
    have zc := zero _ _ (show 2 ≤ (nbr x Q).card by omega) (leL.trans extra)
    have ze := zero _ _ (show 2 ≤ (nbr x P).card by omega) (by rw [Nat.mul_comm]; exact leR.trans extra)
    have cap (S T : Finset V) (size : T.card=2) (z : (nbr x (S \ T)).card=0) :
        (nbr x S).card ≤ 2 := by
      apply le_trans (card_le_card (show nbr x S ⊆ T from ?_)) size.le
      intro y hy
      by_contra out
      have h : y ∈ nbr x (S \ T) := mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_sdiff.mpr ⟨(mem_inter.mp hy).2,out⟩⟩
      rw [card_eq_zero.mp z] at h
      exact notMem_empty _ h
    have l := cap P A a2 zc
    have r := cap Q B b2 ze
    omega
  obtain ⟨c₀,e₀⟩ := split_extension G ht v P Q parts dis false
  obtain ⟨c₁,e₁⟩ := split_extension G ht v P Q parts dis true
  obtain ⟨c₂,e₂⟩ := move_block G ht v Q P B A (by rwa [union_comm]) dis.symm qi pi
    subB subA (attachment_holes G ht Q P w)
  change loss G c₂ ≤ 2*(A.card*(Q.card-B.card)) +
    2*∑ x ∈ G.neighborFinset v, splitTerm G C D true x at e₂
  rw [ip,iq] at e₀ e₁
  have total := sum_le_sum (s := G.neighborFinset v) (fun x _ => bound x)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree] at total
  by_contra! bad
  have := bad c₀
  have := bad c₁
  have := bad c₂
  have := loss_twice G c₂
  omega

omit [Fintype V] in
private theorem hole_flip (P Q : Finset V) (p q : V) :
    (q,p) ∈ holes G Q P ↔ (p,q) ∈ holes G P Q := by
  simp [holes,G.adj_comm q p,and_comm]

private theorem full_six_block (ht : G.CliqueFree 3) (v : V) (dv : G.degree v = 11)
    (P Q A B : Finset V) (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (sa : A ⊆ P) (sb : B ⊆ Q) (a2 : A.card = 2) (b3 : B.card = 3)
    (p5 : P.card = 5) (q5 : Q.card = 5) (block : A ×ˢ B = holes G P Q) :
    ∃ c, loss G c ≤ 32 := by
  classical
  have bound (x : V) : splitTerm G P Q true x + splitTerm G (Q \ B) (B ∪ P) true x ≤ 2 := by
    let N := G.neighborFinset x
    let n (S : Finset V) := (N ∩ S).card
    have s : n (Q \ B) ≤ 2 := by
      have h : (Q \ B).card=2 := by rw [card_sdiff_of_subset sb,q5,b3]
      exact (card_le_card inter_subset_right).trans h.le
    have r : n (Q \ B) ≤ n Q := card_le_card (inter_subset_inter Subset.rfl sdiff_subset)
    simp only [splitTerm,if_true,zero_add]
    change min (n P) (1+n Q) + min (n (Q \ B)) (1+n (B ∪ P)) ≤ 2
    by_cases p : n P = 0
    · omega
    by_cases q : n Q = 0
    · omega
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<n Q by omega)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<n P by omega)
    have sub := attachment_holes G ht P Q x
    rw [← block] at sub
    have small : n P ≤ 2 := by
      rw [← a2]; apply card_le_card; intro t h
      exact (mem_product.mp (sub (show (t,j) ∈ (N ∩ P) ×ˢ (N ∩ Q) from mem_product.mpr ⟨h,hj⟩))).1
    have zero : n (Q \ B) = 0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro t h
      obtain ⟨xt,qt⟩ := mem_inter.mp h
      exact (mem_sdiff.mp qt).2 (mem_product.mp (sub (show (i,t) ∈ (N ∩ P) ×ˢ (N ∩ Q) from
        mem_product.mpr ⟨hi,mem_inter.mpr ⟨xt,(mem_sdiff.mp qt).1⟩⟩))).2
    omega
  obtain ⟨c,h⟩ := split_extension G ht v P Q parts dis true
  rw [rect_independent G P pi,rect_independent G Q qi] at h
  obtain ⟨d,k⟩ := move_block G ht v P Q A B parts dis pi qi sa sb block.subset
  rw [b3,p5,a2] at k
  have total := sum_le_sum (s := G.neighborFinset v) (fun x _ => bound x)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,dv] at total
  by_contra! bad
  have := bad c
  have := bad d
  omega

/-- In the oriented five-by-five residual, each row has at most one missing
pair outside the initial rectangle. A common extra column widens the
rectangle to two by three. Otherwise all thick attachments stay in the
original rectangle on the side that is moved. -/
private theorem oriented_six_cut (ht : G.CliqueFree 3) (v : V) (dv : G.degree v = 11)
    (P Q A B : Finset V) (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (sa : A ⊆ P) (sb : B ⊆ Q) (a2 : A.card = 2) (b2 : B.card = 2)
    (p5 : P.card = 5) (q5 : Q.card = 5) (block : A ×ˢ B ⊆ holes G P Q) (few : (holes G P Q).card ≤ 6)
    (row : ∀ p q r : V, (p,q) ∈ holes G P Q \ (A ×ˢ B) → (p,r) ∈ holes G P Q \ (A ×ˢ B) → q=r) :
    ∃ c, loss G c ≤ 32 := by
  classical
  by_cases wide : ∃ j ∈ Q \ B, ∀ p ∈ A, (p,j) ∈ holes G P Q
  · obtain ⟨j,hj,all⟩ := wide
    have three : (insert j B).card=3 := by rw [card_insert_of_notMem (mem_sdiff.mp hj).2,b2]
    apply full_six_block G ht v dv P Q A (insert j B) parts dis pi qi sa
      (insert_subset (mem_sdiff.mp hj).1 sb) a2 three p5 q5
    apply eq_of_subset_of_card_le
    · rintro ⟨p,q⟩ h
      obtain ⟨pa,qb⟩ := mem_product.mp h
      rcases mem_insert.mp qb with rfl | inB
      · exact all p pa
      · exact block (mem_product.mpr ⟨pa,inB⟩)
    · rw [card_product,a2,three]; exact few
  have bound (x : V) : splitTerm G P Q false x + splitTerm G P Q true x +
      splitTerm G (Q \ B) (B ∪ P) true x ≤ 4 := by
    let N := G.neighborFinset x
    let n (S : Finset V) := (N ∩ S).card
    have ep : n (Q \ B) ≤ n Q := card_le_card (inter_subset_inter Subset.rfl sdiff_subset)
    have e3 : n (Q \ B) ≤ 3 := by
      have h : (Q \ B).card = 3 := by rw [card_sdiff_of_subset sb,q5,b2]
      exact (card_le_card inter_subset_right).trans h.le
    simp only [splitTerm,Bool.false_eq_true,if_false,if_true,zero_add]
    change min (1+n P) (n Q) + min (n P) (1+n Q) + min (n (Q \ B)) (1+n (B ∪ P)) ≤ 4
    by_cases zeroP : n P = 0
    · omega
    by_cases zeroQ : n Q = 0
    · omega
    have sub : (N ∩ P) ×ˢ (N ∩ Q) ⊆ holes G P Q := attachment_holes G ht P Q x
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<n P by omega)
    have stray (j) (hj : j ∈ N ∩ (Q \ B)) : (p,j) ∈ holes G P Q \ (A ×ˢ B) := by
      obtain ⟨xj,side⟩ := mem_inter.mp hj
      exact mem_sdiff.mpr ⟨sub (mem_product.mpr ⟨hp,mem_inter.mpr ⟨xj,(mem_sdiff.mp side).1⟩⟩),
        fun h => (mem_sdiff.mp side).2 (mem_product.mp h).2⟩
    have e1 : n (Q \ B) ≤ 1 := by
      by_contra! big
      obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp big
      exact ne (row p j k (stray j hj) (stray k hk))
    by_cases smallP : n P ≤ 1
    · omega
    by_cases smallQ : n Q ≤ 1
    · omega
    obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp (show 1<n Q by omega)
    have left : N ∩ P ⊆ A := by
      intro i hi
      by_contra out
      have extra (t) (h : t ∈ N ∩ Q) : (i,t) ∈ holes G P Q \ (A ×ˢ B) :=
        mem_sdiff.mpr ⟨sub (mem_product.mpr ⟨hi,h⟩),fun bad => out (mem_product.mp bad).1⟩
      exact ne (row i j k (extra j hj) (extra k hk))
    have eqL : N ∩ P = A := eq_of_subset_of_card_le left (by change A.card ≤ n P; omega)
    have right : N ∩ Q ⊆ B := by
      intro t ht'
      by_contra out
      apply wide
      refine ⟨t,mem_sdiff.mpr ⟨(mem_inter.mp ht').2,out⟩,?_⟩
      intro i hi; exact sub (mem_product.mpr ⟨eqL ▸ hi,ht'⟩)
    have zero : n (Q \ B) = 0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro t h
      obtain ⟨xt,qt⟩ := mem_inter.mp h
      exact (mem_sdiff.mp qt).2 (right (mem_inter.mpr ⟨xt,(mem_sdiff.mp qt).1⟩))
    have lp : n P ≤ 2 := (card_le_card left).trans a2.le
    have rq : n Q ≤ 2 := (card_le_card right).trans b2.le
    omega
  obtain ⟨c,h⟩ := split_extension G ht v P Q parts dis false
  obtain ⟨d,k⟩ := split_extension G ht v P Q parts dis true
  rw [rect_independent G P pi,rect_independent G Q qi] at h k
  obtain ⟨f,l⟩ := move_block G ht v P Q A B parts dis pi qi sa sb block
  rw [b2,p5,a2] at l
  have total := sum_le_sum (s := G.neighborFinset v) (fun x _ => bound x)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,dv] at total
  by_contra! bad
  have := bad c
  have := bad d
  have := bad f
  have := loss_twice G f
  omega

private theorem balanced_six_cut (ht : G.CliqueFree 3) (v : V) (dv : G.degree v = 11)
    (P Q : Finset V) (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (p5 : P.card=5) (q5 : Q.card=5) (few : (holes G P Q).card ≤ 6) :
    ∃ c, loss G c ≤ 32 := by
  classical
  by_cases thin : ∀ x ∈ G.neighborFinset v, (G.neighborFinset x ∩ P).card ≤ 1 ∨
      (G.neighborFinset x ∩ Q).card ≤ 1
  · obtain ⟨c,h⟩ := thin_attachment_extension G ht v P Q parts dis pi qi thin
    have := loss_twice G c
    exact ⟨c,by omega⟩
  push Not at thin
  obtain ⟨w,_,l,r⟩ := thin
  obtain ⟨A,subA,a2⟩ := exists_subset_card_eq l
  obtain ⟨B,subB,b2⟩ := exists_subset_card_eq r
  have sa := subA.trans inter_subset_right
  have sb := subB.trans inter_subset_right
  have block : A ×ˢ B ⊆ holes G P Q := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact attachment_holes G ht P Q w (mem_product.mpr ⟨subA hp,subB hq⟩)
  let F := holes G P Q \ (A ×ˢ B)
  have small : F.card ≤ 2 := by dsimp [F]; rw [card_sdiff_of_subset block,card_product,a2,b2]; omega
  by_cases orient : ∀ p q r : V, (p,q) ∈ F → (p,r) ∈ F → q=r
  · exact oriented_six_cut G ht v dv P Q A B parts dis pi qi sa sb a2 b2 p5 q5 block few orient
  push Not at orient
  obtain ⟨p,j,k,hj,hk,ne⟩ := orient
  have eq : {(p,j),(p,k)} = F := by
    apply eq_of_subset_of_card_le
    · simpa [insert_subset_iff] using And.intro hj hk
    · simpa [ne] using small
  have flip (q i : V) (h : (q,i) ∈ holes G Q P \ (B ×ˢ A)) : (i,q) ∈ F := by
    obtain ⟨bad,out⟩ := mem_sdiff.mp h
    refine mem_sdiff.mpr ⟨(hole_flip G P Q i q).mp bad,fun inside => ?_⟩
    exact out (mem_product.mpr (mem_product.mp inside).symm)
  have single {q i : V} (h : (i,q) ∈ F) : i=p := by
    rw [← eq] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with h | h <;> exact congrArg Prod.fst h
  have flipped : B ×ˢ A ⊆ holes G Q P := by
    rintro ⟨q,i⟩ h
    exact (hole_flip G P Q i q).mpr (block (mem_product.mpr (mem_product.mp h).symm))
  have sz := count_holes G Q P
  have sz' := count_holes G P Q
  rw [rect_symm G Q P,Nat.mul_comm Q.card P.card] at sz
  exact oriented_six_cut G ht v dv Q P B A (by rwa [union_comm]) dis.symm qi pi sb sa b2 a2 q5 p5
    flipped (by omega) (fun q i t a b => (single (flip q i a)).trans (single (flip q t b)).symm)

/-- For degree eleven, any bipartite ten-vertex residual with at least
nineteen edges gives a cut losing at most sixteen undirected edges. -/
theorem degree_eleven_bipartite_ge_nineteen (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    19 ≤ H.edgeFinset.card → H.Colorable 2 → ∃ c, loss G c ≤ 32 := by
  classical
  intro R H edges bip
  have sz : R.card = 10 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  let d : H.Coloring Bool := bip.toColoring (by decide)
  obtain ⟨P,Q,parts,dis,pi,qi⟩ := lift_parts G R d (fun _ _ => d.valid)
  have ip := rect_independent G P pi
  have iq := rect_independent G Q qi
  have cross : 19 ≤ rect G P Q := by
    have s := rect_partition G P Q dis ip iq
    rw [parts,induced_rect] at s
    change 2 * H.edgeFinset.card = _ at s
    omega
  have sizes := card_union_of_disjoint dis
  rw [parts,sz] at sizes
  have cap (p q : ℕ) (h : p+q=10) : p*q ≤ 25 := by
    have hp : p≤10 := by omega
    interval_cases p <;> simp_all <;> omega
  have prod := cap _ _ sizes.symm
  have miss := count_holes G P Q
  by_cases almost : P.card*Q.card ≤ 24
  · by_cases small : Q.card ≤ 5
    · exact five_hole_cut G ht v dv.le P Q parts dis pi qi small (by omega)
    · have flipped := count_holes G Q P
      rw [rect_symm G Q P,Nat.mul_comm Q.card P.card] at flipped
      exact five_hole_cut G ht v dv.le Q P (by rwa [union_comm]) dis.symm qi pi (by omega) (by omega)
  have geom (p q : ℕ) (h : p+q=10) (big : 25 ≤ p*q) : p=5 ∧ q=5 := by
    have hp : p ≤ 10 := by omega
    interval_cases p <;> simp_all <;> omega
  obtain ⟨hp,hq⟩ := geom _ _ sizes.symm (by omega)
  exact balanced_six_cut G ht v dv P Q parts dis pi qi hp hq (by omega)

theorem degree_eleven_bipartite_ge_twenty (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    20 ≤ H.edgeFinset.card → H.Colorable 2 → ∃ c, loss G c ≤ 32 := by
  intro R H he
  exact degree_eleven_bipartite_ge_nineteen G ht hn v dv ((by decide : 19 ≤ 20).trans he)

theorem degree_eleven_bipartite_21 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 21 → H.Colorable 2 → ∃ c, loss G c ≤ 32 := by
  intro R H he
  exact degree_eleven_bipartite_ge_twenty G ht hn v dv ((by decide : 20 ≤ 21).trans he.ge)

private theorem edge_sum_moment {k : ℕ} (no : ∀ x y, G.Adj x y → G.degree x + G.degree y < k+1) :
    (∀ x, G.degree x * G.degree x + score G x ≤ k * G.degree x) ∧
    (∑ x, G.degree x * G.degree x) + (∑ x, G.degree x * G.degree x) ≤ k * ∑ x, G.degree x := by
  classical
  have bound (x : V) : G.degree x * G.degree x + score G x ≤ k * G.degree x := by
    rw [score_eq_sum]
    have e := sum_le_sum (s := G.neighborFinset x) (fun y hy =>
      Nat.le_of_lt_succ (no x y ((G.mem_neighborFinset x y).mp hy)))
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree] at e
    rw [Nat.mul_comm k]; exact e
  have up := sum_le_sum (s := (univ : Finset V)) (fun x _ => bound x)
  rw [sum_add_distrib,sum_scores,← mul_sum] at up
  exact ⟨bound,up⟩

/-- If no adjacent degrees sum to nine, equality at twenty edges forces
all ten degrees to be four. -/
private theorem twenty_regular_of_no_pair (hn : Fintype.card V = 10)
    (he : 20 ≤ G.edgeFinset.card) (no : ∀ x y, G.Adj x y → G.degree x + G.degree y < 9) :
    G.edgeFinset.card = 20 ∧ ∀ x, G.degree x = 4 := by
  classical
  have up := (edge_sum_moment G no).2
  have tangent4 (x : V) : 8*G.degree x ≤ G.degree x*G.degree x + 16 := by
    have sq := sq_nonneg ((G.degree x : ℤ)-4)
    exact_mod_cast (show 8*(G.degree x : ℤ) ≤ (G.degree x : ℤ)*G.degree x + 16 by nlinarith)
  have low := sum_le_sum (s := (univ : Finset V)) (fun x _ => tangent4 x)
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,hn,Nat.nsmul_eq_mul] at low
  let moment := ∑ x : V, G.degree x * G.degree x
  let degrees := ∑ x : V, G.degree x
  change moment + moment ≤ 8 * degrees at up
  change 8 * degrees ≤ moment + 160 at low
  have ds : degrees = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  refine ⟨by omega,fun x => ?_⟩
  have point := sharp_at tangent4 (by
    simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,hn,Nat.nsmul_eq_mul]
    change 8 * degrees = moment + 160
    omega) x
  have bound := G.degree_lt_card_verts x
  rw [hn] at bound
  generalize G.degree x = d at point bound ⊢
  interval_cases d <;> omega

omit [Fintype V] in
private theorem cover_of_pair (R : Finset V) {k : ℕ}
    (ht : G.CliqueFree 3) (full : let H := G.comap (Subtype.val : R → V)
      ∃ a b : R, H.Adj a b ∧ k ≤ H.degree a + H.degree b) :
    ∃ P Q : Finset V, P ∪ Q ⊆ R ∧ k ≤ (P ∪ Q).card ∧ Disjoint P Q ∧
      (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) ∧ (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) := by
  classical
  let H := G.comap (Subtype.val : R → V)
  obtain ⟨a,b,edge,large⟩ := full
  let emb : R ↪ V := Function.Embedding.subtype _
  let T (x : R) := (H.neighborFinset x).map emb
  have adj (x : R) {y : V} (hy : y ∈ T x) : G.Adj x.val y := by
    obtain ⟨t,ht',rfl⟩ := mem_map.mp hy
    exact (H.mem_neighborFinset x t).mp ht'
  have inside (x : R) : T x ⊆ R := by
    intro y hy; obtain ⟨t,_,rfl⟩ := mem_map.mp hy; exact t.property
  have independent (x : R) (p) (hp : p ∈ T x) (q) (hq : q ∈ T x) : ¬ G.Adj p q :=
    fun pq => ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨adj x hp,adj x hq,pq⟩)
  have dis : Disjoint (T a) (T b) := disjoint_left.mpr fun _ h k =>
    ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(show G.Adj a.val b.val from edge),adj a h,adj b k⟩)
  refine ⟨T a,T b,union_subset (inside a) (inside b),?_,dis,independent a,independent b⟩
  rw [card_union_of_disjoint dis]
  simpa [T] using large

omit [Fintype V] in
private theorem cover_colorable (R P Q : Finset V) (parts : P ∪ Q = R)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) :
    (G.comap (Subtype.val : R → V)).Colorable 2 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun x : R => if x.val ∈ P then (0 : Fin 2) else 1) ?_⟩
  intro x y edge same
  have cover (t : R) : t.val ∈ P ∨ t.val ∈ Q := mem_union.mp (parts ▸ t.property)
  by_cases hx : x.val ∈ P <;> by_cases hy : y.val ∈ P
  · exact pi _ hx _ hy edge
  · simp [hx,hy] at same
  · simp [hx,hy] at same
  · exact qi _ ((cover x).resolve_left hx) _ ((cover y).resolve_left hy) edge

/-- With one neighbor of z on side P, the cut works if each other row
of missing pairs has width at most one. -/
private theorem single_defect_rows (ht : G.CliqueFree 3) (v z : V) {limit : ℕ} (allow : 3*G.degree v < 2*limit)
    (P Q : Finset V) (parts : insert z (P ∪ Q) = (G.neighborFinset v)ᶜ.erase v)
    (fresh : z ∉ P ∪ Q) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (one : (G.neighborFinset z ∩ P).card = 1)
    (rows : ∀ p ∈ P, p ∉ G.neighborFinset z ∩ P → ∀ S : Finset V,
      {p} ×ˢ S ⊆ (holes G P Q) \ ((G.neighborFinset z ∩ P) ×ˢ (G.neighborFinset z ∩ Q)) → S.card ≤ 1) :
    ∃ c, loss G c ≤ 2*limit := by
  classical
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  have hit : a ∈ G.neighborFinset z ∩ P := ha ▸ mem_singleton_self _
  have za := (G.mem_neighborFinset z a).mp (mem_inter.mp hit).1
  have zp : z ∉ P := fun h => fresh (mem_union_left _ h)
  have zq : z ∉ Q := fun h => fresh (mem_union_right _ h)
  have dis' : Disjoint (insert z P) Q := disjoint_insert_left.mpr ⟨zq,dis⟩
  have core : rect G (insert z P) (insert z P) = 2 := by
    have e := rect_union_square G {z} P (disjoint_singleton_left.mpr zp)
    have row : rect G {z} P = 1 := by simpa [rect,arc_on] using one
    have zz : rect G {z} {z} = 0 := by simp [rect,arc]
    simpa [row,zz,rect_independent G P pi] using e
  have thin (x : V) (_ : x ∈ G.neighborFinset v) : (G.neighborFinset x ∩ insert z P).card ≤ 1 ∨
      (G.neighborFinset x ∩ Q).card ≤ 1 := by
    by_cases small : (G.neighborFinset x ∩ Q).card ≤ 1
    · exact Or.inr small
    let A := G.neighborFinset z ∩ P
    let B := G.neighborFinset z ∩ Q
    let F := holes G P Q \ (A ×ˢ B)
    have only {p} (xp : G.Adj x p) (hp : p ∈ P) : p = a := by
      by_contra neq
      have sub : {p} ×ˢ (G.neighborFinset x ∩ Q) ⊆ F := by
        rintro ⟨t,q⟩ h
        obtain ⟨t',q'⟩ := mem_product.mp h
        obtain rfl := mem_singleton.mp t'
        refine mem_sdiff.mpr ⟨attachment_holes G ht P Q x
          (mem_product.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr xp,hp⟩,q'⟩),?_⟩
        intro bad
        have hit' : _ ∈ G.neighborFinset z ∩ P := (mem_product.mp bad).1
        rw [ha] at hit'; exact neq (mem_singleton.mp hit')
      have out : p ∉ G.neighborFinset z ∩ P := by simpa [ha] using neq
      exact small (rows p hp out _ sub)
    left
    by_cases xz : G.Adj x z
    · have sub : G.neighborFinset x ∩ insert z P ⊆ {z} := by
        intro y hy; obtain ⟨xy,side⟩ := mem_inter.mp hy
        rcases mem_insert.mp side with e | p
        · simpa using e
        · have h := (G.mem_neighborFinset x y).mp xy
          rw [only h p] at h
          exact False.elim (ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨xz,h,za⟩))
      simpa using card_le_card sub
    · have sub : G.neighborFinset x ∩ insert z P ⊆ {a} := by
        intro y hy; obtain ⟨xy,side⟩ := mem_inter.mp hy
        have h := (G.mem_neighborFinset x y).mp xy
        exact mem_singleton.mpr (only h ((mem_insert.mp side).resolve_left (fun e => xz (e ▸ h))))
      simpa using card_le_card sub
  obtain ⟨c,h⟩ := thin_split G ht v (insert z P) Q (by simpa using parts) dis' thin
  rw [core,rect_independent G Q qi] at h
  have even := loss_twice G c
  exact ⟨c,by omega⟩

private theorem single_defect_cut (ht : G.CliqueFree 3) (v z : V) {limit : ℕ} (allow : 3*G.degree v < 2*limit)
    (P Q : Finset V) (parts : insert z (P ∪ Q) = (G.neighborFinset v)ᶜ.erase v)
    (fresh : z ∉ P ∪ Q) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (one : (G.neighborFinset z ∩ P).card = 1)
    (few : (holes G P Q).card ≤ (G.neighborFinset z ∩ Q).card + 1) :
    ∃ c, loss G c ≤ 2*limit := by
  classical
  apply single_defect_rows G ht v z allow P Q parts fresh dis pi qi one
  intro p _ _ S sub
  have bound := card_le_card sub
  rw [card_product,card_singleton,one_mul,
    card_sdiff_of_subset (attachment_holes G ht P Q z),card_product,one,one_mul] at bound
  omega

/-- When the missing pairs form a rectangle with two rows, compare
two extensions. The first puts z with P. The second puts z with Q outside B. -/
private theorem rectangle_defect_cut (ht : G.CliqueFree 3) (v z : V) (dv : G.degree v = 11)
    (P Q : Finset V) (parts : insert z (P ∪ Q) = (G.neighborFinset v)ᶜ.erase v)
    (fresh : z ∉ P ∪ Q) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (a2 : (G.neighborFinset z ∩ P).card = 2)
    (width : Q.card ≤ (G.neighborFinset z ∩ Q).card + 2)
    (cross : (G.neighborFinset z ∩ Q).card * (P.card - 2) ≤ 10)
    (few : (holes G P Q).card ≤ 2 * (G.neighborFinset z ∩ Q).card) :
    ∃ c, loss G c ≤ 34 := by
  classical
  let A := G.neighborFinset z ∩ P
  let B := G.neighborFinset z ∩ Q
  let E := Q \ B
  have sa : A ⊆ P := inter_subset_right
  have sb : B ⊆ Q := inter_subset_right
  change A.card = 2 at a2
  change Q.card ≤ B.card + 2 at width
  change B.card * (P.card - 2) ≤ 10 at cross
  have e2 : E.card ≤ 2 := by dsimp [E]; rw [card_sdiff_of_subset sb]; omega
  have se : E ⊆ Q := sdiff_subset
  have zp : z ∉ P := fun h => fresh (mem_union_left _ h)
  have zq : z ∉ Q := fun h => fresh (mem_union_right _ h)
  have zpb : z ∉ P ∪ B := by
    intro h; exact (mem_union.mp h).elim zp (fun hb => zq (sb hb))
  have eqH : A ×ˢ B = holes G P Q := eq_of_subset_of_card_le (attachment_holes G ht P Q z)
    (by rw [card_product,a2]; exact few)
  have split : insert z E ∪ (P ∪ B) = (G.neighborFinset v)ᶜ.erase v := by
    rw [← parts]; simp only [insert_union]
    congr 1
    calc
      E ∪ (P ∪ B) = (E ∪ B) ∪ P := by ac_rfl
      _ = P ∪ Q := by rw [show E ∪ B = Q from sdiff_union_of_subset sb,union_comm]
  have dj : Disjoint (insert z E) (P ∪ B) :=
    disjoint_insert_left.mpr ⟨zpb,disjoint_union_right.mpr ⟨dis.symm.mono_left se,sdiff_disjoint⟩⟩
  have ic : rect G (insert z P) (insert z P) = 4 := by
    have eq := rect_union_square G {z} P (disjoint_singleton_left.mpr zp)
    have row : rect G {z} P = 2 := by simpa [rect,arc_on,A] using a2
    simpa [row,rect_independent G P pi,show rect G {z} {z} = 0 by simp [rect,arc]] using eq
  have ie : rect G (insert z E) (insert z E) = 0 := by
    apply rect_independent
    intro i hi j hj edge
    rcases mem_insert.mp hi with rfl | e <;> rcases mem_insert.mp hj with rfl | f
    · exact edge.ne rfl
    · exact (mem_sdiff.mp f).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,se f⟩)
    · exact (mem_sdiff.mp e).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,se e⟩)
    · exact qi _ (se e) _ (se f) edge
  have core : rect G (P ∪ B) (P ∪ B) ≤ 20 := by
    rw [rect_partition G P B (dis.mono_right sb) (rect_independent G P pi)
      (rect_independent G B (fun i hi j hj => qi i (sb hi) j (sb hj)))]
    have row (q) (hq : q ∈ B) : ∑ p ∈ P, arc G q p ≤ P.card-A.card := by
      rw [arc_on,← card_sdiff_of_subset sa]
      apply card_le_card; intro p hp
      apply mem_sdiff.mpr
      refine ⟨(mem_inter.mp hp).2,fun ha => ?_⟩
      have absent := eqH.subset (show (p,q) ∈ A ×ˢ B from mem_product.mpr ⟨ha,hq⟩)
      exact (mem_filter.mp absent).2 ((G.mem_neighborFinset q p).mp (mem_inter.mp hp).1).symm
    have sumBound := sum_le_sum (s := B) row
    simp only [sum_const,Nat.nsmul_eq_mul] at sumBound
    change rect G B P ≤ _ at sumBound
    rw [rect_symm G P B]
    rw [a2] at sumBound
    omega
  have point (x : V) : splitTerm G (insert z P) Q true x +
      splitTerm G (insert z E) (P ∪ B) true x ≤ 2 := by
    let N := G.neighborFinset x
    let n (S : Finset V) := (N ∩ S).card
    let u := if z ∈ N then 1 else 0
    have ins (S : Finset V) (h : z ∉ S) : n (insert z S) = u + n S := by
      by_cases xz : z ∈ N
      · have ez : N ∩ insert z S = insert z (N ∩ S) := by ext y; simp; grind
        simp [n,ez,h,u,xz,N,Nat.add_comm]
      · have ez : N ∩ insert z S = N ∩ S := by ext y; simp; grind
        simp [n,ez,u,xz]
    have mixed (hp : 0 < n P) (hq : 0 < n Q) : N ∩ P ⊆ A ∧ N ∩ Q ⊆ B := by
      obtain ⟨p,pp⟩ := card_pos.mp hp
      obtain ⟨q,qq⟩ := card_pos.mp hq
      have sub := attachment_holes G ht P Q x
      rw [← eqH] at sub
      exact ⟨fun t ht' => (mem_product.mp (sub (show (t,q) ∈ (N ∩ P) ×ˢ (N ∩ Q) from mem_product.mpr ⟨ht',qq⟩))).1,
        fun t ht' => (mem_product.mp (sub (show (p,t) ∈ (N ∩ P) ×ˢ (N ∩ Q) from mem_product.mpr ⟨pp,ht'⟩))).2⟩
    have leE : n E ≤ 2 := (card_le_card inter_subset_right).trans e2
    have pb : n (P ∪ B) = n P + n B := by
      dsimp [n]; rw [inter_union_distrib_left,card_union_of_disjoint ((dis.mono_right sb).mono inter_subset_right inter_subset_right)]
    have part : n E + n B = n Q := by
      dsimp [n]; rw [← card_union_of_disjoint ((show Disjoint E B from sdiff_disjoint).mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left,sdiff_union_of_subset sb]
    simp only [splitTerm,if_true,zero_add]
    change min (n (insert z P)) (1+n Q) + min (n (insert z E)) (1+n (P ∪ B)) ≤ 2
    rw [ins P zp,ins E (fun h => zq (se h)),pb]
    by_cases xz : z ∈ N
    · have zeros (S : Finset V) : n (G.neighborFinset z ∩ S) = 0 := by
        apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
        intro t h
        obtain ⟨xt,zt⟩ := mem_inter.mp h
        exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset x z).mp xz,
          (G.mem_neighborFinset x t).mp xt,(G.mem_neighborFinset z t).mp (mem_inter.mp zt).1⟩)
      have nb : n B = 0 := zeros Q
      have na : n A = 0 := zeros P
      have one : u = 1 := if_pos xz
      by_cases p : n P = 0
      · omega
      by_cases q : n Q = 0
      · omega
      have s := (mixed (by omega) (by omega)).1
      have t : N ∩ P ⊆ N ∩ A := fun i h => mem_inter.mpr ⟨(mem_inter.mp h).1,s h⟩
      have l : n P ≤ n A := card_le_card t
      omega
    · have no : u = 0 := if_neg xz
      by_cases p : n P = 0
      · omega
      by_cases q : n Q = 0
      · omega
      obtain ⟨l,r⟩ := mixed (by omega) (by omega)
      have small : n P ≤ 2 := (card_le_card l).trans a2.le
      have t : N ∩ Q ⊆ N ∩ B := fun i h => mem_inter.mpr ⟨(mem_inter.mp h).1,r h⟩
      have le : n Q ≤ n B := card_le_card t
      omega
  obtain ⟨c₁,h₁⟩ := split_extension G ht v (insert z P) Q (by simpa using parts)
    (disjoint_insert_left.mpr ⟨zq,dis⟩) true
  obtain ⟨c₂,h₂⟩ := split_extension G ht v (insert z E) (P ∪ B) split dj true
  rw [ic,rect_independent G Q qi] at h₁
  rw [ie] at h₂
  have total := sum_le_sum (s := G.neighborFinset v) (fun x _ => point x)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,dv] at total
  by_contra! bad
  have := bad c₁
  have := bad c₂
  omega

/-- An attachment of size four is the tight case. If its cost were too high,
every exterior vertex would have at least two neighbors in the attachment.
Each exterior edge then joins complementary pairs in the four-set. Counting
such edges on the two sides rules out the final odd equality case. -/
private theorem four_attachment_sum (ht : G.CliqueFree 3) (R S : Finset V)
    (sr : S ⊆ R) (s4 : S.card=4) (r10 : R.card=10)
    (ind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) (cap : ∀ i ∈ R, (G.neighborFinset i ∩ R).card ≤ 4)
    (edges : rect G R R = 38) (floor : 14 ≤ rect G S R) (k : V → ℕ)
    (bound : ∀ y, let a := (G.neighborFinset y ∩ S).card
      k y ≤ 4 ∧ k y ≤ 2*a+1 ∧ k y+2*a ≤ 9) : ∑ y ∈ R, k y ≤ 24 := by
  classical
  let T := R \ S
  let N (y : V) := G.neighborFinset y ∩ S
  let a (y : V) := (N y).card
  have tr : T ⊆ R := sdiff_subset
  have join : T ∪ S = R := sdiff_union_of_subset sr
  have dj : Disjoint T S := sdiff_disjoint
  have t6 : T.card = 6 := by dsimp [T]; rw [card_sdiff_of_subset sr,r10,s4]
  have ds : ∑ y ∈ T, a y = rect G S R := by
    have r : rect G R S = rect G T S + rect G S S := by
      conv_lhs => rw [show R=T ∪ S from join.symm]
      unfold rect; rw [sum_union dj]
    rw [rect_symm G R S,rect_independent G S ind,add_zero] at r
    exact (sum_congr rfl (fun y _ => (arc_on G y S).symm)).trans r.symm
  have inS : ∑ y ∈ S, k y ≤ 4 := by
    have z (y) (hy : y ∈ S) : a y = 0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro i hi
      exact ind y hy i (mem_inter.mp hi).2 ((G.mem_neighborFinset y i).mp (mem_inter.mp hi).1)
    have h := sum_le_sum (s := S) (fun y hy => (show k y ≤ 1 by
      have c := (bound y).2.1; change k y ≤ 2*a y+1 at c; rw [z y hy] at c; omega))
    simpa [s4] using h
  rw [← join,sum_union dj]
  by_contra! bad
  have both (y : V) : k y + a y ≤ 6 := by
    have h := bound y
    change k y ≤ 4 ∧ k y ≤ 2*a y+1 ∧ k y+2*a y ≤ 9 at h
    omega
  have many (y) (hy : y ∈ T) : 2 ≤ a y := by
    have h := sum_le_sum (s := T.erase y) (fun z _ => both z)
    have e := sum_erase_add (T) (fun z => k z+a z) hy
    conv_rhs at e => rw [sum_add_distrib,ds]
    simp only [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hy,t6] at h
    have c := (bound y).2.1
    change k y ≤ 2*a y+1 at c
    omega
  have small (y) : a y ≤ 4 := (card_le_card (inter_subset_right : N y ⊆ S)).trans s4.le
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
  have pair {i j} (hi : i ∈ T) (hj : j ∈ T) (ij : G.Adj i j) :
      a i = 2 ∧ a j = 2 ∧ (G.Adj s i ↔ ¬ G.Adj s j) := by
    have dis : Disjoint (N i) (N j) := (disjoint_neighborhoods G ht ij).mono inter_subset_left inter_subset_left
    have sub : N i ∪ N j ⊆ S := union_subset inter_subset_right inter_subset_right
    have sz := card_le_card sub
    rw [card_union_of_disjoint dis,s4] at sz
    change a i + a j ≤ 4 at sz
    have li := many i hi; have lj := many j hj
    have cover : N i ∪ N j = S := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dis,s4]; change 4 ≤ a i + a j; omega)
    have either := mem_union.mp (show s ∈ N i ∪ N j from cover ▸ hs)
    have mi : s ∈ N i ↔ G.Adj s i := by simp [N,hs,G.adj_comm i s]
    have mj : s ∈ N j ↔ G.Adj s j := by simp [N,hs,G.adj_comm j s]
    exact ⟨by omega,by omega,⟨fun si sj => disjoint_left.mp dis (mi.mpr si) (mj.mpr sj),
      fun nj => mi.mp (either.resolve_right fun h => nj (mj.mp h))⟩⟩
  let X := T.filter (G.Adj s)
  let Y := T \ X
  have xt : X ⊆ T := filter_subset _ _
  have yt : Y ⊆ T := sdiff_subset
  have xy : X ∪ Y = T := union_sdiff_of_subset xt
  have dxy : Disjoint X Y := disjoint_sdiff
  have nx (i) (h : i ∈ X) : G.Adj s i := (mem_filter.mp h).2
  have ny (i) (h : i ∈ Y) : ¬ G.Adj s i := fun e =>
    (mem_sdiff.mp h).2 (mem_filter.mpr ⟨yt h,e⟩)
  have cut := rect_partition G X Y dxy
    (rect_independent G X (fun i hi j hj e => (pair (xt hi) (xt hj) e).2.2.mp (nx i hi) (nx j hj)))
    (rect_independent G Y (fun i hi j hj e => ny i hi ((pair (yt hi) (yt hj) e).2.2.mpr (ny j hj))))
  rw [xy] at cut
  let cnt (U : Finset V) (n : ℕ) := (U.filter (fun y => a y=n)).card
  have capacity (U W : Finset V) (u : U ⊆ T) (w : W ⊆ T) : rect G U W ≤ 2 * cnt U 2 := by
    have row (i) (hi : i ∈ U) : ∑ j ∈ W, arc G i j ≤ if a i=2 then 2 else 0 := by
      by_cases e : a i=2
      · rw [if_pos e,arc_on]
        have b := card_union_of_disjoint (show Disjoint (G.neighborFinset i ∩ T) (N i) from dj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left,join] at b
        have c := cap i (tr (u hi))
        have h := card_le_card (inter_subset_inter (Subset.rfl : G.neighborFinset i ⊆ _) w)
        change _ = _ + a i at b
        omega
      · rw [if_neg e]
        exact (sum_eq_zero (fun j hj => by
          have no : ¬ G.Adj i j := fun ij => e (pair (u hi) (w hj) ij).1
          simp [arc,no])).le
    have h := sum_le_sum (s := U) row
    simpa only [rect,cnt,sum_boole,Nat.cast_id,sum_ite, sum_const_zero,add_zero,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm 2] using h
  have l := capacity X Y xt yt
  have r := capacity Y X yt xt
  rw [rect_symm G Y X] at r
  have c2 : cnt X 2 + cnt Y 2 = cnt T 2 := by
    dsimp [cnt]
    rw [← card_union_of_disjoint (dxy.mono (filter_subset _ _) (filter_subset _ _)),← filter_union,xy]
  have sumI (n : ℕ) : ∑ y ∈ T, (if a y=n then 1 else 0) = cnt T n := by simp [cnt]
  have d (y) (hy : y ∈ T) : a y + (if a y=2 then 1 else 0) = 3 + (if a y=4 then 1 else 0) := by
    have := many y hy; have := small y; split <;> split <;> omega
  have cost (y) (hy : y ∈ T) : k y + 2*(if a y=4 then 1 else 0) ≤ 3+(if a y=2 then 1 else 0) := by
    have := many y hy; have := small y
    have h := bound y
    change k y ≤ 4 ∧ k y ≤ 2*a y+1 ∧ k y+2*a y ≤ 9 at h
    split <;> split <;> omega
  have dsum := sum_congr rfl d
  have ksum := sum_le_sum (s := T) cost
  simp only [sum_add_distrib,← mul_sum,sumI,sum_const,Nat.nsmul_eq_mul,t6,ds] at dsum ksum
  have st : rect G S T = rect G S R := by
    rw [rect_symm G S T,← ds]
    exact sum_congr rfl (fun y _ => arc_on G y S)
  have total := rect_union_square G T S dj
  rw [join,edges,rect_independent G S ind,rect_symm G T S,st,cut] at total
  omega

/-- Against one independent attachment S, average over the ten residual
neighborhood cuts and both root colors. The total undoubled cost is at most
24. A vertex outside S sees, on average, 4|S|/(10-|S|) vertices of S. -/
private theorem attachment_average (ht : G.CliqueFree 3) (R : Finset V) (sz : R.card = 10)
    (δ : ℕ) (δ2 : δ ≤ 2) (core : δ=0 ∨ rect G R R=38)
    (cap : ∀ y ∈ R, (G.neighborFinset y ∩ R).card ≤ 4)
    (rows : ∀ S ⊆ R, S.card*4 ≤ rect G S R + δ) (x : V) :
    let P (y : V) := G.neighborFinset y ∩ R
    let Q (y : V) := R \ P y
    ∑ y ∈ R, (splitTerm G (P y) (Q y) false x + splitTerm G (P y) (Q y) true x) ≤ 24 := by
  classical
  intro P Q
  let S := G.neighborFinset x ∩ R
  let T := R \ S
  let a (y : V) := (G.neighborFinset y ∩ S).card
  let k (y : V) := splitTerm G (P y) (Q y) false x + splitTerm G (P y) (Q y) true x
  have sr : S ⊆ R := inter_subset_right
  have join : T ∪ S = R := sdiff_union_of_subset sr
  have dis : Disjoint T S := sdiff_disjoint
  have sizes := card_union_of_disjoint dis
  rw [join,sz] at sizes
  have apart (y) (hy : y ∈ S) : a y = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨yz,hz'⟩ := mem_inter.mp hz
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset x y).mp (mem_inter.mp hy).1,
      (G.mem_neighborFinset x z).mp (mem_inter.mp hz').1,(G.mem_neighborFinset y z).mp yz⟩)
  have whole : ∑ y ∈ R, a y = rect G S R := by
    rw [rect_symm G S R]
    exact sum_congr rfl (fun y _ => (arc_on G y S).symm)
  conv_lhs at whole => rw [← join,sum_union dis,sum_eq_zero apart,add_zero]
  have total := rows S sr
  rw [← whole] at total
  have costs (y : V) : k y ≤ S.card ∧ k y ≤ 2*a y+1 ∧ k y+2*a y ≤ 2*S.card+1 := by
    have part : P y ∪ Q y = R := union_sdiff_of_subset (inter_subset_right)
    have l : G.neighborFinset x ∩ P y = G.neighborFinset y ∩ S := by
      ext z; simp [S,P,and_left_comm]
    have sum := card_union_of_disjoint (show Disjoint (G.neighborFinset x ∩ P y) (G.neighborFinset x ∩ Q y)
      from (show Disjoint (P y) (Q y) from disjoint_sdiff).mono inter_subset_right inter_subset_right)
    rw [← inter_union_distrib_left,part] at sum
    change S.card = _ at sum
    simp only [k,splitTerm,Bool.false_eq_true,if_false,if_true,zero_add]
    rw [l] at sum ⊢
    change S.card = a y + _ at sum
    dsimp only [a] at *
    omega
  have inside : ∑ y ∈ S, k y ≤ S.card := by
    have h := sum_le_sum (s := S) (fun y hy => (show k y ≤ 1 by have := (costs y).2.1; rw [apart y hy] at this; omega))
    simpa using h
  change ∑ y ∈ R, k y ≤ 24
  rw [← join,sum_union dis]
  by_cases small : S.card ≤ 3
  · have h := sum_le_sum (s := T) (fun y _ => (costs y).1)
    simp only [sum_const,Nat.nsmul_eq_mul] at h
    generalize es : S.card = s at sizes inside small h
    interval_cases s <;> omega
  by_cases four : S.card = 4
  · rcases core with zero | he
    · have h := sum_le_sum (s := T) (fun y _ => (show k y + a y ≤ 6 by
        have b := costs y; rw [four] at b; omega))
      simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h
      omega
    · rw [← sum_union dis,join]
      have independent : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j := by
        intro i hi j hj ij
        exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset x i).mp (mem_inter.mp hi).1,
          (G.mem_neighborFinset x j).mp (mem_inter.mp hj).1,ij⟩)
      have floor : 14 ≤ rect G S R := by omega
      apply four_attachment_sum G ht R S sr four sz independent cap he floor k
      intro y
      have z := costs y
      rw [four] at z
      exact z
  have h := sum_le_sum (s := T) (fun y _ => (costs y).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,Nat.nsmul_eq_mul] at h
  have lim : S.card ≤ 10 := by omega
  generalize es : S.card = s at sizes inside h small four lim total
  interval_cases s <;> omega

private theorem regular_attachment (ht : G.CliqueFree 3) (R : Finset V) (sz : R.card = 10)
    (reg : ∀ y ∈ R, (G.neighborFinset y ∩ R).card = 4) (x : V) :
    let P (y : V) := G.neighborFinset y ∩ R
    let Q (y : V) := R \ P y
    ∑ y ∈ R, (splitTerm G (P y) (Q y) false x + splitTerm G (P y) (Q y) true x) ≤ 24 := by
  apply attachment_average G ht R sz 0 (by decide) (Or.inl rfl) (fun y hy => (reg y hy).le) _ x
  intro S sub
  have h := sum_congr (rfl : S=S) (fun y hy => (arc_on G y R).trans (reg y (sub hy)))
  simp [rect,h]

/-- If the ten vertices left outside a degree-eleven closed neighborhood
induce a four-regular graph, at most 17 undirected edges need be removed. -/
theorem degree_eleven_regular_residual (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    (∀ y, H.degree y = 4) → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H reg
  let U := G.neighborFinset v
  let P (y : V) := G.neighborFinset y ∩ R
  let Q (y : V) := R \ P y
  have sz : R.card = 10 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  have r (y) (hy : y ∈ R) : (P y).card = 4 := by
    calc
      _ = ∑ t ∈ R, arc G y t := (arc_on G y R).symm
      _ = ∑ t : R, arc G y t := (sum_coe_sort R _).symm
      _ = H.degree ⟨y,hy⟩ := arc_sum H ⟨y,hy⟩
      _ = _ := reg _
  have rows (S : Finset V) (sub : S ⊆ R) : rect G S R = S.card*4 := by
    unfold rect; simp_rw [arc_on]
    calc
      _ = ∑ _y ∈ S, 4 := sum_congr rfl fun y hy => r y (sub hy)
      _ = _ := by simp
  have core (y) (hy : y ∈ R) : rect G (P y) (P y) + rect G (Q y) (Q y) = 8 := by
    have split : P y ∪ Q y = R := union_sdiff_of_subset inter_subset_right
    have dis : Disjoint (P y) (Q y) := disjoint_sdiff
    have ind : rect G (P y) (P y) = 0 := rect_independent G _ (by
      intro a ha b hb ab
      exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset y a).mp (mem_inter.mp ha).1,
        (G.mem_neighborFinset y b).mp (mem_inter.mp hb).1,ab⟩))
    have decomp := rect_union_square G (P y) (Q y) dis
    have lin : rect G (P y) R = rect G (P y) (P y) + rect G (P y) (Q y) := by
      conv_lhs => rw [show R = P y ∪ Q y from split.symm]
      unfold rect; simp_rw [sum_union dis]; rw [sum_add_distrib]
    rw [rows _ inter_subset_right,r y hy,ind,zero_add] at lin
    rw [split,rows R (Subset.rfl),sz] at decomp
    omega
  let k (y x : V) := splitTerm G (P y) (Q y) false x + splitTerm G (P y) (Q y) true x
  by_contra! bad
  have floor (y) (hy : y ∈ R) : 28 ≤ ∑ x ∈ U, k y x := by
    have cost (b : Bool) : 14 ≤ ∑ x ∈ U, splitTerm G (P y) (Q y) b x := by
      obtain ⟨c,e⟩ := split_extension G ht v (P y) (Q y) (union_sdiff_of_subset inter_subset_right) disjoint_sdiff b
      rw [core y hy] at e
      have := bad c
      change loss G c = 8 + 2 * ∑ x ∈ U, splitTerm G (P y) (Q y) b x at e
      omega
    change 28 ≤ ∑ x ∈ U, (_ + _)
    rw [sum_add_distrib]
    exact Nat.add_le_add (cost false) (cost true)
  have lo := sum_le_sum (s := R) floor
  rw [sum_comm] at lo
  have hi := sum_le_sum (s := U) (fun x _ => regular_attachment G ht R sz r x)
  change ∑ x ∈ U, ∑ y ∈ R, k y x ≤ ∑ _x ∈ U, 24 at hi
  have cu : U.card = 11 := (G.card_neighborFinset_eq_degree v).trans dv
  simp only [sum_const,Nat.nsmul_eq_mul,sz,cu] at lo hi
  omega

/-- A counterexample with a 20-edge residual must have adjacent residual
vertices whose open neighborhoods cover at least nine residual vertices. -/
theorem degree_eleven_twenty_cover (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 20 → (∃ c, loss G c ≤ 34) ∨
      ∃ a b : R, H.Adj a b ∧ 9 ≤ H.degree a + H.degree b := by
  classical
  intro R H he
  by_cases pair : ∃ a b : R, H.Adj a b ∧ 9 ≤ H.degree a + H.degree b
  · exact Or.inr pair
  push Not at pair
  have sz : Fintype.card R = 10 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  exact Or.inl (degree_eleven_regular_residual G ht hn v dv (twenty_regular_of_no_pair H sz he.ge pair).2)

private theorem balanced_nine (p q : ℕ) (hs : p+q=9) (hp : 20 ≤ p*q) :
    (p=5 ∧ q=4) ∨ (p=4 ∧ q=5) := by
  have h : p ≤ 9 := by omega
  interval_cases p <;> simp_all <;> omega

private theorem almost_spanning_pair_split (ht : G.CliqueFree 3) (R : Finset V) {k : ℕ} (sz : R.card = k+1)
    (highPair : let H := G.comap (Subtype.val : R → V)
      ∃ a b : R, H.Adj a b ∧ k ≤ H.degree a + H.degree b) :
    (G.comap (Subtype.val : R → V)).Colorable 2 ∨
    ∃ (z : V) (P Q : Finset V), insert z (P ∪ Q) = R ∧ z ∉ P ∪ Q ∧ Disjoint P Q ∧
      (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) ∧ (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) ∧
      0 < (G.neighborFinset z ∩ P).card ∧ 0 < (G.neighborFinset z ∩ Q).card ∧
      P.card + Q.card = k ∧
      rect G R R = 2 * (rect G P Q + (G.neighborFinset z ∩ P).card + (G.neighborFinset z ∩ Q).card) := by
  classical
  obtain ⟨P,Q,sub,many,dis,pi,qi⟩ := cover_of_pair G R ht highPair
  by_cases full : P ∪ Q = R
  · exact Or.inl (cover_colorable G R P Q full pi qi)
  have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,full⟩)
  have sizeK : (P ∪ Q).card = k := by omega
  have diff : (R \ (P ∪ Q)).card = 1 := by rw [card_sdiff_of_subset sub,sz,sizeK]; omega
  obtain ⟨z,ez⟩ := card_eq_one.mp diff
  have hz : z ∈ R \ (P ∪ Q) := ez ▸ mem_singleton_self _
  have fresh := (mem_sdiff.mp hz).2
  have parts : insert z (P ∪ Q) = R := by
    have h := sdiff_union_of_subset sub
    rwa [ez,singleton_union] at h
  let A := G.neighborFinset z ∩ P
  let B := G.neighborFinset z ∩ Q
  have extend_empty (S : Finset V) (si : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
      (empty : (G.neighborFinset z ∩ S).card = 0) :
      ∀ x ∈ insert z S, ∀ y ∈ insert z S, ¬ G.Adj x y := by
    have no {x} (hx : x ∈ S) (h : G.Adj z x) : False := by
      have a : x ∈ G.neighborFinset z ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr h,hx⟩
      rw [card_eq_zero.mp empty] at a; exact notMem_empty _ a
    intro x hx y hy edge
    rcases mem_insert.mp hx with rfl | l <;> rcases mem_insert.mp hy with rfl | r
    · exact edge.ne rfl
    · exact no r edge
    · exact no l edge.symm
    · exact si x l y r edge
  by_cases a0 : A.card = 0
  · exact Or.inl (cover_colorable G R (insert z P) Q (by simpa using parts) (extend_empty P pi a0) qi)
  by_cases b0 : B.card = 0
  · exact Or.inl (cover_colorable G R (insert z Q) P (by simpa [union_comm Q P] using parts) (extend_empty Q qi b0) pi)
  have decomp := rect_union_square G {z} (P ∪ Q) (disjoint_singleton_left.mpr fresh)
  have row : rect G {z} (P ∪ Q) = A.card + B.card := by
    simp [rect,sum_union dis,arc_on,A,B]
  rw [singleton_union,parts,rect_partition G P Q dis (rect_independent G P pi) (rect_independent G Q qi),
      row,show rect G {z} {z} = 0 by simp [rect,arc]] at decomp
  have cardSum := card_union_of_disjoint dis
  rw [sizeK] at cardSum
  exact Or.inr ⟨z,P,Q,parts,fresh,dis,pi,qi,Nat.pos_of_ne_zero a0,Nat.pos_of_ne_zero b0,cardSum.symm,by change rect G R R = 2*(rect G P Q + A.card + B.card); omega⟩

/-- Every triangle-free graph of order 22 with a vertex of degree 11
whose ten-vertex residual has at least 20 edges has a cut losing at most 17 edges. -/
theorem degree_eleven_residual_ge_twenty (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    20 ≤ (G.comap (Subtype.val : R → V)).edgeFinset.card → ∃ c, loss G c ≤ 34 := by
  classical
  intro R he
  have sz : R.card = 10 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  let H := G.comap (Subtype.val : R → V)
  change 20 ≤ H.edgeFinset.card at he
  by_cases highPair : ∃ a b : R, H.Adj a b ∧ 9 ≤ H.degree a + H.degree b
  swap
  · push Not at highPair
    exact degree_eleven_regular_residual G ht hn v dv
      (twenty_regular_of_no_pair H (by simpa using sz) he highPair).2
  rcases almost_spanning_pair_split G ht R (k := 9) sz highPair with colorable |
    ⟨z,P,Q,parts,fresh,dis,pi,qi,a0,b0,cardSum,decomp⟩
  · obtain ⟨c,h⟩ := degree_eleven_bipartite_ge_twenty G ht hn v dv he colorable
    exact ⟨c,by omega⟩
  let A := G.neighborFinset z ∩ P
  let B := G.neighborFinset z ∩ Q
  change 0 < A.card at a0
  change 0 < B.card at b0
  change rect G R R = 2*(rect G P Q + A.card + B.card) at decomp
  have total : 40 ≤ rect G R R := by
    rw [induced_rect]; change 40 ≤ 2 * H.edgeFinset.card; omega
  have maxprod (p q : ℕ) (h : p+q=9) : p*q ≤ 20 := by
    have hp : p ≤ 9 := by omega
    interval_cases p <;> simp_all <;> omega
  have cap := maxprod P.card Q.card cardSum
  have cuts := count_holes G P Q
  have subH : A ×ˢ B ⊆ holes G P Q := attachment_holes G ht P Q z
  have small := card_le_card subH
  rw [card_product] at small
  have ab : A.card * B.card ≤ A.card + B.card := by omega
  have rev := count_holes G Q P
  rw [rect_symm G Q P,Nat.mul_comm Q.card P.card] at rev
  by_cases a1 : A.card = 1
  · apply single_defect_cut G ht v z (limit := 17) (by omega) P Q parts fresh dis pi qi a1
    change (holes G P Q).card ≤ B.card + 1
    omega
  by_cases b1 : B.card = 1
  · apply single_defect_cut G ht v z (limit := 17) (by omega) Q P (by simpa [union_comm Q P] using parts)
      (by simpa [union_comm Q P] using fresh) dis.symm qi pi b1
    change (holes G Q P).card ≤ A.card + 1
    omega
  have two (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a*b ≤ a+b) : a=2 ∧ b=2 := by
    have m := Nat.mul_le_mul_left a hb
    have n := Nat.mul_le_mul_right b ha
    have eq : a=b := by omega
    subst b
    have le : a*a ≤ a*2 := by omega
    have upper := Nat.le_of_mul_le_mul_left le (show 0 < a by omega)
    exact ⟨by omega,by omega⟩
  obtain ⟨a2,b2⟩ := two A.card B.card (by omega) (by omega) ab
  rw [a2,b2] at small decomp
  rcases balanced_nine P.card Q.card cardSum (by omega) with h | h
  · exact rectangle_defect_cut G ht v z dv P Q parts fresh dis pi qi a2
      (by change Q.card ≤ B.card+2; omega)
      (by change B.card*(P.card-2) ≤ 10; rw [b2,h.1]; decide)
      (by change (holes G P Q).card ≤ 2*B.card; omega)
  · exact rectangle_defect_cut G ht v z dv Q P (by simpa [union_comm Q P] using parts)
      (by simpa [union_comm Q P] using fresh) dis.symm qi pi b2
      (by change P.card ≤ A.card+2; omega)
      (by change A.card*(Q.card-2) ≤ 10; rw [a2,h.2]; decide)
      (by change (holes G Q P).card ≤ 2*A.card; omega)

theorem degree_eleven_all_21 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    (G.comap (Subtype.val : R → V)).edgeFinset.card = 21 → ∃ c, loss G c ≤ 34 := by
  intro R he
  exact degree_eleven_residual_ge_twenty G ht hn v dv ((by decide : 20 ≤ 21).trans he.ge)

/-- At order ten with nineteen edges, either an edge has degree sum at
least nine, or all degrees are at most four. In the latter case the sum
of the deficits below four is exactly two. -/
theorem nineteen_no_pair_degrees (hn : Fintype.card V = 10) (he : G.edgeFinset.card=19)
    (no : ∀ x y, G.Adj x y → G.degree x + G.degree y < 9) :
    (∀ x, G.degree x ≤ 4) ∧ (∑ x, (4-G.degree x)) = 2 := by
  classical
  have ds : (∑ x,G.degree x) = 38 := by rw [G.sum_degrees_eq_twice_card_edges,he]
  obtain ⟨point,up⟩ := edge_sum_moment G no
  rw [ds] at up
  let low := univ.filter (fun x => G.degree x ≤ 3)
  let moment := ∑ x, G.degree x * G.degree x
  change moment + moment ≤ 8*38 at up
  have inLow (x) : x ∈ low ↔ G.degree x ≤ 3 := by simp [low]
  let f (x : V) := 9*G.degree x + (if x ∈ low then 2 else 0)
  have tangent (x : V) : f x ≤ G.degree x * G.degree x + 20 := by
    simp only [f,inLow]
    have small := G.degree_lt_card_verts x
    rw [hn] at small
    generalize G.degree x = d at small ⊢
    interval_cases d <;> decide
  have sumF : ∑ x, f x = 9*38 + low.card*2 := by
    simp only [f,sum_add_distrib,← mul_sum,ds]
    congr 1
    rw [sum_ite_mem]; simp
  have sumR : (∑ x, (G.degree x * G.degree x + 20)) = moment + 200 := by
    simp [sum_add_distrib,moment,hn]
  have tot := sum_le_sum (s := (univ : Finset V)) (fun x _ => tangent x)
  rw [sumF,sumR] at tot
  have lc : low.card ≤ 5 := by omega
  have biglow (x) (h : 5 ≤ G.degree x) : G.neighborFinset x ⊆ low := by
    intro y hy
    apply (inLow y).mpr
    have := no x y ((G.mem_neighborFinset x y).mp hy)
    omega
  have upper (x : V) : G.degree x ≤ 5 := by
    by_contra! h
    have k := card_le_card (biglow x (by omega))
    rw [G.card_neighborFinset_eq_degree] at k
    omega
  have cap (v : V) : G.degree v ≤ 4 := by
    by_contra! high
    have k := card_le_card (biglow v high)
    rw [G.card_neighborFinset_eq_degree] at k
    have l5 : low.card = 5 := by omega
    have exactT := sharp_at tangent (by rw [sumF,sumR]; omega)
    have atLeast (x : V) : 3 ≤ G.degree x := by
      have e := exactT x
      simp only [f,inLow] at e
      have u := upper x
      generalize G.degree x = d at u e ⊢
      interval_cases d <;> first | decide | norm_num at e
    have exactP := sharp_at point (by
      rw [sum_add_distrib,sum_scores,← mul_sum,ds]
      change moment+moment = 8*38
      omega)
    have every {x y : V} (edge : G.Adj x y) : G.degree x + G.degree y = 8 := by
      have tight := exactP x
      rw [score_eq_sum] at tight
      let t (z : V) := if z ∈ G.neighborFinset x then G.degree x + G.degree z else 0
      let lim (z : V) := if z ∈ G.neighborFinset x then 8 else 0
      have le (z : V) : t z ≤ lim z := by
        by_cases h : z ∈ G.neighborFinset x
        · simpa only [t,lim,if_pos h] using Nat.le_of_lt_succ (no x z ((G.mem_neighborFinset x z).mp h))
        · simp only [t,lim,if_neg h,le_refl]
      have eq := sharp_at le (by
        simp only [t,lim,sum_ite_mem,univ_inter,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree]
        omega) y
      simpa only [t,lim,if_pos ((G.mem_neighborFinset x y).mpr edge)] using eq
    let mid := univ.filter (fun x => G.degree x = 4)
    have inm (x) : x ∈ mid ↔ G.degree x = 4 := by simp [mid]
    have dj : Disjoint low mid := disjoint_left.mpr fun x hx hy => by
      have := (inLow x).mp hx
      have := (inm x).mp hy
      omega
    have vout : v ∉ low ∪ mid := by
      simp only [mem_union,inLow,inm]; omega
    have proper : low ∪ mid ≠ univ := fun e => vout (e ▸ mem_univ v)
    have mcap := card_lt_card (ssubset_univ_iff.mpr proper)
    rw [card_union_of_disjoint dj,card_univ,hn,l5] at mcap
    have noMid (x : V) : G.degree x ≠ 4 := by
      intro e
      have sub : insert x (G.neighborFinset x) ⊆ mid := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact (inm _).mpr e
        · have z := every ((G.mem_neighborFinset x y).mp hy)
          exact (inm y).mpr (by omega)
      have size := card_le_card sub
      rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,e] at size
      omega
    have eqdeg (x : V) : G.degree x = if x ∈ low then 3 else 5 := by
      have := noMid x
      have := upper x
      have := atLeast x
      by_cases h : x ∈ low
      · rw [if_pos h]; have := (inLow x).mp h; omega
      · rw [if_neg h]; have l : ¬ G.degree x ≤ 3 := fun z => h ((inLow x).mpr z); omega
    have count := sum_congr (rfl : (univ : Finset V) = univ) (fun x _ => eqdeg x)
    rw [ds,sum_ite] at count
    simp only [sum_const,Nat.nsmul_eq_mul,filter_mem_eq_inter,univ_inter,
      filter_notMem_eq_sdiff,← compl_eq_univ_sdiff,card_compl,hn,l5] at count
    omega
  refine ⟨cap,?_⟩
  have e := sum_congr (rfl : (univ : Finset V) = univ) (fun x _ => Nat.sub_add_cancel (cap x))
  simp only [sum_add_distrib,ds,sum_const,Nat.nsmul_eq_mul,card_univ,hn] at e
  omega


/-- At nineteen residual edges, the degree-eleven case reduces to an
adjacent pair of residual degree sum at least nine. -/
theorem degree_eleven_nineteen_cover (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 19 → (∃ c, loss G c ≤ 34) ∨
      ∃ a b : R, H.Adj a b ∧ 9 ≤ H.degree a + H.degree b := by
  classical
  intro R H he
  by_cases pair : ∃ a b : R, H.Adj a b ∧ 9 ≤ H.degree a + H.degree b
  · exact Or.inr pair
  push Not at pair
  left
  have sz : R.card = 10 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  obtain ⟨hcap,hdef⟩ := nineteen_no_pair_degrees H (by simpa using sz) he pair
  let U := G.neighborFinset v
  let P (y : V) := G.neighborFinset y ∩ R
  let Q (y : V) := R \ P y
  let d (y : V) := (P y).card
  have deg (y : R) : d y = H.degree y := by
    calc
      _ = ∑ t ∈ R, arc G y t := (arc_on G y R).symm
      _ = ∑ t : R, arc G y t := (sum_coe_sort R _).symm
      _ = _ := arc_sum H y
  have cap (y) (hy : y ∈ R) : d y ≤ 4 := (deg ⟨y,hy⟩).trans_le (hcap _)
  have deficit : (∑ y ∈ R, (4-d y)) = 2 := by
    calc
      _ = ∑ y : R, (4 - d y) := (sum_coe_sort R _).symm
      _ = ∑ y : R, (4 - H.degree y) := sum_congr rfl (fun y _ => congrArg (fun n : ℕ => 4-n) (deg y))
      _ = 2 := hdef
  have core : rect G R R = 38 := by rw [induced_rect]; change 2*H.edgeFinset.card=38; omega
  have rows (S : Finset V) (sub : S ⊆ R) : S.card*4 ≤ rect G S R + 2 := by
    have f := sum_congr (rfl : S=S) (fun y hy => Nat.sub_add_cancel (cap y (sub hy)))
    have b := sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => Nat.zero_le (4-d y))
    rw [deficit] at b
    have e : ∑ y ∈ S, d y = rect G S R := sum_congr rfl fun y _ => (arc_on G y R).symm
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,e] at f
    omega
  let m (y : V) := rect G (P y) (P y) + rect G (Q y) (Q y)
  have balance (y : V) : m y + 2*rect G (P y) R = 38 := by
    have split : P y ∪ Q y = R := union_sdiff_of_subset inter_subset_right
    have dis : Disjoint (P y) (Q y) := disjoint_sdiff
    have ind : rect G (P y) (P y) = 0 := rect_independent G _ (by
      intro i hi j hj ij
      exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset y i).mp (mem_inter.mp hi).1,
        (G.mem_neighborFinset y j).mp (mem_inter.mp hj).1,ij⟩))
    have decomp := rect_union_square G (P y) (Q y) dis
    rw [split,core] at decomp
    have eq : rect G (P y) R = rect G (P y) (P y) + rect G (P y) (Q y) := by
      conv_lhs => rw [show R = P y ∪ Q y from split.symm]
      unfold rect; simp_rw [sum_union dis]; rw [sum_add_distrib]
    dsimp only [m]; omega
  have summ : (∑ y ∈ R, rect G (P y) R) = ∑ y ∈ R, d y * d y := by
    have row (y : V) : rect G (P y) R = ∑ t ∈ R, arc G y t * d t := by
      have eq : P y = R.filter (G.Adj y) := by ext t; simp [P,and_comm]
      unfold rect; simp_rw [arc_on]
      rw [eq,sum_filter]; apply sum_congr rfl; intro t _; simp [arc,ite_mul,d,P]
    simp_rw [row]; rw [sum_comm]
    apply sum_congr rfl; intro t _
    simp_rw [← sum_mul,arc_symm G _ t,arc_on]; rfl
  have lower (y) (hy : y ∈ R) : 7*d y ≤ d y*d y + 12 := by
    have k := cap y hy
    generalize d y=t at k ⊢; interval_cases t <;> decide
  have totalDeg : ∑ y ∈ R, d y = 38 := by
    rw [← core]; exact sum_congr rfl (fun y _ => (arc_on G y R).symm)
  have low := sum_le_sum (s := R) lower
  simp only [← mul_sum,totalDeg,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sz] at low
  have msum := sum_congr (rfl : R=R) (fun y _ => balance y)
  simp only [sum_add_distrib,← mul_sum,summ,sum_const,Nat.nsmul_eq_mul,sz] at msum
  let k (y x : V) := splitTerm G (P y) (Q y) false x + splitTerm G (P y) (Q y) true x
  by_contra! bad
  have floor (y : V) : 36 ≤ m y + ∑ x ∈ U, k y x := by
    have cost (b : Bool) : 36 ≤ m y + 2*∑ x ∈ U, splitTerm G (P y) (Q y) b x := by
      obtain ⟨c,e⟩ := split_extension G ht v (P y) (Q y) (union_sdiff_of_subset inter_subset_right) disjoint_sdiff b
      have := bad c
      have := loss_twice G c
      change loss G c = m y + 2 * ∑ x ∈ U, splitTerm G (P y) (Q y) b x at e
      omega
    have h := cost true; have f := cost false
    change 36 ≤ m y + ∑ x ∈ U, (_+_)
    rw [sum_add_distrib]; omega
  have lo := sum_le_sum (s := R) (fun y _ => floor y)
  rw [sum_add_distrib,sum_comm (s := R) (t := U)] at lo
  have hi := sum_le_sum (s := U) (fun x _ => attachment_average G ht R sz 2 (by decide) (Or.inr core) cap rows x)
  change ∑ x ∈ U, ∑ y ∈ R, k y x ≤ ∑ _x ∈ U, 24 at hi
  have cu : U.card = 11 := (G.card_neighborFinset_eq_degree v).trans dv
  simp only [sum_const,Nat.nsmul_eq_mul,sz,cu] at lo hi
  omega

/-- Two possible shapes left by the nineteen-edge argument. The vertex z
is outside independent parts of sizes four and five. Its two neighborhoods
force a rectangle of missing cross pairs. Either the rectangle has one row
and its two further missing pairs lie together in another row, or it is two-by-two with one further pair. -/
def NineteenResidualPatterns (R : Finset V) : Prop :=
  ∃ (z : V) (P Q : Finset V), insert z (P ∪ Q) = R ∧ z ∉ P ∪ Q ∧ Disjoint P Q ∧
    (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) ∧ (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) ∧
    ((P.card = 4 ∧ Q.card = 5) ∨ (P.card = 5 ∧ Q.card = 4)) ∧
    let A := G.neighborFinset z ∩ P
    let B := G.neighborFinset z ∩ Q
    let missing := ((P ×ˢ Q).filter (fun pq => ¬ G.Adj pq.1 pq.2)) \ (A ×ˢ B)
    (A.card = 1 ∧ 2 ≤ B.card ∧ ∃ p ∈ P, p ∉ A ∧ ∃ S : Finset V, S.card = 2 ∧ missing = {p} ×ˢ S) ∨
      (A.card = 2 ∧ B.card = 2 ∧ missing.card = 1)

private theorem ordered_nineteen_split (ht : G.CliqueFree 3) (v z : V) (dv : G.degree v = 11)
    (P Q : Finset V) (parts : insert z (P ∪ Q) = (G.neighborFinset v)ᶜ.erase v)
    (fresh : z ∉ P ∪ Q) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (size : P.card + Q.card = 9) (pos : 0 < (G.neighborFinset z ∩ P).card)
    (order : (G.neighborFinset z ∩ P).card ≤ (G.neighborFinset z ∩ Q).card)
    (edges : rect G P Q + (G.neighborFinset z ∩ P).card + (G.neighborFinset z ∩ Q).card = 19) :
    (∃ c, loss G c ≤ 34) ∨ NineteenResidualPatterns G ((G.neighborFinset v)ᶜ.erase v) := by
  classical
  let A := G.neighborFinset z ∩ P
  let B := G.neighborFinset z ∩ Q
  change 0 < A.card at pos
  change A.card ≤ B.card at order
  change rect G P Q + A.card + B.card = 19 at edges
  have count := count_holes G P Q
  have sub : A ×ˢ B ⊆ holes G P Q := attachment_holes G ht P Q z
  have area := card_le_card sub
  rw [card_product] at area
  have sizes : P.card*Q.card ≤ 18 ∨ (P.card=4 ∧ Q.card=5) ∨ (P.card=5 ∧ Q.card=4) := by
    generalize pEq : P.card = p at size ⊢
    have h : p ≤ 9 := by omega
    interval_cases p <;> simp_all <;> omega
  rcases sizes with small | balanced
  · have one : A.card = 1 := by
      by_contra! other
      have a : 2 ≤ A.card := by omega
      have b : 2 ≤ B.card := by omega
      have t := Nat.mul_le_mul_left A.card b
      have u := Nat.mul_le_mul_right B.card a
      omega
    left
    apply single_defect_cut G ht v z (limit := 17) (by omega) P Q parts fresh dis pi qi one
    change (holes G P Q).card ≤ B.card+1
    omega
  have prod : P.card*Q.card=20 := by rcases balanced with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q]
  have pc : P.card ≤ 5 := by rcases balanced with h | h <;> omega
  have qc : Q.card ≤ 5 := by rcases balanced with h | h <;> omega
  have rest : ((holes G P Q) \ (A ×ˢ B)).card = (holes G P Q).card - A.card*B.card := by
    rw [card_sdiff_of_subset sub,card_product]
  have pattern (cases :
      (A.card=1 ∧ 2≤B.card ∧ ∃ p ∈ P, p ∉ A ∧ ∃ S : Finset V, S.card=2 ∧ ((holes G P Q) \ (A ×ˢ B)) = {p} ×ˢ S) ∨
      (A.card=2 ∧ B.card=2 ∧ ((holes G P Q) \ (A ×ˢ B)).card=1)) :
      NineteenResidualPatterns G ((G.neighborFinset v)ᶜ.erase v) :=
    ⟨z,P,Q,parts,fresh,dis,pi,qi,balanced,cases⟩
  by_cases one : A.card=1
  · rw [one,one_mul] at rest
    let F := (holes G P Q) \ (A ×ˢ B)
    have two : F.card = 2 := by change ((holes G P Q) \ (A ×ˢ B)).card = 2; omega
    by_cases rows : ∀ p ∈ P, p ∉ A → ∀ S : Finset V, {p} ×ˢ S ⊆ F → S.card ≤ 1
    · exact Or.inl (single_defect_rows G ht v z (limit := 17) (by omega) P Q parts fresh dis pi qi one rows)
    push Not at rows
    obtain ⟨p,hp,pa,S,subS,many⟩ := rows
    have cap := card_le_card subS
    rw [card_product,card_singleton,one_mul,two] at cap
    have s2 : S.card=2 := by omega
    have block : F = {p} ×ˢ S :=
      (eq_of_subset_of_card_le subS (by rw [two,card_product,card_singleton,one_mul,s2])).symm
    by_cases b1 : B.card=1
    · left
      apply single_defect_rows G ht v z (limit := 17) (by omega) Q P (by simpa [union_comm Q P] using parts)
        (by simpa [union_comm Q P] using fresh) dis.symm qi pi b1
      intro q hq qb T strip
      have only : T ⊆ {p} := by
        intro t ht'
        have pair := strip (show (q,t) ∈ {q} ×ˢ T from mem_product.mpr ⟨mem_singleton_self _,ht'⟩)
        have hole := mem_filter.mp (mem_sdiff.mp pair).1
        have swapped : (t,q) ∈ F := by
          apply mem_sdiff.mpr
          refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hole.1).2,hq⟩,?_⟩,?_⟩
          · exact fun edge => hole.2 edge.symm
          · exact fun ab => qb (mem_product.mp ab).2
        rw [block] at swapped
        exact (mem_product.mp swapped).1
      simpa using card_le_card only
    exact Or.inr (pattern (Or.inl ⟨one,by omega,p,hp,pa,S,s2,block⟩))
  have a2 : A.card=2 := by
    by_contra! other
    have a : 3 ≤ A.card := by omega
    have b : 3 ≤ B.card := by omega
    have u := Nat.mul_le_mul_right B.card a
    have t := Nat.mul_le_mul_left A.card b
    omega
  rw [a2] at area rest
  by_cases b2 : B.card=2
  · rw [b2] at rest
    exact Or.inr (pattern (Or.inr ⟨a2,b2,by omega⟩))
  have b3 : B.card=3 := by omega
  left
  apply rectangle_defect_cut G ht v z dv P Q parts fresh dis pi qi a2
  · change Q.card ≤ B.card+2; omega
  · change B.card*(P.card-2) ≤ 10; rw [b3]; omega
  · change (holes G P Q).card ≤ 2*B.card; omega

/-- With nineteen edges outside a degree-eleven closed neighborhood,
a failure of the 17-edge bound requires one of two explicit four-by-five patterns. -/
theorem degree_eleven_nineteen_patterns (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    (G.comap (Subtype.val : R → V)).edgeFinset.card = 19 →
      (∃ c, loss G c ≤ 34) ∨ NineteenResidualPatterns G R := by
  classical
  intro R he
  rcases degree_eleven_nineteen_cover G ht hn v dv he with cut | pair
  · exact Or.inl cut
  have sz : R.card = 10 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  rcases almost_spanning_pair_split G ht R (k := 9) sz pair with bip |
    ⟨z,P,Q,parts,fresh,dis,pi,qi,a0,b0,size,count⟩
  · obtain ⟨c,h⟩ := degree_eleven_bipartite_ge_nineteen G ht hn v dv he.ge bip
    exact Or.inl ⟨c,by omega⟩
  rw [induced_rect,he] at count
  rcases le_total (G.neighborFinset z ∩ P).card (G.neighborFinset z ∩ Q).card with order | order
  · exact ordered_nineteen_split G ht v z dv P Q parts fresh dis pi qi size a0 order (by omega)
  · have rev := rect_symm G Q P
    exact ordered_nineteen_split G ht v z dv Q P (by simpa [union_comm Q P] using parts)
      (by simpa [union_comm Q P] using fresh) dis.symm qi pi (by omega) b0 order (by omega)

/-- Compare the cuts isolating two complete rows and the whole column side.
An attachment meeting the two rows cannot meet any column. An attachment
meeting three columns can meet only rows in the neighborhood of z, since
the one remaining incomplete row misses at most two columns. -/
private theorem complete_rows_cut (ht : G.CliqueFree 3) (v z : V) (dv : G.degree v = 11)
    (P Q : Finset V) (parts : insert z (P ∪ Q) = (G.neighborFinset v)ᶜ.erase v)
    (fresh : z ∉ P ∪ Q) (dis : Disjoint P Q)
    (pi : ∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j) (qi : ∀ i ∈ Q, ∀ j ∈ Q, ¬ G.Adj i j)
    (edges : rect G ((G.neighborFinset v)ᶜ.erase v) ((G.neighborFinset v)ᶜ.erase v) = 38)
    (u : V) (D : Finset V) (d2 : D.card ≤ 2)
    (cover : ∀ i ∈ P, ∀ j ∈ Q, ¬ G.Adj i j →
      (i ∈ G.neighborFinset z ∩ P ∧ j ∈ G.neighborFinset z ∩ Q) ∨ (i = u ∧ j ∈ D))
    (rows : (G.neighborFinset z ∩ P).card + 3 ≤ P.card) (cols : 4 ≤ Q.card)
    (core : (G.neighborFinset z ∩ P).card ≤ 2)
    (thin : (G.neighborFinset z ∩ P).card ≤ 1 ∨ (G.neighborFinset z ∩ Q).card ≤ 2) :
    ∃ c, loss G c ≤ 34 := by
  classical
  let R := (G.neighborFinset v)ᶜ.erase v
  let A := G.neighborFinset z ∩ P
  let B := G.neighborFinset z ∩ Q
  change A.card+3 ≤ P.card at rows
  change A.card ≤ 2 at core
  change A.card ≤ 1 ∨ B.card ≤ 2 at thin
  change rect G R R = 38 at edges
  change insert z (P ∪ Q) = R at parts
  have enough : 2 ≤ (P \ insert u A).card := by
    have := le_card_sdiff (insert u A) P
    have := card_insert_le u A
    omega
  obtain ⟨S,subS,s2⟩ := exists_subset_card_eq enough
  have sp : S ⊆ P := subS.trans sdiff_subset
  have complete (i) (hi : i ∈ S) (j) (hj : j ∈ Q) : G.Adj i j := by
    by_contra absent
    have out := (mem_sdiff.mp (subS hi)).2
    rcases cover i (sp hi) j hj absent with h | h
    · exact out (mem_insert_of_mem h.1)
    · exact out (mem_insert.mpr (Or.inl h.1))
  let T := R \ S
  have pr : P ⊆ R := by rw [← parts]; exact (subset_union_left (s₂ := Q)).trans (subset_insert _ _)
  have qt : Q ⊆ T := by
    intro j hj
    exact mem_sdiff.mpr ⟨parts ▸ mem_insert_of_mem (mem_union_right _ hj),
      fun js => disjoint_left.mp dis (sp js) hj⟩
  have unionST : S ∪ T = R := union_sdiff_of_subset (sp.trans pr)
  have rowCross (i) (hi : i ∈ S) : Q.card ≤ ∑ j ∈ T, arc G i j := by
    rw [arc_on]
    apply card_le_card
    intro j hj
    exact mem_inter.mpr ⟨(G.mem_neighborFinset i j).mpr (complete i hi j hj),qt hj⟩
  have cross := sum_le_sum (s := S) rowCross
  simp only [sum_const,Nat.nsmul_eq_mul,s2] at cross
  change 2*Q.card ≤ rect G S T at cross
  have first := rect_union_square G S T (show Disjoint S T from disjoint_sdiff)
  rw [unionST,edges] at first
  have zp : z ∉ P := fun h => fresh (mem_union_left _ h)
  have zq : z ∉ Q := fun h => fresh (mem_union_right _ h)
  have unionQ : Q ∪ insert z P = R := by rwa [union_insert,union_comm Q P]
  have disQ : Disjoint Q (insert z P) := (disjoint_insert_left.mpr ⟨zq,dis⟩).symm
  have second := rect_union_square G {z} P (disjoint_singleton_left.mpr zp)
  have row : rect G {z} P = A.card := by simp [rect,arc_on,A]
  rw [singleton_union,rect_independent G P pi,row,show rect G {z} {z} = 0 by simp [rect,arc]] at second
  have point (x : V) : splitTerm G S T true x + splitTerm G Q (insert z P) true x ≤ 2 := by
    let N := G.neighborFinset x
    let C := N ∩ Q
    let J := N ∩ P
    have firstLe : (N ∩ S).card ≤ 2 := (card_le_card inter_subset_right).trans s2.le
    simp only [splitTerm,if_true,zero_add]
    change min (N ∩ S).card (1+(N ∩ T).card) + min C.card (1+(N ∩ insert z P).card) ≤ 2
    by_cases none : (N ∩ S).card = 0
    swap
    · obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero none)
      have zero : C.card=0 := by
        apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset x i).mp (mem_inter.mp hi).1,
          (G.mem_neighborFinset x j).mp (mem_inter.mp hj).1,complete i (mem_inter.mp hi).2 j (mem_inter.mp hj).2⟩)
      omega
    by_cases few : C.card ≤ 2
    · omega
    have absent (i) (hi : i ∈ J) (j) (hj : j ∈ C) : ¬ G.Adj i j :=
      fun ij => ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset x i).mp (mem_inter.mp hi).1,
        (G.mem_neighborFinset x j).mp (mem_inter.mp hj).1,ij⟩)
    have onlyA : J ⊆ A := by
      intro i hi
      by_contra outside
      have sub : C ⊆ D := by
        intro j hj
        exact ((cover i (mem_inter.mp hi).2 j (mem_inter.mp hj).2 (absent i hi j hj)).resolve_left
          (fun h => outside h.1)).2
      exact few ((card_le_card sub).trans d2)
    by_cases xz : z ∈ N
    · have sub : N ∩ insert z P ⊆ {z} := by
        intro i hi
        obtain ⟨xi,side⟩ := mem_inter.mp hi
        rcases mem_insert.mp side with eq | ip
        · exact mem_singleton.mpr eq
        have zi := (mem_inter.mp (onlyA (mem_inter.mpr ⟨xi,ip⟩))).1
        exact False.elim (ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset x z).mp xz,
          (G.mem_neighborFinset x i).mp xi,(G.mem_neighborFinset z i).mp zi⟩))
      have small : (N ∩ insert z P).card ≤ 1 := by simpa using card_le_card sub
      omega
    · have eq : N ∩ insert z P = J := by ext i; simp [J]; grind
      rw [eq]
      rcases thin with a1 | b2
      · have small := (card_le_card onlyA).trans a1
        omega
      · have outside : ¬ C ⊆ B := fun sub => few ((card_le_card sub).trans b2)
        obtain ⟨j,hj,jb⟩ := not_subset.mp outside
        have sub : J ⊆ {u} := by
          intro i hi
          exact mem_singleton.mpr (((cover i (mem_inter.mp hi).2 j (mem_inter.mp hj).2 (absent i hi j hj)).resolve_left
            (fun h => jb h.2)).1)
        have small : J.card ≤ 1 := by simpa using card_le_card sub
        omega
  obtain ⟨c₁,h₁⟩ := split_extension G ht v S T unionST disjoint_sdiff true
  obtain ⟨c₂,h₂⟩ := split_extension G ht v Q (insert z P) unionQ disQ true
  rw [rect_independent G Q qi] at h₂
  have bound := sum_le_sum (s := G.neighborFinset v) (fun x _ => point x)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,dv] at bound
  by_contra! bad
  have := bad c₁
  have := bad c₂
  have := loss_twice G c₁
  have := loss_twice G c₂
  omega

/-- Every nineteen-edge residual outside a degree-eleven closed neighborhood
of a triangle-free graph of order 22 admits the required 17-edge deletion. -/
theorem degree_eleven_all_nineteen (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    (G.comap (Subtype.val : R → V)).edgeFinset.card = 19 → ∃ c, loss G c ≤ 34 := by
  classical
  intro R he
  rcases degree_eleven_nineteen_patterns G ht hn v dv he with cut | patterns
  · exact cut
  obtain ⟨z,P,Q,parts,fresh,dis,pi,qi,sizes,shape⟩ := patterns
  let A := G.neighborFinset z ∩ P
  let B := G.neighborFinset z ∩ Q
  let F := (holes G P Q) \ (A ×ˢ B)
  have core : rect G R R = 38 := by rw [induced_rect,he]
  have missing (i) (ip : i ∈ P) (j) (jq : j ∈ Q) (no : ¬ G.Adj i j) :
      (i ∈ A ∧ j ∈ B) ∨ (i,j) ∈ F := by
    by_cases ab : (i,j) ∈ A ×ˢ B
    · exact Or.inl (mem_product.mp ab)
    · exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ip,jq⟩,no⟩,ab⟩)
  rcases shape with ⟨a1,_,u,_,_,D,d2,f⟩ | ⟨a2,b2,f⟩
  · change A.card=1 at a1
    change F={u} ×ˢ D at f
    apply complete_rows_cut G ht v z dv P Q parts fresh dis pi qi core u D d2.le
    · intro i ip j jq no
      rcases missing i ip j jq no with h | h
      · exact Or.inl h
      · rw [f] at h
        exact Or.inr ⟨mem_singleton.mp (mem_product.mp h).1,(mem_product.mp h).2⟩
    · change A.card+3 ≤ P.card; rcases sizes with h | h <;> omega
    · rcases sizes with h | h <;> omega
    · exact a1.le.trans (by decide)
    · exact Or.inl a1.le
  · change A.card=2 at a2
    change B.card=2 at b2
    change F.card=1 at f
    obtain ⟨⟨u,w⟩,fw⟩ := card_eq_one.mp f
    have data (i) (ip : i ∈ P) (j) (jq : j ∈ Q) (no : ¬ G.Adj i j) :
        (i ∈ A ∧ j ∈ B) ∨ (i=u ∧ j=w) := by
      rcases missing i ip j jq no with h | h
      · exact Or.inl h
      · rw [fw] at h
        exact Or.inr (Prod.mk.inj (mem_singleton.mp h))
    rcases sizes with ⟨p4,q5⟩ | ⟨p5,q4⟩
    · apply complete_rows_cut G ht v z dv Q P (by simpa [union_comm Q P] using parts)
        (by simpa [union_comm Q P] using fresh) dis.symm qi pi core w {u} (by simp)
      · intro j jq i ip absent
        rcases data i ip j jq (fun ij => absent ij.symm) with h | h
        · exact Or.inl ⟨h.2,h.1⟩
        · exact Or.inr ⟨h.2,mem_singleton.mpr h.1⟩
      · change B.card+3 ≤ Q.card; omega
      · exact p4.ge
      · exact b2.le
      · exact Or.inr a2.le
    · apply complete_rows_cut G ht v z dv P Q parts fresh dis pi qi core u {w} (by simp)
      · intro i ip j jq no
        rcases data i ip j jq no with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1,mem_singleton.mpr h.2⟩
      · change A.card+3 ≤ P.card; omega
      · exact q4.ge
      · exact a2.le
      · exact Or.inr b2.le

/-- Among ten-vertex residuals of a degree-eleven vertex, only the
eighteen-edge count remains outside the established cut bound. -/
theorem degree_eleven_except_eighteen (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    (G.comap (Subtype.val : R → V)).edgeFinset.card ≠ 18 → ∃ c, loss G c ≤ 34 := by
  intro R ne
  let m := (G.comap (Subtype.val : R → V)).edgeFinset.card
  change m ≠ 18 at ne
  by_cases small : m ≤ 17
  · exact degree_eleven_residual G ht hn v dv (Or.inl small)
  by_cases nineteen : m=19
  · exact degree_eleven_all_nineteen G ht hn v dv nineteen
  exact degree_eleven_residual_ge_twenty G ht hn v dv (show 20 ≤ m by omega)

/-- At eighteen residual edges, moving an independent residual set and
optimizing the colors of the root neighbors must pay for every residual edge
cut by the move, unless the required global coloring already exists. -/
private theorem independent_move_cost (ht : G.CliqueFree 3) (v : V)
    (bad : ∀ c, 34 < loss G c) (S : Finset V) :
    let U := G.neighborFinset v
    let R := Uᶜ.erase v
    rect G R R = 36 → S ⊆ R → (∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) →
      rect G S R ≤ ∑ x ∈ U, splitTerm G S (R \ S) true x := by
  classical
  intro U R edges sub ind
  let T := R \ S
  have parts : S ∪ T = R := union_sdiff_of_subset sub
  have dis : Disjoint S T := disjoint_sdiff
  have zero := rect_independent G S ind
  have across : rect G S R = rect G S S + rect G S T := by
    conv_lhs => rw [← parts]
    unfold rect; simp_rw [sum_union dis]; rw [sum_add_distrib]
  have total := rect_union_square G S T dis
  rw [parts,edges] at total
  obtain ⟨f,h⟩ := split_extension G ht v S T parts dis true
  change loss G f = rect G S S + rect G T T + 2*∑ x ∈ U, splitTerm G S T true x at h
  have := bad f
  have := loss_twice G f
  change rect G S R ≤ ∑ x ∈ U, splitTerm G S T true x
  omega

/-- Root neighbors with the same attachment can all switch color together. -/
private theorem repeated_attachment (ht : G.CliqueFree 3) (v : V)
    (bad : ∀ f, 34 < loss G f) (S K : Finset V) :
    let U := G.neighborFinset v
    let R := Uᶜ.erase v
    rect G R R = 36 → S ⊆ R → (∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) → K ⊆ U →
    (∀ x ∈ K, G.neighborFinset x ∩ R = S) →
    (∀ y ∈ S, (G.neighborFinset y ∩ R).card ≤ (G.neighborFinset y ∩ U).card) →
    K.card * (S.card-1) ≤ ∑ y ∈ S, ((G.neighborFinset y ∩ U).card - (G.neighborFinset y ∩ R).card) := by
  classical
  intro U R edges sub ind inside same le
  let T := R \ S
  let term (x : V) := splitTerm G S T true x
  let pay (x : V) := if x ∈ K then S.card-1 else 0
  have opt := independent_move_cost G ht v bad S edges sub ind
  change rect G S R ≤ ∑ x ∈ U, term x at opt
  have point (x : V) : term x + pay x ≤ (G.neighborFinset x ∩ S).card := by
    have cap : term x ≤ (G.neighborFinset x ∩ S).card := by simp [term,splitTerm]
    by_cases hx : x ∈ K
    · have full := same x hx
      have orig : S ⊆ G.neighborFinset x := full ▸ inter_subset_left
      have eq := inter_eq_right.mpr orig
      have empty : G.neighborFinset x ∩ T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro y hy
        obtain ⟨xy,ys⟩ := mem_inter.mp hy
        exact (mem_sdiff.mp ys).2 (full ▸ mem_inter.mpr ⟨xy,(mem_sdiff.mp ys).1⟩)
      have one : term x ≤ 1 := by simp [term,splitTerm,empty]
      simp only [pay,if_pos hx,eq] at cap ⊢
      omega
    · simpa [pay,hx] using cap
  have charge : ∑ x ∈ U, pay x = K.card*(S.card-1) := by
    change (∑ x ∈ U, if x ∈ K then S.card-1 else 0) = _
    rw [← sum_filter]
    have e : U.filter (· ∈ K) = K := by ext x; simp; exact fun h => inside h
    simp [e]
  have total := sum_le_sum (s := U) (fun x _ => point x)
  rw [sum_add_distrib,charge] at total
  have csum : (∑ x ∈ U, (G.neighborFinset x ∩ S).card) = rect G S U :=
    (sum_congr rfl (fun x (_ : x ∈ U) => (arc_on G x S).symm)).trans (rect_symm G U S)
  rw [csum] at total
  have shift := sum_congr (rfl : S=S) (fun y hy => Nat.sub_add_cancel (le y hy))
  rw [sum_add_distrib] at shift
  have drow (L : Finset V) : (∑ y ∈ S, (G.neighborFinset y ∩ L).card) = rect G S L :=
    sum_congr rfl fun y _ => (arc_on G y L).symm
  rw [drow,drow] at shift
  omega

private theorem count_weighted_neighbors (U R : Finset V) (w : V → ℕ) :
    (∑ x ∈ U, ∑ y ∈ G.neighborFinset x ∩ R, w y) =
      ∑ y ∈ R, (G.neighborFinset y ∩ U).card * w y := by
  classical
  have row (x : V) : ∑ y ∈ G.neighborFinset x ∩ R, w y = ∑ y ∈ R, arc G x y * w y := by
    rw [show G.neighborFinset x ∩ R = R.filter (G.Adj x) by ext y; simp [and_comm],sum_filter]
    apply sum_congr rfl; intro y _; simp [arc,ite_mul]
  simp_rw [row]; rw [sum_comm]
  apply sum_congr rfl; intro y _
  simp_rw [← sum_mul,arc_symm G _ y,arc_on]

private theorem root_edge_count (ht : G.CliqueFree 3) (v : V) :
    let U := G.neighborFinset v
    let R := Uᶜ.erase v
    2*G.edgeFinset.card = rect G R R + 2*G.degree v + 2*rect G R U := by
  classical
  intro U R
  have vr : v ∉ R := notMem_erase _ _
  have cover : insert v R = Uᶜ := insert_erase (by simp [U])
  have z := rect_independent G U (fun i hi j hj ij =>
    ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v i).mp hi,(G.mem_neighborFinset v j).mp hj,ij⟩))
  have no : G.neighborFinset v ∩ R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy; exact (mem_compl.mp (mem_erase.mp (mem_inter.mp hy).2).2) (mem_inter.mp hy).1
  have noCross : rect G {v} R = 0 := by simp [rect,arc_on,no]
  have inside := rect_union_square G {v} R (disjoint_singleton_left.mpr vr)
  rw [singleton_union,cover,noCross,show rect G {v} {v} = 0 by simp [rect,arc]] at inside
  have cross : rect G Uᶜ U = G.degree v + rect G R U := by
    conv_lhs => rw [← cover]
    simp [rect,sum_insert vr,arc_on,U]
  have all := rect_union_square G U Uᶜ disjoint_compl_right
  have count : rect G univ univ = 2*G.edgeFinset.card := by
    unfold rect; simp_rw [arc_sum]; exact G.sum_degrees_eq_twice_card_edges
  rw [union_compl,count,z,rect_symm G U Uᶜ,cross] at all
  omega

/-- A counterexample with an eighteen-edge residual must support each
residual degree d by at least d edges to the eleven root neighbors. If c
counts these latter edges at each vertex, switching a root neighbor and
its whole residual neighborhood gives the weighted inequality below. -/
theorem degree_eleven_eighteen_switches (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let U := G.neighborFinset v
    let R := Uᶜ.erase v
    let d (y : V) := (G.neighborFinset y ∩ R).card
    let c (y : V) := (G.neighborFinset y ∩ U).card
    (G.comap (Subtype.val : R → V)).edgeFinset.card = 18 →
    (∃ f, loss G f ≤ 34) ∨
      ((∀ y ∈ R, d y ≤ c y ∧ d y ≤ 5) ∧
      (∑ y ∈ R, c y) ≤ 11 + ∑ y ∈ R, c y * (c y - d y) ∧
      41 ≤ ∑ y ∈ R, c y ∧ 70 ≤ G.edgeFinset.card) := by
  classical
  intro U R d c he
  by_cases good : ∃ f, loss G f ≤ 34
  · exact Or.inl good
  push Not at good
  right
  have edges : rect G R R = 36 := by rw [induced_rect,he]
  have high (y : V) : G.degree y ≤ 11 := by
    by_contra! big
    obtain ⟨f,h⟩ := high_degree_22 G ht hn y big
    exact (good f).not_ge h
  have budget (y : V) : c y + d y ≤ 11 := by
    let N := G.neighborFinset y
    have dis : Disjoint U R := disjoint_compl_right.mono_right (erase_subset _ _)
    have h := card_union_of_disjoint (dis.mono (show N ∩ U ⊆ U from inter_subset_right)
      (show N ∩ R ⊆ R from inter_subset_right))
    have k : (N ∩ U ∪ N ∩ R).card ≤ G.degree y :=
      (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (G.card_neighborFinset_eq_degree y).le
    have limit := high y
    change (N ∩ U).card + (N ∩ R).card ≤ 11
    omega
  have counts (S : Finset V) : (∑ x ∈ U, (G.neighborFinset x ∩ S).card) = ∑ y ∈ S, c y := by
    calc
      _ = rect G U S := sum_congr rfl fun x _ => (arc_on G x S).symm
      _ = rect G S U := rect_symm G U S
      _ = _ := sum_congr rfl fun y _ => arc_on G y U
  have le (y : V) (hy : y ∈ R) : d y ≤ c y := by
    have h := independent_move_cost G ht v good {y} edges (singleton_subset_iff.mpr hy)
      (by intro i hi j hj; simp only [mem_singleton] at hi hj; subst i; subst j; simp)
    have row (x : V) : splitTerm G {y} (R \ {y}) true x ≤ (G.neighborFinset x ∩ {y}).card := by simp [splitTerm]
    have k := sum_le_sum (s := U) (fun x _ => row x)
    rw [counts] at k
    simpa [rect,arc_on,d] using h.trans k
  let w (y : V) := c y - d y
  have balance (y : V) (hy : y ∈ R) : w y + d y = c y := Nat.sub_add_cancel (le y hy)
  have wn (x : V) (hx : x ∈ U) : (G.neighborFinset x ∩ R).card ≤
      1 + ∑ y ∈ G.neighborFinset x ∩ R, w y := by
    let S := G.neighborFinset x ∩ R
    have sub : S ⊆ R := inter_subset_right
    have h := repeated_attachment G ht v good S {x} edges sub (fun i hi j hj ij =>
      ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset x i).mp (mem_inter.mp hi).1,
        (G.mem_neighborFinset x j).mp (mem_inter.mp hj).1,ij⟩)) (singleton_subset_iff.mpr hx)
      (fun t h => by rw [mem_singleton.mp h]) (fun y hy => le y (sub hy))
    change ({x} : Finset V).card * (S.card-1) ≤ ∑ y ∈ S, w y at h
    simp only [card_singleton,one_mul] at h
    change S.card ≤ 1 + ∑ y ∈ S, w y
    omega
  have total := sum_le_sum (s := U) wn
  rw [counts,sum_add_distrib,count_weighted_neighbors] at total
  have size : U.card = 11 := (G.card_neighborFinset_eq_degree v).trans dv
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,size] at total
  change (∑ y ∈ R, c y) ≤ 11 + ∑ y ∈ R, c y * w y at total
  have sd : (∑ y ∈ R, d y) = 36 :=
    (sum_congr rfl (fun y (_ : y ∈ R) => (arc_on G y R).symm)).trans edges
  have e := sum_congr (rfl : R=R) balance
  rw [sum_add_distrib] at e
  change (∑ y ∈ R, w y) + (∑ y ∈ R, d y) = ∑ y ∈ R, c y at e
  rw [sd] at e
  have enough : 41 ≤ ∑ y ∈ R, c y := by
    by_contra! low
    have four : (∑ y ∈ R, w y) ≤ 4 := by omega
    have per (y : V) (hy : y ∈ R) : c y * w y ≤ 7*w y := by
      have z := (single_le_sum (f := w) (fun i _ => Nat.zero_le (w i)) hy).trans four
      have a := balance y hy
      have b := budget y
      exact Nat.mul_le_mul_right _ (show c y ≤ 7 by omega)
    have k := sum_le_sum (s := R) per
    rw [← mul_sum] at k
    omega
  have csum : rect G R U = ∑ y ∈ R, c y := sum_congr rfl fun y _ => arc_on G y U
  have m := root_edge_count G ht v
  change 2*G.edgeFinset.card = rect G R R + 2*G.degree v + 2*rect G R U at m
  rw [edges,dv,csum] at m
  exact ⟨fun y hy => ⟨le y hy,by have := le y hy; have := budget y; omega⟩,total,enough,by omega⟩

/-- In the degree-eleven case the full deletion bound holds whenever the
graph has at most 69 edges, or a residual vertex has degree at least six
inside the residual. -/
theorem degree_eleven_sparse (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    (G.edgeFinset.card ≤ 69 ∨ ∃ y ∈ R, 6 ≤ (G.neighborFinset y ∩ R).card) →
      ∃ f, loss G f ≤ 34 := by
  classical
  intro R h
  by_cases he : (G.comap (Subtype.val : R → V)).edgeFinset.card = 18
  swap
  · exact degree_eleven_except_eighteen G ht hn v dv he
  rcases degree_eleven_eighteen_switches G ht hn v dv he with cut | ⟨bounds,_,_,edges⟩
  · exact cut
  rcases h with few | ⟨y,hy,big⟩
  · omega
  · have h := (bounds y hy).2
    change (G.neighborFinset y ∩ R).card ≤ 5 at h
    omega

/-- If every root neighbor meets at most four residual vertices, any
counterexample needs eight four-vertex attachments and at least five
distinct such sets. This applies in particular if the residual has no
independent set of size five. -/
theorem degree_eleven_four_attachments (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let U := G.neighborFinset v
    let R := Uᶜ.erase v
    let S (x : V) := G.neighborFinset x ∩ R
    let E := U.filter (fun x => (S x).card = 4)
    (G.comap (Subtype.val : R → V)).edgeFinset.card = 18 →
    (∀ x ∈ U, (S x).card ≤ 4) →
    (∃ f, loss G f ≤ 34) ∨ (8 ≤ E.card ∧ 5 ≤ (E.image S).card) := by
  classical
  intro U R S E he small
  by_cases good : ∃ f, loss G f ≤ 34
  · exact Or.inl good
  have obstruction := (degree_eleven_eighteen_switches G ht hn v dv he).resolve_left good
  push Not at good
  obtain ⟨bounds,_,enough,_⟩ := obstruction
  let c (y : V) := (G.neighborFinset y ∩ U).card
  let w (y : V) := c y - (G.neighborFinset y ∩ R).card
  let C := ∑ y ∈ R, c y
  change 41 ≤ C at enough
  have edges : rect G R R = 36 := by rw [induced_rect,he]
  have totals : ∑ x ∈ U, (S x).card = C :=
    (sum_congr rfl (fun x (_ : x ∈ U) => (arc_on G x R).symm)).trans
      ((rect_symm G U R).trans (sum_congr rfl (fun y (_ : y ∈ R) => arc_on G y U)))
  have size : U.card=11 := (G.card_neighborFinset_eq_degree v).trans dv
  have bound : C ≤ 33 + E.card := by
    have row (x) (hx : x ∈ U) : (S x).card ≤ 3 + (if (S x).card=4 then 1 else 0) := by
      have h := small x hx
      split <;> omega
    have t := sum_le_sum (s := U) row
    rw [totals,sum_add_distrib] at t
    simpa [E,sum_boole,size] using t
  have up : E.card ≤ 11 := (card_le_card (filter_subset _ _)).trans size.le
  have deficit : (∑ y ∈ R, w y) + 36 = C := by
    have k := sum_congr (rfl : R=R) (fun y hy => Nat.sub_add_cancel (bounds y hy).1)
    rw [sum_add_distrib] at k
    have eq : (∑ y ∈ R, (G.neighborFinset y ∩ R).card) = 36 :=
      (sum_congr rfl (fun y (_ : y ∈ R) => (arc_on G y R).symm)).trans edges
    rwa [eq] at k
  have repeats (A : Finset V) (hA : A ∈ E.image S) :
      3*(E.filter (fun x => S x = A)).card + 36 ≤ C := by
    obtain ⟨t,et,rfl⟩ := mem_image.mp hA
    have s4 : (S t).card=4 := (mem_filter.mp et).2
    let K := E.filter (fun x => S x = S t)
    have k := repeated_attachment G ht v good (S t) K edges inter_subset_right (fun i hi j hj ij =>
      ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset t i).mp (mem_inter.mp hi).1,
        (G.mem_neighborFinset t j).mp (mem_inter.mp hj).1,ij⟩))
      ((filter_subset _ _).trans (filter_subset _ _))
      (fun _ h => (mem_filter.mp h).2) (fun i hi => (bounds i (mem_inter.mp hi).2).1)
    change K.card * ((S t).card-1) ≤ ∑ y ∈ S t, w y at k
    rw [s4] at k
    have sub : (S t) ⊆ R := inter_subset_right
    have lim := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le (w i))
    change 3*K.card + 36 ≤ C
    omega
  right
  refine ⟨by omega,?_⟩
  by_contra! tooFew
  have fibers := card_eq_sum_card_image S E
  have cap (k : ℕ) (h : ∀ A ∈ E.image S, (E.filter (fun x => S x=A)).card ≤ k) :
      E.card ≤ (E.image S).card*k := by
    have t := sum_le_sum (s := E.image S) h
    rw [← fibers] at t
    simpa using t
  have twice := cap 2 (fun A hA => by have h := repeats A hA; omega)
  have once := cap 1 (fun A hA => by have h := repeats A hA; omega)
  omega

/-- A residual graph with independence number at most four and at most
four independent four-sets already gives the cut bound. The hypotheses
refer only to the ten-vertex residual graph. -/
theorem degree_eleven_few_independent_fours (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let independent (S : Finset V) := ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j
    (∀ S ⊆ R, independent S → S.card ≤ 4) →
    ((R.powersetCard 4).filter independent).card ≤ 4 → ∃ f, loss G f ≤ 34 := by
  classical
  intro R independent bounded few
  by_cases he : (G.comap (Subtype.val : R → V)).edgeFinset.card = 18
  swap
  · exact degree_eleven_except_eighteen G ht hn v dv he
  let S (x : V) := G.neighborFinset x ∩ R
  let E := (G.neighborFinset v).filter (fun x => (S x).card = 4)
  have ind (x : V) : independent (S x) := fun i hi j hj ij =>
    ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset x i).mp (mem_inter.mp hi).1,
      (G.mem_neighborFinset x j).mp (mem_inter.mp hj).1,ij⟩)
  rcases degree_eleven_four_attachments G ht hn v dv he
    (fun x _ => bounded (S x) inter_subset_right (ind x)) with cut | ⟨_,many⟩
  · exact cut
  have sub : E.image S ⊆ (R.powersetCard 4).filter independent := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp hx).2⟩,ind x⟩
  change 5 ≤ (E.image S).card at many
  exact False.elim (by have h := (card_le_card sub).trans few; omega)

/-- A set with at most one point per available coordinate on average either
has two coordinates carrying at most one point together, or occupies every
coordinate exactly once and has no points elsewhere. -/
private theorem sparse_coordinates {α β : Type*} [DecidableEq β] (F : Finset α) (D : Finset β)
    (f : α → β) (three : 3 ≤ D.card) (lim : F.card ≤ D.card) :
    (∃ S ⊆ D, S.card=2 ∧ (F.filter (fun e => f e ∈ S)).card ≤ 1) ∨
    (D.card ≤ F.card ∧ (∀ e ∈ F, f e ∈ D) ∧ ∀ j, (F.filter (fun e => f e=j)).card ≤ 1) := by
  classical
  let n (j : β) := (F.filter (fun e => f e=j)).card
  have total := sum_card_fiberwise_eq_card_filter F D f
  change ∑ j ∈ D, n j = _ at total
  have cap := card_le_card (filter_subset (fun e => f e ∈ D) F)
  by_cases empty : ∃ j ∈ D, n j=0
  · obtain ⟨j,hj,z⟩ := empty
    let T := D.erase j
    have rest := sum_erase_add D n hj
    change ∑ k ∈ T, n k + n j = _ at rest
    have ts : T.card = D.card-1 := card_erase_of_mem hj
    have light : ∃ k ∈ T, n k ≤ 1 := by
      by_contra! big
      have h := sum_le_sum (s := T) (fun k hk => (show 2 ≤ n k from big k hk))
      simp only [sum_const,Nat.nsmul_eq_mul] at h
      omega
    obtain ⟨k,hk,h1⟩ := light
    have ne := (mem_erase.mp hk).1
    left
    refine ⟨{k,j},insert_subset (mem_erase.mp hk).2 (singleton_subset_iff.mpr hj),by simp [ne],?_⟩
    rw [← sum_card_fiberwise_eq_card_filter]
    change ∑ q ∈ ({k,j} : Finset β), n q ≤ 1
    simpa [ne,z] using h1
  push Not at empty
  have pos (j) (hj : j ∈ D) : 1 ≤ n j := Nat.pos_of_ne_zero (empty j hj)
  have sum := sum_le_sum (s := D) pos
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at sum
  have eq : F.filter (fun e => f e ∈ D) = F := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have inside (e) (he : e ∈ F) : f e ∈ D := by
    have member : e ∈ F.filter (fun t => f t ∈ D) := by rw [eq]; exact he
    exact (mem_filter.mp member).2
  refine Or.inr ⟨by omega,inside,fun j => ?_⟩
  by_cases hj : j ∈ D
  · have one := sum_le_sum (s := D.erase j) (fun k hk => pos k (mem_erase.mp hk).2)
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem hj] at one
    have rest := sum_erase_add D n hj
    change n j ≤ 1
    omega
  · have z : F.filter (fun e => f e=j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro e h
      obtain ⟨he,fe⟩ := mem_filter.mp h
      exact hj (fe ▸ inside e he)
    simp [z]

private def MatchingHoles (P S : Finset V) : Prop :=
  (∀ p ∈ P, ∀ j ∈ S, ∀ k ∈ S, ¬ G.Adj p j → ¬ G.Adj p k → j=k) ∧
  (∀ j ∈ S, ∀ p ∈ P, ∀ t ∈ P, ¬ G.Adj p j → ¬ G.Adj t j → p=t)

/-- Compare the cuts isolating P and two columns S. If the missing pairs
on those columns form a matching, a neighbor meeting both sides meets
each in just one vertex. The cut isolating P costs at most two per neighbor
when no attachment contains three rows and two columns. -/
private theorem matching_columns_cut (ht : G.CliqueFree 3) (v : V) (dv : G.degree v=11)
    (P Q S : Finset V) (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j) (qi : ∀ i ∈ Q, ∀ j ∈ Q, ¬ G.Adj i j)
    (edges : rect G P Q=18) (p4 : 4 ≤ P.card) (sq : S ⊆ Q) (s2 : S.card=2)
    (matchH : MatchingHoles G P S)
    (short : ∀ x, (G.neighborFinset x ∩ P).card ≤ 2 ∨ (G.neighborFinset x ∩ Q).card ≤ 1) :
    ∃ c, loss G c ≤ 34 := by
  classical
  let R := (G.neighborFinset v)ᶜ.erase v
  let T := R \ S
  change P ∪ Q = R at parts
  have sr : S ⊆ R := parts ▸ sq.trans subset_union_right
  have pt : P ⊆ T := fun i hi => mem_sdiff.mpr ⟨parts ▸ mem_union_left _ hi,fun h => disjoint_left.mp dis hi (sq h)⟩
  have unionST : S ∪ T = R := union_sdiff_of_subset sr
  have disST : Disjoint S T := disjoint_sdiff
  have ip := rect_independent G P pi
  have iq := rect_independent G Q qi
  have main := rect_partition G P Q dis ip iq
  rw [parts,edges] at main
  have row (j) (hj : j ∈ S) : 3 ≤ ∑ i ∈ T, arc G j i := by
    have one : (P.filter (fun i => ¬ G.Adj j i)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨pa,na⟩ := mem_filter.mp ha
      obtain ⟨pb,nb⟩ := mem_filter.mp hb
      exact matchH.2 j hj a pa b pb (fun h => na h.symm) (fun h => nb h.symm)
    have eq := P.card_filter_add_card_filter_not (G.Adj j)
    rw [arc_on]
    have sub : P.filter (G.Adj j) ⊆ G.neighborFinset j ∩ T := fun i h =>
      mem_inter.mpr ⟨(G.mem_neighborFinset j i).mpr (mem_filter.mp h).2,pt (mem_filter.mp h).1⟩
    have := card_le_card sub
    omega
  have cross := sum_le_sum (s := S) row
  simp only [sum_const,Nat.nsmul_eq_mul,s2] at cross
  change 2*3 ≤ rect G S T at cross
  have baseline := rect_union_square G S T disST
  rw [unionST] at baseline
  change rect G R R = _ at main
  have point (x : V) : splitTerm G P Q true x + splitTerm G S T true x ≤ 2 := by
    let N := G.neighborFinset x
    have sLe : (N ∩ S).card ≤ 2 := (card_le_card inter_subset_right).trans s2.le
    simp only [splitTerm,if_true,zero_add]
    change min (N ∩ P).card (1+(N ∩ Q).card) + min (N ∩ S).card (1+(N ∩ T).card) ≤ 2
    have sh := short x
    change (N ∩ P).card ≤ 2 ∨ (N ∩ Q).card ≤ 1 at sh
    by_cases p0 : (N ∩ P).card=0
    · omega
    by_cases s0 : (N ∩ S).card=0
    · omega
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero p0)
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero s0)
    have no {a b : V} (ha : a ∈ N) (hb : b ∈ N) : ¬ G.Adj a b := fun edge =>
      ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset x a).mp ha,(G.mem_neighborFinset x b).mp hb,edge⟩)
    have lp : (N ∩ P).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      matchH.2 j (mem_inter.mp hj).2 a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
        (no (mem_inter.mp ha).1 (mem_inter.mp hj).1) (no (mem_inter.mp hb).1 (mem_inter.mp hj).1)
    have ls : (N ∩ S).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      matchH.1 p (mem_inter.mp hp).2 a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
        (no (mem_inter.mp hp).1 (mem_inter.mp ha).1) (no (mem_inter.mp hp).1 (mem_inter.mp hb).1)
    omega
  obtain ⟨c,h⟩ := split_extension G ht v P Q parts dis true
  obtain ⟨f,k⟩ := split_extension G ht v S T unionST disST true
  rw [ip,iq] at h
  have total := sum_le_sum (s := G.neighborFinset v) (fun x _ => point x)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,dv] at total
  by_contra! bad
  have := bad c
  have := bad f
  have := loss_twice G c
  have := loss_twice G f
  omega

omit [Fintype V] in
private theorem matching_outside (P Q A B S : Finset V) (out : S ⊆ Q \ B)
    (one : (((holes G P Q \ (A ×ˢ B)).filter (fun e => e.2 ∈ S))).card ≤ 1) :
    MatchingHoles G P S := by
  classical
  have member (p) (hp : p ∈ P) (j) (hj : j ∈ S) (no : ¬ G.Adj p j) :
      (p,j) ∈ (holes G P Q \ (A ×ˢ B)).filter (fun e => e.2 ∈ S) :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,(mem_sdiff.mp (out hj)).1⟩,no⟩,
      fun h => (mem_sdiff.mp (out hj)).2 (mem_product.mp h).2⟩,hj⟩
  have eq := card_le_one.mp one
  exact ⟨fun p hp j hj k hk n m => congrArg Prod.snd (eq _ (member p hp j hj n) _ (member p hp k hk m)),
    fun j hj p hp t ht n m => congrArg Prod.fst (eq _ (member p hp j hj n) _ (member t ht j hj m))⟩

omit [Fintype V] in
private theorem outside_columns (P Q A B : Finset V) (three : 3 ≤ (Q \ B).card)
    (lim : (holes G P Q \ (A ×ˢ B)).card ≤ (Q \ B).card) :
    (∃ S ⊆ Q, S.card=2 ∧ MatchingHoles G P S) ∨
    ((Q \ B).card ≤ (holes G P Q \ (A ×ˢ B)).card ∧
      ∀ j ∈ Q, ∀ p ∈ P, ∀ t ∈ P, ¬ G.Adj p j → ¬ G.Adj t j →
        p=t ∨ (p∈A ∧ t∈A ∧ j∈B)) := by
  classical
  let F := holes G P Q \ (A ×ˢ B)
  rcases sparse_coordinates F (Q \ B) Prod.snd three lim with ⟨S,sub,two,one⟩ | ⟨full,supp,unique⟩
  · exact Or.inl ⟨S,sub.trans sdiff_subset,two,matching_outside G P Q A B S sub one⟩
  refine Or.inr ⟨full,?_⟩
  intro j hj p hp t ht np nt
  have memF (i) (ip : i ∈ P) (no : ¬ G.Adj i j) : (i∈A ∧ j∈B) ∨ (i,j) ∈ F := by
    by_cases ab : (i,j) ∈ A ×ˢ B
    · exact Or.inl (mem_product.mp ab)
    · exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ip,hj⟩,no⟩,ab⟩)
  by_cases jb : j∈B
  · have inA (i) (ip : i∈P) (no : ¬ G.Adj i j) : i∈A :=
      ((memF i ip no).resolve_right (fun h => (mem_sdiff.mp (supp _ h)).2 jb)).1
    exact Or.inr ⟨inA p hp np,inA t ht nt,jb⟩
  · have entry (i) (ip : i∈P) (no : ¬ G.Adj i j) : (i,j) ∈ F.filter (fun e => e.2=j) :=
      mem_filter.mpr ⟨(memF i ip no).resolve_left (fun h => jb h.2),rfl⟩
    exact Or.inl (congrArg Prod.fst (card_le_one.mp (unique j) _ (entry p hp np) _ (entry t ht nt)))

/-- If six missing pairs already form two rows by three columns, at most
one other pair is missing. It cannot support a three-row, two-column attachment. -/
private theorem wide_bipartite_cut (ht : G.CliqueFree 3) (hn : Fintype.card V=22) (v : V) (dv : G.degree v=11)
    (P Q A B : Finset V) (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j) (qi : ∀ i ∈ Q, ∀ j ∈ Q, ¬ G.Adj i j)
    (edges : rect G P Q=18) (p4 : 4 ≤ P.card) (q4 : 4 ≤ Q.card) (sz : P.card+Q.card=10)
    (_sa : A ⊆ P) (sb : B ⊆ Q) (a2 : A.card=2) (b3 : B.card=3) (block : A ×ˢ B ⊆ holes G P Q) :
    ∃ c, loss G c ≤ 34 := by
  classical
  let F := holes G P Q \ (A ×ˢ B)
  have cardF : F.card = (holes G P Q).card-6 := by
    dsimp [F]; rw [card_sdiff_of_subset block,card_product,a2,b3]
  have h := count_holes G P Q
  rw [edges] at h
  have prod : P.card*Q.card ≤ 25 := by
    generalize eq : P.card=p at sz p4 ⊢
    have hp : p≤6 := by omega
    interval_cases p <;> simp_all <;> omega
  have f1 : F.card ≤ 1 := by omega
  have short (x : V) : (G.neighborFinset x ∩ P).card ≤ 2 ∨ (G.neighborFinset x ∩ Q).card ≤ 1 := by
    by_cases small : (G.neighborFinset x ∩ P).card ≤ 2
    · exact Or.inl small
    right
    have out : ¬ G.neighborFinset x ∩ P ⊆ A := fun sub => small ((card_le_card sub).trans a2.le)
    obtain ⟨i,ip,ia⟩ := not_subset.mp out
    have sub : {i} ×ˢ (G.neighborFinset x ∩ Q) ⊆ F := by
      rintro ⟨t,j⟩ hj
      obtain ⟨ti,jq⟩ := mem_product.mp hj
      obtain rfl := mem_singleton.mp ti
      exact mem_sdiff.mpr ⟨attachment_holes G ht P Q x (mem_product.mpr ⟨ip,jq⟩),fun ab => ia (mem_product.mp ab).1⟩
    simpa using (card_le_card sub).trans f1
  have count := card_sdiff_of_subset sb
  by_cases q5 : 5 ≤ Q.card
  · obtain ⟨S,out,s2⟩ := exists_subset_card_eq (show 2 ≤ (Q \ B).card by omega)
    exact matching_columns_cut G ht v dv P Q S parts dis pi qi edges p4 (out.trans sdiff_subset) s2
      (matching_outside G P Q A B S out ((card_filter_le _ _).trans f1)) short
  have qeq : Q.card=4 := by omega
  have peq : P.card=6 := by omega
  rw [peq,qeq] at h
  have empty : F=∅ := card_eq_zero.mp (by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Q \ B).card by omega)
  have large : P ⊆ G.neighborFinset j ∩ ((G.neighborFinset v)ᶜ.erase v) := by
    intro i hi
    have e : G.Adj i j := by
      by_contra no
      have z : (i,j) ∈ F := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,(mem_sdiff.mp hj).1⟩,no⟩,
        fun ab => (mem_sdiff.mp hj).2 (mem_product.mp ab).2⟩
      rw [empty] at z; exact notMem_empty _ z
    exact mem_inter.mpr ⟨(G.mem_neighborFinset j i).mpr e.symm,parts ▸ mem_union_left _ hi⟩
  exact degree_eleven_sparse G ht hn v dv (Or.inr ⟨j,parts ▸ mem_union_right _ (mem_sdiff.mp hj).1,
    peq.ge.trans (card_le_card large)⟩)

private theorem narrow_bipartite_cut (ht : G.CliqueFree 3) (v : V) (dv : G.degree v=11)
    (P Q A B : Finset V) (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j) (qi : ∀ i ∈ Q, ∀ j ∈ Q, ¬ G.Adj i j)
    (edges : rect G P Q=18) (p4 : 4 ≤ P.card) (q5 : 5 ≤ Q.card) (sz : P.card+Q.card=10)
    (sa : A ⊆ P) (sb : B ⊆ Q) (a2 : A.card=2) (b2 : B.card=2) (block : A ×ˢ B ⊆ holes G P Q)
    (shortP : ∀ x, (G.neighborFinset x ∩ P).card ≤ 2 ∨ (G.neighborFinset x ∩ Q).card ≤ 1)
    (shortQ : ∀ x, (G.neighborFinset x ∩ Q).card ≤ 2 ∨ (G.neighborFinset x ∩ P).card ≤ 1) :
    ∃ c, loss G c ≤ 34 := by
  classical
  have count := count_holes G P Q
  rw [edges] at count
  have prod : P.card*Q.card ≤ 25 := by
    generalize eq : P.card=p at sz p4 ⊢
    have hp : p≤5 := by omega
    interval_cases p <;> simp_all <;> omega
  have f := card_sdiff_of_subset block
  rw [card_product,a2,b2] at f
  have d := card_sdiff_of_subset sb
  rw [b2] at d
  rcases outside_columns G P Q A B (by omega) (by omega) with ⟨S,sq,s2,m⟩ | ⟨full,columns⟩
  · exact matching_columns_cut G ht v dv P Q S parts dis pi qi edges p4 sq s2 m shortP
  have p5 : P.card=5 := by omega
  have rev : rect G Q P=18 := (rect_symm G Q P).trans edges
  have transposed : B ×ˢ A ⊆ holes G Q P := by
    rintro ⟨j,i⟩ h
    exact (hole_flip G P Q i j).mpr (block (mem_product.mpr (mem_product.mp h).symm))
  have r := card_sdiff_of_subset transposed
  rw [card_product,b2,a2] at r
  have rc := count_holes G Q P
  rw [rev,Nat.mul_comm Q.card P.card] at rc
  have d' := card_sdiff_of_subset sa
  rw [a2] at d'
  rcases outside_columns G Q P B A (by omega) (by omega) with ⟨S,sp,s2,m⟩ | ⟨_,rows⟩
  · exact matching_columns_cut G ht v dv Q P S (by rwa [union_comm]) dis.symm qi pi rev (by omega) sp s2 m shortQ
  obtain ⟨S,out,s2⟩ := exists_subset_card_eq (show 2 ≤ (Q \ B).card by omega)
  have sq := out.trans (show Q \ B ⊆ Q from sdiff_subset)
  apply matching_columns_cut G ht v dv P Q S parts dis pi qi edges p4 sq s2 _ shortP
  constructor
  · intro i ip j js k ks nj nk
    apply (rows i ip j (sq js) k (sq ks) (fun h => nj h.symm) (fun h => nk h.symm)).resolve_right
    exact fun h => (mem_sdiff.mp (out js)).2 h.1
  · intro j js i ip t tp ni nt
    apply (columns j (sq js) i ip t tp ni nt).resolve_right
    exact fun h => (mem_sdiff.mp (out js)).2 h.2.2

private theorem attachment_block (ht : G.CliqueFree 3) (P Q : Finset V) (a b : ℕ)
    (has : ∃ x, a ≤ (G.neighborFinset x ∩ P).card ∧ b ≤ (G.neighborFinset x ∩ Q).card) :
    ∃ A ⊆ P, ∃ B ⊆ Q, A.card=a ∧ B.card=b ∧ A ×ˢ B ⊆ holes G P Q := by
  classical
  obtain ⟨x,l,r⟩ := has
  obtain ⟨A,sa,szA⟩ := exists_subset_card_eq l
  obtain ⟨B,sb,szB⟩ := exists_subset_card_eq r
  refine ⟨A,sa.trans inter_subset_right,B,sb.trans inter_subset_right,szA,szB,?_⟩
  rintro ⟨p,q⟩ h
  exact attachment_holes G ht P Q x (mem_product.mpr ⟨sa (mem_product.mp h).1,sb (mem_product.mp h).2⟩)

private theorem ordered_bipartite_eighteen (ht : G.CliqueFree 3) (hn : Fintype.card V=22)
    (v : V) (dv : G.degree v=11) (P Q : Finset V)
    (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q)
    (pi : ∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j) (qi : ∀ i ∈ Q, ∀ j ∈ Q, ¬ G.Adj i j)
    (edges : rect G P Q=18) (order : P.card ≤ Q.card) (sz : P.card+Q.card=10) :
    ∃ c, loss G c ≤ 34 := by
  classical
  have rev := (rect_symm G Q P).trans edges
  by_cases p4 : 4 ≤ P.card
  swap
  · have bound : Q.card*P.card ≤ 21 := by
      generalize eq : P.card=p at sz p4 ⊢
      have hp : p≤3 := by omega
      interval_cases p <;> simp_all <;> omega
    have h := count_holes G Q P
    obtain ⟨c,hc⟩ := five_hole_cut G ht v dv.le Q P (by rwa [union_comm]) dis.symm qi pi (by omega) (by omega)
    exact ⟨c,by omega⟩
  by_cases tall : ∃ x, 3 ≤ (G.neighborFinset x ∩ P).card ∧ 2 ≤ (G.neighborFinset x ∩ Q).card
  · obtain ⟨B,sb,A,sa,a,b,block⟩ := attachment_block G ht Q P 2 3 (by obtain ⟨x,l,r⟩ := tall; exact ⟨x,r,l⟩)
    exact wide_bipartite_cut G ht hn v dv Q P B A (by rwa [union_comm]) dis.symm qi pi rev
      (by omega) p4 (by omega) sb sa a b block
  by_cases wide : ∃ x, 2 ≤ (G.neighborFinset x ∩ P).card ∧ 3 ≤ (G.neighborFinset x ∩ Q).card
  · obtain ⟨A,sa,B,sb,a,b,block⟩ := attachment_block G ht P Q 2 3 wide
    exact wide_bipartite_cut G ht hn v dv P Q A B parts dis pi qi edges p4 (by omega) sz sa sb a b block
  by_cases thick : ∃ x, 2 ≤ (G.neighborFinset x ∩ P).card ∧ 2 ≤ (G.neighborFinset x ∩ Q).card
  · obtain ⟨A,sa,B,sb,a,b,block⟩ := attachment_block G ht P Q 2 2 thick
    apply narrow_bipartite_cut G ht v dv P Q A B parts dis pi qi edges p4 (by omega) sz sa sb a b block
    · intro x; by_contra! h; exact tall ⟨x,h⟩
    · intro x; by_contra! h; exact wide ⟨x,h.2,h.1⟩
  obtain ⟨c,h⟩ := thin_attachment_extension G ht v P Q parts dis pi qi (by
    intro x _; by_contra! bad; exact thick ⟨x,bad⟩)
  exact ⟨c,by omega⟩

/-- Every bipartite residual of a degree-eleven vertex in a triangle-free
graph on 22 vertices gives a cut losing at most seventeen edges, including
the eighteen-edge residuals. -/
theorem degree_eleven_bipartite_residual (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    (G.comap (Subtype.val : R → V)).Colorable 2 → ∃ c, loss G c ≤ 34 := by
  classical
  intro R bip
  by_cases he : (G.comap (Subtype.val : R → V)).edgeFinset.card = 18
  swap
  · exact degree_eleven_except_eighteen G ht hn v dv he
  have sz : R.card = 10 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  let H := G.comap (Subtype.val : R → V)
  let d : H.Coloring Bool := bip.toColoring (by decide)
  obtain ⟨P,Q,parts,dis,pi,qi⟩ := lift_parts G R d (fun _ _ => d.valid)
  have pair := rect_partition G P Q dis (rect_independent G P pi) (rect_independent G Q qi)
  rw [parts,induced_rect,he] at pair
  have edges : rect G P Q=18 := by omega
  have size := card_union_of_disjoint dis
  rw [parts,sz] at size
  rcases le_total P.card Q.card with order | order
  · exact ordered_bipartite_eighteen G ht hn v dv P Q parts dis pi qi edges order size.symm
  · exact ordered_bipartite_eighteen G ht hn v dv Q P (by rwa [union_comm]) dis.symm qi pi
      ((rect_symm G Q P).trans edges) order (by omega)

omit [Fintype V] in
/-- In a triangle-free graph a closed five-step walk already gives an
induced pentagon. A chord, or a repeated vertex at distance two, would
close a triangle. -/
private theorem induced_pentagon_of_walk (ht : G.CliqueFree 3) (f : Fin 5 → V)
    (step : ∀ i, G.Adj (f i) (f (i+1))) : Nonempty (SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) G) := by
  have two (i : Fin 5) : i+1+1 = i+2 := by omega
  have chord (i : Fin 5) : ¬ G.Adj (f i) (f (i+2)) := fun h =>
    ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨step i,h,two i ▸ step (i+1)⟩)
  have apart (i : Fin 5) : f i ≠ f (i+2) := by
    intro eq
    have h := (step (i+4)).symm
    have back : ∀ j : Fin 5, j+4+1=j := by decide
    have double : ∀ j : Fin 5, j+2+2=j+4 := by decide
    rw [back,eq] at h
    exact chord (i+2) (double i ▸ h)
  have positions : ∀ i j : Fin 5, i=j ∨ i+1=j ∨ j+1=i ∨ i+2=j ∨ j+2=i := by decide
  have near : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔ i+1=j ∨ j+1=i := by decide
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro i j eq
    rcases positions i j with h | h | h | h | h
    · exact h
    · exact False.elim ((step i).ne (h ▸ eq))
    · exact False.elim ((step j).ne (h ▸ eq.symm))
    · exact False.elim (apart i (h ▸ eq))
    · exact False.elim (apart j (h ▸ eq.symm))
  · intro i j
    constructor
    · intro e
      apply (near i j).mpr
      rcases positions i j with h | h | h | h | h
      · exact False.elim (e.ne (congrArg f h))
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (chord i (h ▸ e))
      · exact False.elim (chord j (h ▸ e.symm))
    · intro e
      rcases (near i j).mp e with h | h
      · exact h ▸ step i
      · exact h ▸ (step j).symm

/-- A nonbipartite triangle-free graph on ten vertices with at least
eighteen edges contains an induced five-cycle. -/
theorem dense_ten_pentagon (ht : G.CliqueFree 3) (hn : Fintype.card V = 10)
    (he : 18 ≤ G.edgeFinset.card) :
    G.Colorable 2 ∨ Nonempty (SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) G) := by
  classical
  by_cases cycle : Nonempty (SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) G)
  · exact Or.inr cycle
  left
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  let U := G.neighborFinset v
  let R := Uᶜ.erase v
  let D := R.filter (fun y => ∃ u ∈ U, G.Adj u y)
  let T := R \ D
  let d := G.degree v
  have maxD (y : V) : G.degree y ≤ d := (G.degree_le_maxDegree y).trans hv.le
  have d4 : 4 ≤ d := by
    have h := sum_le_sum (s := (univ : Finset V)) (fun y _ => maxD y)
    rw [G.sum_degrees_eq_twice_card_edges] at h
    simp only [sum_const,Nat.nsmul_eq_mul,card_univ,hn] at h
    omega
  have sub : D ⊆ R := filter_subset _ _
  have parts : D ∪ T = R := union_sdiff_of_subset sub
  have dis : Disjoint D T := disjoint_sdiff
  have uR : Disjoint U R := disjoint_compl_right.mono_right (erase_subset _ _)
  have uT : Disjoint U T := uR.mono_right sdiff_subset
  have ur : insert v R = Uᶜ := insert_erase (by simp [U])
  have sizeU : U.card=d := G.card_neighborFinset_eq_degree v
  have size : d + D.card + T.card = 9 := by
    have r : R.card = (10-d)-1 := by
      change (Uᶜ.erase v).card = _
      rw [card_erase_of_mem (by simp [U]),card_compl,hn,sizeU]
    have h := card_union_of_disjoint dis
    rw [parts] at h
    have k := G.degree_lt_card_verts v
    change d < Fintype.card V at k
    omega
  have Di (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ¬ G.Adj x y := by
    intro xy
    obtain ⟨a,ha,ax⟩ := (mem_filter.mp hx).2
    obtain ⟨b,hb,by'⟩ := (mem_filter.mp hy).2
    have va := (G.mem_neighborFinset v a).mp ha
    have vb := (G.mem_neighborFinset v b).mp hb
    apply cycle
    apply induced_pentagon_of_walk G ht ![v,a,x,y,b]
    intro i
    fin_cases i <;> first | exact va | exact ax | exact xy | exact by'.symm | exact vb.symm
  have cross (u) (hu : u ∈ U) (t) (ht' : t ∈ T) : ¬ G.Adj u t := fun adj =>
    (mem_sdiff.mp ht').2 (mem_filter.mpr ⟨(mem_sdiff.mp ht').1,u,hu,adj⟩)
  have tiny : T.card ≤ 1 := by
    by_contra! many
    have zeroTU : rect G T U = 0 := by
      apply sum_eq_zero; intro t ht'; apply sum_eq_zero; intro u hu
      simp [arc,show ¬ G.Adj t u from fun e => cross u hu t ht' e.symm]
    have cut := root_edge_count G ht v
    change 2*G.edgeFinset.card = rect G R R + 2*d + 2*rect G R U at cut
    have core := rect_union_square G D T dis
    rw [parts,rect_independent G D Di] at core
    have between : rect G R U = rect G D U := by
      conv_lhs => rw [← parts]
      unfold rect at zeroTU ⊢; rw [sum_union dis,zeroTU,add_zero]
    have cap : rect G D U + rect G D T ≤ D.card*d := by
      have row (y) (_ : y ∈ D) : ∑ z ∈ U ∪ T, arc G y z ≤ d := by
        rw [arc_on]
        exact (card_le_card inter_subset_left).trans ((G.card_neighborFinset_eq_degree y).trans_le (maxD y))
      have h := sum_le_sum (s := D) row
      simp_rw [sum_union uT] at h
      rw [sum_add_distrib] at h
      simpa [rect] using h
    have ext := (G.comap (Subtype.val : T → V)).card_edgeFinset_le_card_choose_two
    rw [Fintype.card_coe] at ext
    have twice := induced_rect G T
    rw [between] at cut
    have inequality : 18 ≤ d + D.card*d + T.card.choose 2 := by omega
    have bound (k g t : ℕ) (hs : k+g+t=9) (hk : 4 ≤ k) (ht' : 2 ≤ t) :
        k + g*k + t.choose 2 ≤ 17 := by
      have k7 : k ≤ 7 := by omega
      have t5 : t ≤ 5 := by omega
      interval_cases k <;> interval_cases t <;> norm_num [Nat.choose] at hs ⊢ <;> omega
    exact (by omega : ¬ (18 ≤ 17)) (inequality.trans (bound _ _ _ size d4 many))
  let P := insert v D
  let Q := U ∪ T
  have cover (x : V) : x ∈ P ∨ x ∈ Q := by
    by_cases xu : x ∈ U
    · exact Or.inr (mem_union_left _ xu)
    have h : x ∈ insert v R := ur ▸ mem_compl.mpr xu
    rcases mem_insert.mp h with rfl | xr
    · exact Or.inl (mem_insert_self _ _)
    rcases mem_union.mp (parts ▸ xr) with xd | xt
    · exact Or.inl (mem_insert_of_mem xd)
    · exact Or.inr (mem_union_right _ xt)
  have noV {x} (hx : x ∈ D) : ¬ G.Adj v x := fun e =>
    (mem_compl.mp (mem_erase.mp (sub hx)).2) ((G.mem_neighborFinset v x).mpr e)
  have Pi (x) (hx : x ∈ P) (y) (hy : y ∈ P) (edge : G.Adj x y) : False := by
    rcases mem_insert.mp hx with rfl | xd <;> rcases mem_insert.mp hy with rfl | yd
    · exact edge.ne rfl
    · exact noV yd edge
    · exact noV xd edge.symm
    · exact Di _ xd _ yd edge
  have Qi (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (edge : G.Adj x y) : False := by
    rcases mem_union.mp hx with xu | xt <;> rcases mem_union.mp hy with yu | yt
    · exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v _).mp xu,(G.mem_neighborFinset v _).mp yu,edge⟩)
    · exact cross _ xu _ yt edge
    · exact cross _ yu _ xt edge.symm
    · exact edge.ne (card_le_one.mp tiny _ xt _ yt)
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ P then (0 : Fin 2) else 1) ?_⟩
  intro x y edge same
  by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
  · exact Pi _ hx _ hy edge
  · simp [hx,hy] at same
  · simp [hx,hy] at same
  · exact Qi _ ((cover x).resolve_left hx) _ ((cover y).resolve_left hy) edge

private theorem pentagon_pairs :
    ∀ S : Finset (Fin 5), (∀ i ∈ S, ∀ j ∈ S, ¬ (SimpleGraph.cycleGraph 5).Adj i j) →
    S.card ≤ 2 ∧ (S.card = 2 → ∃! i : Fin 5, S = {i-1,i+1}) := by
  unfold ExistsUnique
  decide

/-- The five vertices outside an induced pentagon in an eighteen-edge residual
span between three and six edges. Each exterior vertex has at most two
cycle neighbors. Their total shortfall from two neighbors apiece equals the
exterior edge count minus three.
A vertex with two cycle neighbors has a unique position between them. -/
theorem pentagon_profile (ht : G.CliqueFree 3) (hn : Fintype.card V = 10)
    (he : G.edgeFinset.card = 18) (f : SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) G) :
    let O := ((univ : Finset (Fin 5)).map f.toEmbedding)ᶜ
    let n (y : V) := (univ : Finset (Fin 5)).filter (fun i => G.Adj y (f i))
    let k := (G.comap (Subtype.val : O → V)).edgeFinset.card
    O.card = 5 ∧ 3 ≤ k ∧ k ≤ 6 ∧ (∑ y ∈ O, (n y).card) + k = 13 ∧
      (∑ y ∈ O, (2 - (n y).card)) + 3 = k ∧
      (∀ y, (n y).card ≤ 2 ∧ ((n y).card=2 → ∃! i : Fin 5, n y = {i-1,i+1})) := by
  classical
  intro O n k
  let C := (univ : Finset (Fin 5)).map f.toEmbedding
  have c5 : C.card = 5 := by simp [C]
  have o5 : O.card = 5 := by change Cᶜ.card = 5; rw [card_compl,hn,c5]
  have profile (y : V) := pentagon_pairs (n y) (by
    intro i hi j hj edge
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,f.map_rel_iff.mpr edge⟩))
  have row (y : V) : ∑ x ∈ C, arc G y x = (n y).card := by
    unfold C
    rw [sum_map]
    simp only [arc,sum_boole,Nat.cast_id,n,RelEmbedding.coe_toEmbedding]
  have ringrow (i : Fin 5) : (n (f i)).card = 2 := by
    have eq : n (f i) = (SimpleGraph.cycleGraph 5).neighborFinset i := by
      ext j
      simp [n,f.map_rel_iff]
    rw [eq,SimpleGraph.card_neighborFinset_eq_degree]
    exact SimpleGraph.cycleGraph_degree_three_le
  have ring : rect G C C = 10 := by
    unfold rect
    simp_rw [row]
    simp [C,sum_map,ringrow]
  have cross : rect G O C = ∑ y ∈ O, (n y).card := by unfold rect; simp_rw [row]
  have allEdges : rect G univ univ = 2*G.edgeFinset.card := by
    unfold rect; simp_rw [arc_sum]; exact G.sum_degrees_eq_twice_card_edges
  have whole : C ∪ O = univ := union_compl C
  have h := rect_union_square G C O disjoint_compl_right
  rw [whole,allEdges,he,ring,induced_rect,rect_symm G C O,cross] at h
  change 2 * 18 = 10 + 2*k + 2*(∑ y ∈ O, (n y).card) at h
  have bound := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) (induced_tri G ht O)
  dsimp only at bound
  rw [Fintype.card_coe,o5] at bound
  have k6 : k ≤ 6 := bound.trans (by decide)
  have count : (∑ y ∈ O, (2 - (n y).card)) + (∑ y ∈ O, (n y).card) = 10 := by
    rw [← sum_add_distrib]
    simp_rw [fun y => Nat.sub_add_cancel (profile y).1]
    simp [o5]
  exact ⟨o5,by omega,k6,by omega,by omega,profile⟩

/-- A degree-eleven vertex either yields the required cut or has an
eighteen-edge residual with an induced pentagon. -/
theorem degree_eleven_pentagon_residual (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    (∃ c, loss G c ≤ 34) ∨ (H.edgeFinset.card = 18 ∧
      Nonempty (SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) H)) := by
  classical
  intro R H
  by_cases he : H.edgeFinset.card = 18
  swap
  · exact Or.inl (degree_eleven_except_eighteen G ht hn v dv he)
  have sz : Fintype.card R = 10 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  rcases dense_ten_pentagon H (induced_tri G ht R) sz he.ge with bip | cycle
  · exact Or.inl (degree_eleven_bipartite_residual G ht hn v dv bip)
  · exact Or.inr ⟨he,cycle⟩

/-- If the five exterior vertices span only three edges, the residual
retracts onto its induced pentagon. -/
theorem pentagon_three_retraction (ht : G.CliqueFree 3) (hn : Fintype.card V = 10)
    (he : G.edgeFinset.card = 18) (f : SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) G) :
    let O := ((univ : Finset (Fin 5)).map f.toEmbedding)ᶜ
    (G.comap (Subtype.val : O → V)).edgeFinset.card = 3 →
      ∃ p : SimpleGraph.Hom G (SimpleGraph.cycleGraph 5), ∀ i, p (f i) = i := by
  classical
  intro O exterior
  let n (y : V) := (univ : Finset (Fin 5)).filter (fun i => G.Adj y (f i))
  obtain ⟨_,_,_,_,deficit,profile⟩ := pentagon_profile G ht hn he f
  change (∑ y ∈ O, (2 - (n y).card)) + 3 = _ at deficit
  rw [exterior] at deficit
  have ring (i : Fin 5) : n (f i) = {i-1,i+1} := by
    rw [← SimpleGraph.cycleGraph_neighborFinset]
    ext j
    simp [n,f.map_rel_iff]
  have pairsize : ∀ i : Fin 5, ({i-1,i+1} : Finset (Fin 5)).card = 2 := by decide
  have full (y : V) : (n y).card = 2 := by
    by_cases outside : y ∈ O
    · have h := single_le_sum (f := fun z => 2-(n z).card) (fun z _ => Nat.zero_le _) outside
      have upper := (profile y).1
      change (n y).card ≤ 2 at upper
      omega
    · have inside : y ∈ (univ : Finset (Fin 5)).map f.toEmbedding := by simpa [O] using outside
      obtain ⟨i,_,rfl⟩ := mem_map.mp inside
      exact (congrArg Finset.card (ring i)).trans (pairsize i)
  choose label witness unique using fun y => (profile y).2 (full y)
  have disjoint_pairs : ∀ i j : Fin 5,
      Disjoint ({i-1,i+1} : Finset (Fin 5)) {j-1,j+1} → (SimpleGraph.cycleGraph 5).Adj i j := by decide
  refine ⟨⟨label,?_⟩,fun i => (unique (f i) i (ring i)).symm⟩
  intro x y xy
  apply disjoint_pairs
  rw [← witness x,← witness y]
  refine disjoint_left.mpr fun i hi hj => ?_
  exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨xy,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩)

/-- The number of ordered monochromatic edges internal to the model. -/
def modelLoss {n : ℕ} (adj : Fin n → Fin n → Bool) (P : Finset (Fin n)) : ℕ :=
  let square (S : Finset (Fin n)) := ∑ i ∈ S, ∑ j ∈ S, (adj i j).toNat
  square P + square Pᶜ

/-- Smallest extension cost for one root neighbor with attachment A. -/
def attachmentCost {n : ℕ} (A P : Finset (Fin n)) : ℕ :=
  min (A ∩ P).card (1 + (A ∩ Pᶜ).card)

/-- Average any finite family of cuts after extending each member to
the independent neighborhood. The bound is checked on every independent
attachment, so the optimizing colors may differ between cuts. -/
theorem cut_family_certificate (ht : G.CliqueFree 3) (v : V) {n t : ℕ} (e : Fin n ↪ V)
    (range_eq : univ.map e = (G.neighborFinset v)ᶜ.erase v)
    (adj : Fin n → Fin n → Bool)
    (model : ∀ i j, adj i j = true ↔ G.Adj (e i) (e j))
    (cuts : Fin t → Finset (Fin n)) (k b : ℕ)
    (bound : ∀ A : Finset (Fin n), (∀ i ∈ A, ∀ j ∈ A, adj i j = false) →
      (∑ j, attachmentCost A (cuts j)) ≤ k)
    (combined : (∑ j, modelLoss adj (cuts j)) + 2*(G.degree v*k) < t*(2*(b+1))) :
    ∃ c, loss G c ≤ 2*b := by
  classical
  let U := G.neighborFinset v
  let A (x : V) := univ.filter (fun i => G.Adj x (e i))
  have attach (x : V) (S : Finset (Fin n)) :
      G.neighborFinset x ∩ S.map e = ((A x) ∩ S).map e := by
    ext y
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (mem_inter.mp h).2
      exact mem_map.mpr ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset x _).mp
        (mem_inter.mp h).1⟩,hi⟩,rfl⟩
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr (mem_filter.mp (mem_inter.mp hi).1).2,
        mem_map.mpr ⟨_,(mem_inter.mp hi).2,rfl⟩⟩
  have unit (i j : Fin n) : arc G (e i) (e j) = (adj i j).toNat := by
    cases h : adj i j
    · simp [arc,show ¬ G.Adj (e i) (e j) from fun a => by simpa [h] using (model i j).mpr a]
    · simp [arc,(model i j).mp h]
  have square (S : Finset (Fin n)) :
      rect G (S.map e) (S.map e) = ∑ i ∈ S, ∑ j ∈ S, (adj i j).toNat := by
    unfold rect; simp_rw [sum_map,unit]
  have extend (S : Finset (Fin n)) :
      ∃ c, loss G c = modelLoss adj S + 2 * ∑ x ∈ U, attachmentCost (A x) S := by
    have parts : S.map e ∪ Sᶜ.map e = (G.neighborFinset v)ᶜ.erase v := by
      rw [← map_union,union_compl,range_eq]
    have dis : Disjoint (S.map e) (Sᶜ.map e) := by
      exact (disjoint_map e).mpr disjoint_compl_right
    obtain ⟨c,hc⟩ := split_extension G ht v _ _ parts dis true
    refine ⟨c,?_⟩
    simp only [square,splitTerm,if_true,zero_add,attach,card_map] at hc
    exact hc
  have ind (x : V) (i : Fin n) (hi : i ∈ A x) (j : Fin n) (hj : j ∈ A x) :
      adj i j = false := by
    cases h : adj i j
    · rfl
    · exact False.elim (ht _ (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,(model i j).mp h⟩))
  choose c hc using fun j => extend (cuts j)
  have cap := sum_le_sum (s := U) fun x _ => bound (A x) (ind x)
  rw [sum_comm] at cap
  simp only [sum_const,Nat.nsmul_eq_mul,U,G.card_neighborFinset_eq_degree] at cap
  by_contra! bad
  have lower (j : Fin t) : 2*(b+1) ≤ loss G (c j) := by
    have := bad (c j)
    have := loss_twice G (c j)
    omega
  have total := sum_le_sum (s := (univ : Finset (Fin t))) fun j _ => lower j
  simp only [hc,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sum_add_distrib,← mul_sum] at total
  dsimp only [U] at total
  omega

/-- Two cuts of a labeled residual suffice when their combined internal
loss and the worst combined extension cost force one cut below the target.
All costs internal to the residual count ordered edges. -/
theorem two_cut_certificate (ht : G.CliqueFree 3) (v : V) {n : ℕ} (e : Fin n ↪ V)
    (range_eq : univ.map e = (G.neighborFinset v)ᶜ.erase v)
    (adj : Fin n → Fin n → Bool)
    (model : ∀ i j, adj i j = true ↔ G.Adj (e i) (e j))
    (P Q : Finset (Fin n)) (k b : ℕ)
    (bound : ∀ A : Finset (Fin n), (∀ i ∈ A, ∀ j ∈ A, adj i j = false) →
      attachmentCost A P + attachmentCost A Q ≤ k)
    (combined : modelLoss adj P + modelLoss adj Q + 2*G.degree v*k < 4*(b+1)) :
    ∃ c, loss G c ≤ 2*b := by
  apply cut_family_certificate G ht v e range_eq adj model ![P,Q] k b
  · intro A ind
    simpa [Fin.sum_univ_two] using bound A ind
  · rw [show 2*(2*(b+1)) = 4*(b+1) by omega]
    simpa [Fin.sum_univ_two,Nat.mul_assoc] using combined

/-- The edges of the balanced blow-up of a five-cycle with two vertices
per class. Each group of four indices enumerates the edges from one class
to the next. -/
def doubleEdge (h : Fin 20) : Fin 10 × Fin 10 :=
  (Fin.ofNat 10 (h.val/4 + 5*(h.val%4/2)),
   Fin.ofNat 10 ((h.val/4+1)%5 + 5*(h.val%2)))

/-- Adjacency in the balanced pentagon with two specified edges removed. -/
def puncturedDouble (r s : Fin 20) (i j : Fin 10) : Bool :=
  let active := (i.val%5+1)%5 == j.val%5 || (j.val%5+1)%5 == i.val%5
  let removed (h : Fin 20) :=
    (i,j) == doubleEdge h || (j,i) == doubleEdge h
  active && !(removed r || removed s)

private def secondHole : Fin 5 → Fin 20 := ![4,8,2,17,3]

private def firstCut : Fin 5 → Finset (Fin 10) :=
  ![{4,7,9},{4,6,9},{3,6,8},{2,7,9},{2,4,7,9}]

private def secondCut : Fin 5 → Finset (Fin 10) :=
  ![{3,5,8},{0,5,8},{2,4,7},{3,6,8},{3,8}]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem double_cut_cost (t : Fin 5) :
    ∀ A : Finset (Fin 10),
      (∀ i ∈ A, ∀ j ∈ A, puncturedDouble 0 (secondHole t) i j = false) →
      attachmentCost A (firstCut t) + attachmentCost A (secondCut t) ≤ 2 := by
  fin_cases t <;> decide +kernel

private theorem double_internal_cost (t : Fin 5) :
    modelLoss (puncturedDouble 0 (secondHole t)) (firstCut t) +
      modelLoss (puncturedDouble 0 (secondHole t)) (secondCut t) ≤ 26 := by
  fin_cases t <;> decide +kernel


-- Each entry gives a symmetry and a representative. The kernel checks the
-- entire induced adjacency relation after relabeling, for all 190 pairs.
-- For r < s the table index is choose(s,2) + r. Each code packs the
-- representative, five fiber swaps, a reflection, and a rotation, in order
-- from least significant to most significant.
private def symmetryCode (r s : Fin 20) : ℕ :=
  let codes : Array ℕ := #[
    482,2,9,4,12,492,0,323,5,403,20,333,25,413,802,328,
    10,408,15,322,329,338,30,418,35,324,332,812,1,11,6,16,
    320,643,325,723,41,51,46,56,340,653,345,733,1122,21,31,26,
    36,648,330,728,335,642,649,61,71,66,76,658,350,738,355,644,
    652,1132,481,486,491,496,321,331,326,336,640,963,645,1043,501,506,
    511,516,361,371,366,376,660,973,665,1053,1442,521,526,531,536,341,
    351,346,356,968,650,1048,655,962,969,541,546,551,556,381,391,386,
    396,978,670,1058,675,964,972,1452,480,485,8,18,801,806,811,816,
    161,181,201,221,160,1283,180,1363,3,13,490,495,821,826,831,836,
    166,186,206,226,165,1293,185,1373,162,500,505,88,98,841,846,851,
    856,171,191,211,231,1288,170,1368,190,1282,169,83,93,510,515,861,
    866,871,876,176,196,216,236,1298,175,1378,195,164,1292,172]
  codes[s.val*(s.val-1)/2+r.val]?.getD 0

private def representative (r s : Fin 20) : Fin 5 :=
  Fin.ofNat 5 (symmetryCode r s)

private def relabel (r s : Fin 20) (i : Fin 10) : Fin 10 :=
  let h := symmetryCode r s / 5
  let a := i.val%5
  let c := (h/64 + (if h/32%2=1 then 5-a else a))%5
  let b := (i.val/5 + ((h%32) >>> a)%2)%2
  Fin.ofNat 10 (c+5*b)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem double_normalization (r s : Fin 20) (h : r < s) :
    Function.Injective (relabel r s) ∧
    ∀ i j, puncturedDouble 0 (secondHole (representative r s)) i j =
      puncturedDouble r s (relabel r s i) (relabel r s j) := by
  revert h
  fin_cases r <;> decide +revert +kernel

/-- Every choice of two missing edges in the balanced double pentagon
gives the seventeen-edge bound, regardless of how the root neighbors
attach to the ten residual vertices. -/
theorem degree_eleven_pentagon_double (ht : G.CliqueFree 3) (v : V) (dv : G.degree v = 11)
    (e : Fin 10 ↪ V) (range_eq : univ.map e = (G.neighborFinset v)ᶜ.erase v)
    (r s : Fin 20) (rs : r < s)
    (model : ∀ i j, puncturedDouble r s i j = true ↔ G.Adj (e i) (e j)) :
    ∃ c, loss G c ≤ 34 := by
  obtain ⟨inj,eq⟩ := double_normalization r s rs
  let f : Fin 10 ↪ Fin 10 := ⟨relabel r s,inj⟩
  let t := representative r s
  have full : univ.map f = univ := by
    ext j
    obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp f.injective) j
    simp [← hi]
  apply two_cut_certificate G ht v (f.trans e) (by rw [← map_map,full,range_eq])
    (puncturedDouble 0 (secondHole t)) (fun i j => (eq i j) ▸ model _ _)
    (firstCut t) (secondCut t) 2 17 (double_cut_cost t)
  have budget := double_internal_cost t
  rw [dv]
  omega

private def doublePair : Fin 20 ↪ Sym2 (Fin 10) where
  toFun h := s((doubleEdge h).1,(doubleEdge h).2)
  inj' := by decide

private def fiberIndex (i : Fin 10) : Fin 5 := Fin.ofNat 5 i.val

private theorem balanced_model {W : Type*} [Fintype W] (H : SimpleGraph W)
    (p : H →g SimpleGraph.cycleGraph 5) (two : ∀ i, Fintype.card {y : W // p y = i} = 2)
    (he : H.edgeFinset.card = 18) :
    ∃ (f : Fin 10 ≃ W) (r s : Fin 20), r < s ∧
      ∀ i j, puncturedDouble r s i j = true ↔ H.Adj (f i) (f j) := by
  classical
  let pair (i : Fin 10) := (fiberIndex i,Fin.ofNat 2 (i.val/5))
  have bij : Function.Bijective pair := by decide
  let fibers (i : Fin 5) := (Fintype.equivFinOfCardEq (two i)).symm
  let f := (Equiv.ofBijective pair bij).trans
    (((Equiv.sigmaEquivProd (Fin 5) (Fin 2)).symm.trans
      (Equiv.sigmaCongrRight fibers)).trans (Equiv.sigmaFiberEquiv p))
  have pos (i : Fin 10) : p (f i) = fiberIndex i := (fibers (fiberIndex i) (pair i).2).2
  let K := H.comap f
  have count : K.edgeFinset.card = 18 := (SimpleGraph.Iso.comap f H).card_edgeFinset_eq.trans he
  let L := univ.map doublePair
  have allPairs : ∀ i j : Fin 10,
      s(i,j) ∈ L ↔ (SimpleGraph.cycleGraph 5).Adj (fiberIndex i) (fiberIndex j) := by decide
  have sub : K.edgeFinset ⊆ L := by
    intro z hz
    induction z using Sym2.inductionOn with
    | _ i j =>
      apply (allPairs i j).mpr
      rw [← pos,← pos]
      exact p.map_rel (show H.Adj (f i) (f j) from SimpleGraph.mem_edgeFinset.mp hz)
  have countL : L.card = 20 := by simp [L]
  let M := univ.filter (fun h : Fin 20 => doublePair h ∉ K.edgeFinset)
  have diff : M.map doublePair = L \ K.edgeFinset := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      exact mem_sdiff.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,(mem_filter.mp hi).2⟩
    · intro hz
      obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_sdiff.mp hz).1
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩,rfl⟩
  have countM := congrArg Finset.card diff
  rw [card_map,card_sdiff_of_subset sub,countL,count] at countM
  obtain ⟨a,b,ab,hole⟩ := card_eq_two.mp countM
  obtain ⟨r,s,rs,holes⟩ : ∃ r s : Fin 20, r < s ∧ M = {r,s} := by
    rcases lt_or_gt_of_ne ab with lt | gt
    · exact ⟨a,b,lt,hole⟩
    · exact ⟨b,a,gt,hole.trans (pair_comm _ _)⟩
  rw [holes,map_insert,map_singleton] at diff
  have active : ∀ i j : Fin 10,
      ((i.val%5+1)%5 == j.val%5 || (j.val%5+1)%5 == i.val%5) = true ↔ s(i,j) ∈ L := by decide
  have rm : ∀ (h : Fin 20) (i j : Fin 10),
      ((i,j) == doubleEdge h || (j,i) == doubleEdge h) = true ↔ s(i,j) = doublePair h := by decide
  refine ⟨f,r,s,rs,?_⟩
  intro i j
  have eq := Finset.ext_iff.mp diff s(i,j)
  simp only [mem_insert,mem_singleton,mem_sdiff] at eq
  change puncturedDouble r s i j = true ↔ K.Adj i j
  rw [← SimpleGraph.mem_edgeSet,← SimpleGraph.mem_edgeFinset]
  rw [puncturedDouble,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff]
  have ar := rm r i j
  have as' := rm s i j
  have ac := active i j
  have inside := @sub s(i,j)
  cases h₁ : ((i,j) == doubleEdge r || (j,i) == doubleEdge r) <;>
    cases h₂ : ((i,j) == doubleEdge s || (j,i) == doubleEdge s) <;> grind

/-- If the ten-vertex residual maps to a five-cycle with two vertices
over each cycle vertex, the whole graph has a cut losing at most seventeen
edges. This also covers edge counts other than eighteen. -/
theorem degree_eleven_balanced_pentagon (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    (∃ p : H →g SimpleGraph.cycleGraph 5, ∀ i, Fintype.card {y : R // p y = i} = 2) →
    ∃ c, loss G c ≤ 34 := by
  classical
  intro R H hom
  by_cases he : H.edgeFinset.card = 18
  swap
  · exact degree_eleven_except_eighteen G ht hn v dv he
  obtain ⟨p,two⟩ := hom
  obtain ⟨f,r,s,rs,edges⟩ := balanced_model H p two he
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
  have cover : univ.map e = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact (f i).property
    · intro hx
      obtain ⟨i,hi⟩ := f.surjective ⟨x,hx⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  exact degree_eleven_pentagon_double G ht v dv e cover r s rs edges


-- The large fiber is at zero. The singleton is at distance one or two.
private def unevenLabel (far : Bool) : Fin 10 → Fin 5 :=
  if far then ![0,1,2,3,4,0,1,0,3,4] else ![0,1,2,3,4,0,0,2,3,4]

private def templateSize (far : Bool) := if far then 20 else 19

private def unevenEdges : (far : Bool) → Fin (templateSize far) → Fin 10 × Fin 10
  | false, i => (#[
    (0,1),(0,4),(0,9),(1,2),(1,5),(1,6),(1,7),(2,3),
    (2,8),(3,4),(3,7),(3,9),(4,5),(4,6),(4,8),(5,9),
    (6,9),(7,8),(8,9)] : Array (Fin 10 × Fin 10))[i.val]!
  | true, i => (#[
    (0,1),(0,4),(0,6),(0,9),(1,2),(1,5),(1,7),(2,3),
    (2,6),(2,8),(3,4),(3,9),(4,5),(4,7),(4,8),(5,6),
    (5,9),(6,7),(7,9),(8,9)] : Array (Fin 10 × Fin 10))[i.val]!

-- Required and excluded edges are encoded as bitmasks on the edge indices.
-- The two cuts work for every residual between these lower and upper graphs.
private structure CutWindow where
  first : Finset (Fin 10)
  second : Finset (Fin 10)
  required : ℕ
  excluded : ℕ
  deriving Inhabited

private def windowCount (far : Bool) := if far then 33 else 9

private def unevenWindow : (far : Bool) → Fin (windowCount far) → CutWindow
  | false, i => (#[
    ⟨{1,3,8},{1,4,7,9},380541,0⟩,⟨{1,3,8},{1,2,4,9},293877,0⟩,
    ⟨{0,1,3,5,8},{1,4,9},450542,0⟩,⟨{1,3,8},{1,2,4,7,9},523961,0⟩,
    ⟨{0,1,3,6,8},{1,4,9},487389,0⟩,⟨{0,2,5,6,8},{1,9},390205,512⟩,
    ⟨{1,4},{0,2,5,6,8},128315,2048⟩,⟨{0,2,3,5,6},{1,9},239807,16384⟩,
    ⟨{1,4},{0,2,3,5,6},244283,262144⟩] : Array CutWindow)[i.val]!
  | true, i => (#[
    ⟨{0,3,5,7,8},{4,9},1011363,0⟩,⟨{0,3,5,7,8},{4,9},392908,0⟩,
    ⟨{0,3,5,7},{4,6,9},958318,0⟩,⟨{0,5,7,8},{1,4,9},751085,0⟩,
    ⟨{0,5,7,8},{1,4,9},841983,0⟩,⟨{0,3,5,7},{4,6,9},765535,0⟩,
    ⟨{0,2,3,5,7},{2,4,9},374719,0⟩,⟨{0,3,5,7},{1,4,9},458361,0⟩,
    ⟨{0,2,3,5,7,8},{2,4,9},1046939,0⟩,⟨{0,5,7,8},{4,6,9},1041894,0⟩,
    ⟨{0,3,5,7},{1,4,9},482935,0⟩,⟨{0,2,3,5,7},{2,4,9},474110,0⟩,
    ⟨{0,2,5},{1,6,9},755611,8192⟩,⟨{1,4,6},{2,5,7},636881,8⟩,
    ⟨{0,2,7},{1,6,9},322524,4096⟩,⟨{0,3,5,7},{4,6,9},769837,0⟩,
    ⟨{0,5,7,8},{1,4,9},653805,0⟩,⟨{0,2,3,5,7,8},{2,4,9},899035,0⟩,
    ⟨{1,4},{0,2,3,5,7},669047,65536⟩,⟨{0,2,3,5,7,8},{2,4,9},884094,0⟩,
    ⟨{0,3,5,7},{4,6,9},261996,0⟩,⟨{0,5,7,8},{1,4,9},783609,0⟩,
    ⟨{0,3,5,7,8},{4,9},949932,0⟩,⟨{0,2,3,5,7},{2,4,9},506874,0⟩,
    ⟨{1,4,6},{2,5,7},130001,8⟩,⟨{0,3,5,7},{4,6,9},458573,0⟩,
    ⟨{0,2,5},{1,6,9},726972,8192⟩,⟨{0,2,3,5,7},{2,4,9},474079,0⟩,
    ⟨{0,5},{1,4,6,9},387367,128⟩,⟨{1,4},{0,2,3,5,7},669047,128⟩,
    ⟨{0,5},{1,4,6,9},638219,512⟩,⟨{1,4},{0,2,3,5,7},472311,524288⟩,
    ⟨{0,2,5,7,8},{2,4,9},1012222,0⟩] : Array CutWindow)[i.val]!

private def fitsWindow {n : ℕ} (D : Finset (Fin n)) (w : CutWindow) : Prop :=
  (∀ i ∈ D, w.required.testBit i.val = false) ∧
  (∀ i : Fin n, w.excluded.testBit i.val = true → i ∈ D)

private def aboveWindow {n : ℕ} (edges : Fin n → Fin 10 × Fin 10) (w : CutWindow)
    (i j : Fin 10) : Bool :=
  decide (∃ k : Fin n, w.excluded.testBit k.val = false ∧
    ((i,j) = edges k ∨ (j,i) = edges k))

private def chooseNear (i : Fin 19) : Fin 9 :=
  let a : Array ℕ := #[
    2,0,3,1,2,4,3,0,0,5,1,6,0,0,7,1,1,0,8]
  Fin.ofNat 9 (a[i.val]?.getD 0)

private def chooseFar (i j : Fin 20) : Fin 33 :=
  let a : Array ℕ := #[
    1,23,7,9,13,0,1,1,0,0,1,1,8,13,1,22,15,0,0,0,
    8,2,7,7,10,2,5,15,1,1,0,0,0,1,0,5,9,3,8,9,
    3,8,8,19,4,11,16,8,24,16,8,8,28,4,4,9,3,17,9,3,
    17,6,29,21,3,32,9,14,0,0,0,5,0,5,0,9,14,9,2,26,
    12,10,2,12,12,2,4,4,4,12,12,2,15,17,13,2,5,6,2,5,
    30,11,6,5,2,11,3,0,0,0,27,0,10,0,3,11,3,0,10,11,
    2,7,7,18,2,25,22,2,4,4,4,18,14,2,2,18,1,1,17,13,
    1,1,6,19,1,4,4,6,14,4,6,19,4,20,3,21,13,3,5,15,
    5,5,3,16,3,5,12,5,3,18,16,1,1,7,10,1,1,6,7,1,
    31,11,6,14,10,6,10,7,1,20]
  Fin.ofNat 33 (a[j.val*(j.val-1)/2+i.val]?.getD 0)

private theorem window_cover (far : Bool) (D : Finset (Fin (templateSize far)))
    (size : D.card = templateSize far - 18) :
    ∃ t, fitsWindow D (unevenWindow far t) := by
  cases far
  · obtain ⟨i,rfl⟩ := card_eq_one.mp size
    have all : ∀ i : Fin 19, fitsWindow {i} (unevenWindow false (chooseNear i)) := by
      unfold fitsWindow
      decide +kernel
    exact ⟨_,all i⟩
  · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp size
    have all : ∀ i j : Fin 20, i < j → fitsWindow {i,j} (unevenWindow true (chooseFar i j)) := by
      unfold fitsWindow
      decide +kernel
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨_,all i j lt⟩
    · rw [pair_comm]; exact ⟨_,all j i gt⟩

-- Branch on a required edge: every independent attachment omits one endpoint.
-- Stop a branch once its entire remaining vertex set fits the extension budget.
private def checkCharge {n : ℕ} (cost : Finset (Fin n) → ℕ) (k : ℕ) (S : Finset (Fin n)) :
    List (Fin n × Fin n) → Bool
  | [] => decide (cost S ≤ k)
  | e :: es =>
    if cost S ≤ k then true
    else if e.1 ∈ S ∧ e.2 ∈ S then
      checkCharge cost k (S.erase e.1) es && checkCharge cost k (S.erase e.2) es
    else checkCharge cost k S es

private theorem checked_charge {n : ℕ} (cost : Finset (Fin n) → ℕ) (k : ℕ)
    (mono : ∀ {A S}, A ⊆ S → cost A ≤ cost S) (A S : Finset (Fin n))
    (es : List (Fin n × Fin n)) (sub : A ⊆ S)
    (ind : ∀ e ∈ es, e.1 ∈ A → e.2 ∉ A) (ok : checkCharge cost k S es = true) :
    cost A ≤ k := by
  induction es generalizing S with
  | nil =>
    exact (mono sub).trans (of_decide_eq_true ok)
  | cons e es ih =>
    have rest : ∀ z ∈ es, z.1 ∈ A → z.2 ∉ A := fun z hz => ind z (List.mem_cons_of_mem _ hz)
    by_cases cap : cost S ≤ k
    · exact (mono sub).trans cap
    by_cases present : e.1 ∈ S ∧ e.2 ∈ S
    · simp only [checkCharge,if_neg cap,if_pos present,Bool.and_eq_true] at ok
      by_cases used : e.1 ∈ A
      · exact ih _ (subset_erase.mpr ⟨sub,ind _ (List.mem_cons_self) used⟩) rest ok.2
      · exact ih _ (subset_erase.mpr ⟨sub,used⟩) rest ok.1
    · simp only [checkCharge,if_neg cap,if_neg present] at ok
      exact ih S sub rest ok

private abbrev checkAttachments (w : CutWindow) :=
  checkCharge (fun S => attachmentCost S w.first + attachmentCost S w.second) 2

private theorem checked_attachment (w : CutWindow) (A S : Finset (Fin 10))
    (es : List (Fin 10 × Fin 10)) (sub : A ⊆ S)
    (ind : ∀ e ∈ es, e.1 ∈ A → e.2 ∉ A) (ok : checkAttachments w S es = true) :
    attachmentCost A w.first + attachmentCost A w.second ≤ 2 := by
  apply checked_charge _ 2 _ A S es sub ind ok
  intro X Y h
  have le (P : Finset (Fin 10)) : attachmentCost X P ≤ attachmentCost Y P := by
    apply min_le_min
    · exact card_le_card (inter_subset_inter_right h)
    · exact Nat.add_le_add_left (card_le_card (inter_subset_inter_right h)) _
  exact Nat.add_le_add (le _) (le _)

private def requiredEdges (far : Bool) (w : CutWindow) : List (Fin 10 × Fin 10) :=
  ((List.finRange (templateSize far)).filter (fun k => w.required.testBit k.val)).map (unevenEdges far)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem window_checked (far : Bool) (t : Fin (windowCount far)) :
    let w := unevenWindow far t
    checkAttachments w univ (requiredEdges far w) = true := by
  cases far <;> fin_cases t <;> decide +kernel

private theorem window_attachment (far : Bool) (t : Fin (windowCount far)) :
    let w := unevenWindow far t
    ∀ A : Finset (Fin 10),
      (∀ k : Fin (templateSize far), w.required.testBit k.val = true →
        (unevenEdges far k).1 ∈ A → (unevenEdges far k).2 ∉ A) →
      attachmentCost A w.first + attachmentCost A w.second ≤ 2 := by
  intro w A ind
  refine checked_attachment w A univ (requiredEdges far w) (subset_univ _) ?_ (window_checked far t)
  intro e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  exact ind k (List.mem_filter.mp hk).2

set_option maxHeartbeats 1200000 in
private theorem window_inside (far : Bool) (t : Fin (windowCount far)) :
    let w := unevenWindow far t
    let adj := aboveWindow (unevenEdges far) w
    modelLoss adj w.first + modelLoss adj w.second ≤ 26 := by
  cases far <;> fin_cases t <;> decide +kernel

private def unevenPair (far : Bool) : Fin (templateSize far) ↪ Sym2 (Fin 10) where
  toFun k := s((unevenEdges far k).1,(unevenEdges far k).2)
  inj' := by cases far <;> decide

private theorem uneven_labeled (ht : G.CliqueFree 3) (v : V) (dv : G.degree v = 11)
    (e : Fin 10 ↪ V) (range_eq : univ.map e = (G.neighborFinset v)ᶜ.erase v)
    (he : (G.comap e).edgeFinset.card = 18) (far : Bool)
    (allows : ∀ i j, G.Adj (e i) (e j) →
      (SimpleGraph.cycleGraph 5).Adj (unevenLabel far i) (unevenLabel far j)) :
    ∃ c, loss G c ≤ 34 := by
  classical
  let K := G.comap e
  let L := univ.map (unevenPair far)
  have allPairs : ∀ i j : Fin 10, s(i,j) ∈ L ↔
      (SimpleGraph.cycleGraph 5).Adj (unevenLabel far i) (unevenLabel far j) := by
    dsimp only [L]; cases far <;> decide
  have sub : K.edgeFinset ⊆ L := by
    intro z hz
    induction z using Sym2.inductionOn with
    | _ i j => exact (allPairs i j).mpr (allows i j (SimpleGraph.mem_edgeFinset.mp hz))
  let D := univ.filter (fun k => unevenPair far k ∉ K.edgeFinset)
  have missing : D.map (unevenPair far) = L \ K.edgeFinset := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hz
      exact mem_sdiff.mpr ⟨mem_map.mpr ⟨k,mem_univ _,rfl⟩,(mem_filter.mp hk).2⟩
    · intro hz
      obtain ⟨k,_,rfl⟩ := mem_map.mp (mem_sdiff.mp hz).1
      exact mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩,rfl⟩
  have count := congrArg Finset.card missing
  rw [card_map,card_sdiff_of_subset sub,show L.card = templateSize far by simp [L],he] at count
  obtain ⟨t,fit⟩ := window_cover far D count
  let w := unevenWindow far t
  let adj (i j : Fin 10) := decide (K.Adj i j)
  have model (i j : Fin 10) : adj i j = true ↔ G.Adj (e i) (e j) := decide_eq_true_iff
  have attachment (A : Finset (Fin 10)) (ind : ∀ i ∈ A, ∀ j ∈ A, adj i j = false) :
      attachmentCost A w.first + attachmentCost A w.second ≤ 2 := by
    apply window_attachment far t A
    intro k required hi hj
    have no := ind _ hi _ hj
    have absent : k ∈ D := mem_filter.mpr ⟨mem_univ _,fun hk => by
      have h : adj (unevenEdges far k).1 (unevenEdges far k).2 = true :=
        (model _ _).mpr (SimpleGraph.mem_edgeFinset.mp hk)
      simp [no] at h⟩
    exact Bool.noConfusion (required.symm.trans (fit.1 k absent))
  have locate : ∀ (k : Fin (templateSize far)) (i j : Fin 10), s(i,j) = unevenPair far k →
      (i,j) = unevenEdges far k ∨ (j,i) = unevenEdges far k := by
    cases far <;> decide
  have unit (i j : Fin 10) : (adj i j).toNat ≤ (aboveWindow (unevenEdges far) w i j).toNat := by
    by_cases edge : K.Adj i j
    · have hz : s(i,j) ∈ K.edgeFinset := SimpleGraph.mem_edgeFinset.mpr edge
      obtain ⟨k,_,hk⟩ := mem_map.mp (sub hz)
      have used : k ∉ D := fun absent => (mem_filter.mp absent).2 (hk ▸ hz)
      have enabled : w.excluded.testBit k.val = false := by
        cases h : w.excluded.testBit k.val
        · rfl
        · exact False.elim (used (fit.2 k h))
      have yes : aboveWindow (unevenEdges far) w i j = true :=
        decide_eq_true ⟨k,enabled,locate k i j hk.symm⟩
      simp [adj,edge,yes]
    · simp [adj,edge]
  have internal (P : Finset (Fin 10)) :
      modelLoss adj P ≤ modelLoss (aboveWindow (unevenEdges far) w) P := by
    have square (S : Finset (Fin 10)) := sum_le_sum (s := S) (fun i _ =>
      sum_le_sum (s := S) (fun j _ => unit i j))
    exact Nat.add_le_add (square P) (square Pᶜ)
  apply two_cut_certificate G ht v e range_eq adj model w.first w.second 2 17 attachment
  have total := (Nat.add_le_add (internal w.first) (internal w.second)).trans (window_inside far t)
  rw [dv]
  omega

private def distant (a b : Fin 5) : Bool := decide ((b-a).val = 2 ∨ (b-a).val = 3)

private def orientedLabel (a b : Fin 5) (i : Fin 10) : Fin 5 :=
  let c := unevenLabel (distant a b) i
  if (b-a).val ≤ 2 then a+c else a-c

/-- A surjective pentagon homomorphism with fiber sizes three, one, two,
two, two, in any cyclic order, gives the seventeen-edge cut bound. -/
theorem degree_eleven_uneven_pentagon (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    (∃ (p : H →g SimpleGraph.cycleGraph 5) (a b : Fin 5), a ≠ b ∧ ∀ j,
      Fintype.card {y : R // p y = j} = (if j = a then 3 else if j = b then 1 else 2)) →
    ∃ c, loss G c ≤ 34 := by
  classical
  intro R H hom
  by_cases he : H.edgeFinset.card = 18
  swap
  · exact degree_eleven_except_eighteen G ht hn v dv he
  obtain ⟨p,a,b,ab,hcard⟩ := hom
  have sizes : ∀ a b : Fin 5, a ≠ b → ∀ j,
      Fintype.card {i : Fin 10 // orientedLabel a b i = j} =
      (if j = a then 3 else if j = b then 1 else 2) := by decide
  have rotate : ∀ (a b : Fin 5) (i j : Fin 10),
      (SimpleGraph.cycleGraph 5).Adj (orientedLabel a b i) (orientedLabel a b j) →
      (SimpleGraph.cycleGraph 5).Adj (unevenLabel (distant a b) i) (unevenLabel (distant a b) j) := by
    decide
  let fibers (j : Fin 5) : {i // orientedLabel a b i = j} ≃ {y // p y = j} :=
    Fintype.equivOfCardEq ((sizes a b ab j).trans (hcard j).symm)
  let f := (Equiv.sigmaFiberEquiv (orientedLabel a b)).symm.trans
    ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaFiberEquiv p))
  have pos (i : Fin 10) : p (f i) = orientedLabel a b i :=
    (fibers (orientedLabel a b i) ⟨i,rfl⟩).2
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
  have cover : univ.map e = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact (f i).property
    · intro hx
      obtain ⟨i,hi⟩ := f.surjective ⟨x,hx⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  apply uneven_labeled G ht v dv e cover ((SimpleGraph.Iso.comap f H).card_edgeFinset_eq.trans he)
    (distant a b)
  intro i j edge
  apply rotate
  rw [← pos,← pos]
  exact p.map_rel (show H.Adj (f i) (f j) from edge)


-- One representative per cyclic order up to rotation and reflection.
private def profileWidth (t : Fin 16) : Fin 5 → ℕ :=
  (#[
    ![1,1,1,2,5],![1,1,2,2,4],![1,1,3,2,3],![1,2,1,3,3],
    ![1,2,1,2,4],![1,1,1,3,4],![1,1,2,3,3],![1,1,2,4,2],
    ![2,2,2,2,2],![1,2,2,2,3],![1,2,2,3,2],![1,1,1,1,6],
    ![1,1,2,1,5],![1,1,3,1,4],![1,2,2,1,4],![1,2,3,1,3]] : Array (Fin 5 → ℕ))[t.val]!

private def profileLabel (t : Fin 16) : Fin 10 → Fin 5 :=
  (#[
    ![0,1,2,3,3,4,4,4,4,4],![0,1,2,2,3,3,4,4,4,4],
    ![0,1,2,2,2,3,3,4,4,4],![0,1,1,2,3,3,3,4,4,4],
    ![0,1,1,2,3,3,4,4,4,4],![0,1,2,3,3,3,4,4,4,4],
    ![0,1,2,2,3,3,3,4,4,4],![0,1,2,2,3,3,3,3,4,4],
    ![0,0,1,1,2,2,3,3,4,4],![0,1,1,2,2,3,3,4,4,4],
    ![0,1,1,2,2,3,3,3,4,4],![0,1,2,3,4,4,4,4,4,4],
    ![0,1,2,2,3,4,4,4,4,4],![0,1,2,2,2,3,4,4,4,4],
    ![0,1,1,2,2,3,4,4,4,4],![0,1,1,2,2,2,3,4,4,4]] : Array (Fin 10 → Fin 5))[t.val]!

private def orient (r : Fin 10) (j : Fin 5) : Fin 5 :=
  if r.val < 5 then Fin.ofNat 5 r.val + j else Fin.ofNat 5 r.val - j

private def layout (t : Fin 16) (r : Fin 10) (i : Fin 10) : Fin 5 :=
  if r.val < 5 then profileLabel t i - Fin.ofNat 5 r.val else Fin.ofNat 5 r.val - profileLabel t i

private def profileGraph (t : Fin 16) := (SimpleGraph.cycleGraph 5).comap (profileLabel t)

-- Rank the positions of the four separators among the nine gaps. Each
-- entry selects the profile and the orientation, both checked below.
private def profileCode (a b c d : ℕ) : ℕ :=
  let table : Array ℕ := #[
    11,0,12,140,128,5,1,4,71,13,14,132,141,129,133,117,6,3,
    118,2,9,74,63,122,70,109,15,111,143,137,67,61,50,134,69,112,
    7,116,113,102,10,106,95,121,66,97,90,105,89,8,73,62,57,58,
    65,108,36,46,35,41,47,84,42,138,68,60,49,54,55,64,27,16,
    28,124,21,17,20,29,30,125,101,22,19,18,25,79,93,31,127,77,
    96,23,100,86,26,159,81,154,153,78,92,52,51,148,76,43,32,44,
    37,33,45,85,38,34,157,80,39,150,145,156,59,48,53,149,144,75]
  table[a+(a+b+1).choose 2+(a+b+c+2).choose 3+(a+b+c+d+3).choose 4]?.getD 0

private theorem profile_lookup (a b c d e : Fin 6)
    (total : a.val+b.val+c.val+d.val+e.val=5) :
    let code := profileCode a.val b.val c.val d.val
    ∀ j, (![a.val+1,b.val+1,c.val+1,d.val+1,e.val+1] : Fin 5 → ℕ) j =
      profileWidth (Fin.ofNat 16 code) (orient (Fin.ofNat 10 (code/16)) j) := by
  revert total
  fin_cases a <;> decide +revert +kernel

private def smallProfile (t : Fin 5) : Fin 16 := ⟨t.val,by omega⟩

private def holeEnds (t : Fin 5) (h : Fin 19) : Fin 10 × Fin 10 :=
  let rows : Array (Array (Fin 10 × Fin 10)) := #[
    #[
    (0,1),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(2,3),
    (2,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),
    (4,7),(4,8),(4,9)],
    #[
    (0,1),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(2,4),
    (2,5),(3,4),(3,5),(4,6),(4,7),(4,8),(4,9),(5,6),
    (5,7),(5,8),(5,9)],
    #[
    (0,1),(0,7),(0,8),(0,9),(1,2),(1,3),(1,4),(2,5),
    (2,6),(3,5),(3,6),(4,5),(4,6),(5,7),(5,8),(5,9),
    (6,7),(6,8),(6,9)],
    #[
    (0,1),(0,2),(0,7),(0,8),(0,9),(1,3),(2,3),(3,4),
    (3,5),(3,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),
    (6,7),(6,8),(6,9)]]
  (rows[t.val]?.getD #[])[h.val]?.getD (0,0)

private def smallCuts (t : Fin 5) (h : Fin 19) : CutWindow :=
  let rows : Array (Array CutWindow) := #[
    #[
    ⟨{0,1,3,4},{0,1,3,4},0,0⟩,⟨{0,1,3,4},{0,1,3,4},0,0⟩,⟨{0,1,3,4},{0,1,3,4},0,0⟩,
    ⟨{0,1,3,4},{0,1,3,4},0,0⟩,⟨{0,1,3,4},{0,1,3,4},0,0⟩,⟨{0,1,3,4},{0,1,3,4},0,0⟩,
    ⟨{1,2,5,6,7,8,9},{1,2,5,6,7,8,9},0,0⟩,⟨{0,1,3,4},{1,5,6,7,8,9},0,0⟩,⟨{0,1,3,4},{1,5,6,7,8,9},0,0⟩,
    ⟨{0,3,4},{2,5,6,7,8,9},0,0⟩,⟨{0,3,4},{2,5,6,7,8,9},0,0⟩,⟨{0,3,4},{2,5,6,7,8,9},0,0⟩,
    ⟨{0,3,4},{2,5,6,7,8,9},0,0⟩,⟨{0,3,4},{2,5,6,7,8,9},0,0⟩,⟨{0,3,4},{2,5,6,7,8,9},0,0⟩,
    ⟨{0,3,4},{2,5,6,7,8,9},0,0⟩,⟨{0,3,4},{2,5,6,7,8,9},0,0⟩,⟨{0,3,4},{2,5,6,7,8,9},0,0⟩,
    ⟨{0,3,4},{2,5,6,7,8,9},0,0⟩],
    #[
    ⟨{0,1,4,5},{0,1,4,5},0,0⟩,⟨{0,1,4,5},{0,1,4,5},0,0⟩,⟨{0,1,4,5},{0,1,4,5},0,0⟩,
    ⟨{0,1,4,5},{0,1,4,5},0,0⟩,⟨{0,1,4,5},{0,1,4,5},0,0⟩,⟨{0,1,4,5},{0,1,4,5},0,0⟩,
    ⟨{0,1,4,5},{0,1,4,5},0,0⟩,⟨{0,1,4,5},{1,3,6,7,8,9},0,0⟩,⟨{0,1,4,5},{1,3,6,7,8,9},0,0⟩,
    ⟨{0,1,4,5},{1,2,6,7,8,9},0,0⟩,⟨{0,1,4,5},{1,2,6,7,8,9},0,0⟩,⟨{0,4,5},{2,6,7,8,9},0,0⟩,
    ⟨{0,4,5},{2,6,7,8,9},0,0⟩,⟨{0,4,5},{2,6,7,8,9},0,0⟩,⟨{0,4,5},{2,6,7,8,9},0,0⟩,
    ⟨{0,4,5},{2,6,7,8,9},0,0⟩,⟨{0,4,5},{2,6,7,8,9},0,0⟩,⟨{0,4,5},{2,6,7,8,9},0,0⟩,
    ⟨{0,4,5},{2,6,7,8,9},0,0⟩],
    #[
    ⟨{0,1,5,6},{0,1,5,6},0,0⟩,⟨{0,1,5,6},{0,1,5,6},0,0⟩,⟨{0,1,5,6},{0,1,5,6},0,0⟩,
    ⟨{0,1,5,6},{0,1,5,6},0,0⟩,⟨{0,1,5,6},{0,1,5,6},0,0⟩,⟨{0,1,5,6},{0,1,5,6},0,0⟩,
    ⟨{0,1,5,6},{0,1,5,6},0,0⟩,⟨{1,5,6},{1,3,4,7,8,9},0,0⟩,⟨{1,5,6},{1,3,4,7,8,9},0,0⟩,
    ⟨{1,5,6},{1,2,4,7,8,9},0,0⟩,⟨{1,5,6},{1,2,4,7,8,9},0,0⟩,⟨{1,5,6},{1,2,3,7,8,9},0,0⟩,
    ⟨{1,5,6},{1,2,3,7,8,9},0,0⟩,⟨{0,5,6},{0,2,3,4,8,9},0,0⟩,⟨{0,5,6},{0,2,3,4,7,9},0,0⟩,
    ⟨{0,5,6},{0,2,3,4,7,8},0,0⟩,⟨{0,5,6},{0,2,3,4,8,9},0,0⟩,⟨{0,5,6},{0,2,3,4,7,9},0,0⟩,
    ⟨{0,5,6},{0,2,3,4,7,8},0,0⟩],
    #[
    ⟨{0,3,4},{2,3,7,8,9},0,0⟩,⟨{0,3,4},{1,3,7,8,9},0,0⟩,⟨{0,1,4,5,6},{0,3,7},0,0⟩,
    ⟨{0,1,4,5,6},{0,3,8},0,0⟩,⟨{0,1,4,5,6},{0,3,9},0,0⟩,⟨{0,3,4},{1,3,7,8,9},0,0⟩,
    ⟨{0,3,4},{2,3,7,8,9},0,0⟩,⟨{0,3,4},{1,3,7,8,9},0,0⟩,⟨{0,3,5},{1,3,7,8,9},0,0⟩,
    ⟨{0,3,6},{1,3,7,8,9},0,0⟩,⟨{0,3,5},{1,3,7,8,9},0,0⟩,⟨{0,3,5},{1,3,7,8,9},0,0⟩,
    ⟨{0,3,5},{1,3,7,8,9},0,0⟩,⟨{0,3,4},{1,3,7,8,9},0,0⟩,⟨{0,3,4},{1,3,7,8,9},0,0⟩,
    ⟨{0,3,4},{1,3,7,8,9},0,0⟩,⟨{0,3,4},{1,3,7,8,9},0,0⟩,⟨{0,3,4},{1,3,7,8,9},0,0⟩,
    ⟨{0,3,4},{1,3,7,8,9},0,0⟩],
    #[
    ⟨{0,3,4},{1,3,6,7,8,9},0,0⟩]]
  (rows[t.val]!)[if t.val=4 then 0 else h.val]!

private def holeSet (t : Fin 5) (h : Fin 19) : Finset (Sym2 (Fin 10)) :=
  if t.val = 4 then ∅ else {s((holeEnds t h).1,(holeEnds t h).2)}

private def smallAdj (t : Fin 5) (h : Fin 19) (i j : Fin 10) : Bool :=
  decide ((SimpleGraph.cycleGraph 5).Adj (profileLabel (smallProfile t) i)
    (profileLabel (smallProfile t) j) ∧ s(i,j) ∉ holeSet t h)

private def presentPairs {n : ℕ} (adj : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j) && adj i j).map fun j => (i,j)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
private theorem small_cut_checks (t : Fin 5) (h : Fin 19) :
    let w := smallCuts t h
    let adj := smallAdj t h
    checkAttachments w univ (presentPairs adj) = true ∧ modelLoss adj w.first + modelLoss adj w.second ≤ 16 := by
  fin_cases t <;> decide +revert +kernel

private def profileEdges (t : Fin 16) : Finset (Sym2 (Fin 10)) :=
  ((univ : Finset (Fin 10 × Fin 10)).filter (fun z => (SimpleGraph.cycleGraph 5).Adj
    (profileLabel t z.1) (profileLabel t z.2))).image (fun z => s(z.1,z.2))

private theorem profile_mem (t : Fin 16) (i j : Fin 10) :
    s(i,j) ∈ profileEdges t ↔ (profileGraph t).Adj i j := by
  constructor
  · intro z
    obtain ⟨⟨x,y⟩,h,eq⟩ := mem_image.mp z
    have xy : (profileGraph t).Adj x y := (mem_filter.mp h).2
    change s(x,y) = s(i,j) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact xy
    · exact xy.symm
  · exact fun h => mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

private theorem profile_edges_eq (t : Fin 16) [Fintype (profileGraph t).edgeSet] :
    (profileGraph t).edgeFinset = profileEdges t := by
  ext z
  induction z using Sym2.inductionOn with
  | _ i j => exact (SimpleGraph.mem_edgeFinset.trans ((profileGraph t).mem_edgeSet)).trans (profile_mem t i j).symm

private theorem small_model (t : Fin 5) (K : SimpleGraph (Fin 10))
    (sub : K ≤ profileGraph (smallProfile t)) (he : K.edgeFinset.card = 18) :
    ∃ h : Fin 19, ∀ i j, smallAdj t h i j = true ↔ K.Adj i j := by
  classical
  let T := profileGraph (smallProfile t)
  let D := profileEdges (smallProfile t) \ K.edgeFinset
  have subset : K.edgeFinset ⊆ profileEdges (smallProfile t) :=
    (SimpleGraph.edgeFinset_mono sub).trans (profile_edges_eq _).le
  have template : ∀ z : Fin 5, (profileEdges (smallProfile z)).card =
      (if z.val = 4 then 18 else 19) := by decide +kernel
  have count : D.card = (if t.val = 4 then 18 else 19) - 18 := by
    rw [card_sdiff_of_subset subset,he,template]
  obtain ⟨h,holes⟩ : ∃ h : Fin 19, D = holeSet t h := by
    by_cases full : t.val = 4
    · refine ⟨0,?_⟩
      simpa [holeSet,full] using card_eq_zero.mp (by simpa [full] using count : D.card = 0)
    · obtain ⟨z,hz⟩ := card_eq_one.mp (by simpa [full] using count : D.card = 1)
      have member : z ∈ profileEdges (smallProfile t) := (mem_sdiff.mp (show z ∈ D from hz ▸ mem_singleton_self _)).1
      have cover : ∀ a : Fin 5, a.val ≠ 4 → ∀ z ∈ profileEdges (smallProfile a),
          ∃ h : Fin 19, {z} = holeSet a h := by decide +kernel
      obtain ⟨h,eq⟩ := cover t full z member
      exact ⟨h,hz.trans eq⟩
  refine ⟨h,fun i j => ?_⟩
  have inT : s(i,j) ∈ profileEdges (smallProfile t) ↔ T.Adj i j := profile_mem _ _ _
  have inK : s(i,j) ∈ K.edgeFinset ↔ K.Adj i j := SimpleGraph.mem_edgeFinset.trans K.mem_edgeSet
  have diff : s(i,j) ∈ holeSet t h ↔ s(i,j) ∈ profileEdges (smallProfile t) ∧ s(i,j) ∉ K.edgeFinset := by
    rw [← holes]; exact mem_sdiff
  unfold smallAdj
  rw [decide_eq_true_iff]
  change (T.Adj i j ∧ _) ↔ K.Adj i j
  have := @subset s(i,j)
  rw [← inT,← inK,diff]
  tauto

private theorem fiber_profile {W : Type*} [Fintype W] (p : W → Fin 5) (surj : Function.Surjective p)
    (ten : Fintype.card W = 10) :
    ∃ t r, ∀ j, Fintype.card {y : W // p y = j} = profileWidth t (orient r j) := by
  classical
  let n (j : Fin 5) := Fintype.card {y : W // p y = j}
  have pos (j : Fin 5) : 0 < n j := by
    obtain ⟨y,h⟩ := surj j
    exact Fintype.card_pos_iff.mpr ⟨⟨y,h⟩⟩
  have mass : ∑ j, n j = 10 := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv p)).trans ten
  have expand : ∀ f : Fin 5 → ℕ, (∑ j, f j) = f 0+f 1+f 2+f 3+f 4 := by
    intro f
    rw [show (univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
    simp [Nat.add_assoc]
  rw [expand] at mass
  have hs0 := pos 0
  have hs1 := pos 1
  have hs2 := pos 2
  have hs3 := pos 3
  have hs4 := pos 4
  have bound (j : Fin 5) : n j - 1 < 6 := by
    have hs : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
    rcases hs j with rfl | rfl | rfl | rfl | rfl <;> omega
  let x (j : Fin 5) : Fin 6 := ⟨n j - 1,bound j⟩
  have hv (j : Fin 5) : (x j).val+1 = n j := by dsimp only [x]; have := pos j; omega
  have total : (x 0).val+(x 1).val+(x 2).val+(x 3).val+(x 4).val=5 := by
    dsimp only [x]; omega
  have eq := profile_lookup (x 0) (x 1) (x 2) (x 3) (x 4) total
  have pack : (![(x 0).val+1,(x 1).val+1,(x 2).val+1,(x 3).val+1,(x 4).val+1] : Fin 5 → ℕ) = n := by
    funext j; fin_cases j <;> apply hv
  dsimp only at eq
  rw [pack] at eq
  exact ⟨_,_,eq⟩

-- Relabel the ten vertices by the contiguous fibers of their cyclic profile.
private theorem label_profile {W : Type*} [Fintype W] (H : SimpleGraph W)
    (p : H →g SimpleGraph.cycleGraph 5) (t : Fin 16) (r : Fin 10)
    (mass : ∀ j, Fintype.card {y : W // p y = j} = profileWidth t (orient r j)) :
    ∃ f : Fin 10 ≃ W, H.comap f ≤ profileGraph t := by
  classical
  have sizes : ∀ (t : Fin 16) (r : Fin 10) (j : Fin 5),
      Fintype.card {i : Fin 10 // layout t r i = j} = profileWidth t (orient r j) := by decide +kernel
  let fibers (j : Fin 5) : {i // layout t r i = j} ≃ {y // p y = j} :=
    Fintype.equivOfCardEq ((sizes t r j).trans (mass j).symm)
  let f := (Equiv.sigmaFiberEquiv (layout t r)).symm.trans
    ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaFiberEquiv p))
  have pos (i : Fin 10) : p (f i) = layout t r i := (fibers (layout t r i) ⟨i,rfl⟩).2
  have sub : H.comap f ≤ profileGraph t := by
    have rotate : ∀ (r : Fin 10) (i j : Fin 5), (SimpleGraph.cycleGraph 5).Adj i j →
        (SimpleGraph.cycleGraph 5).Adj (orient r i) (orient r j) := by decide
    have inverse : ∀ (t : Fin 16) (r : Fin 10) (i : Fin 10), orient r (layout t r i) = profileLabel t i := by decide +kernel
    intro i j h
    have edge := rotate r _ _ (p.map_rel (show H.Adj (f i) (f j) from h))
    rw [pos,pos,inverse,inverse] at edge
    exact edge
  exact ⟨f,sub⟩

private theorem classified_pentagon_eighteen (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 18 → ∀ p : H →g SimpleGraph.cycleGraph 5, Function.Surjective p →
    let n (j : Fin 5) := Fintype.card {y : R // p y = j}
    (∃ c, loss G c ≤ 30) ∨ (∑ j, n j * n (j+1)) = 21 ∨
      (∀ j, n j = 2) ∨ ∃ a b : Fin 5, a ≠ b ∧ ∀ j, n j = (if j=a then 3 else if j=b then 1 else 2) := by
  classical
  intro R H he p surj n
  have ten : Fintype.card R = 10 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  obtain ⟨t,r,mass⟩ := fiber_profile p surj ten
  by_cases big : 5 ≤ t.val ∧ t.val < 8
  · right; left
    dsimp only [n]
    simp_rw [mass]
    have known : ∀ (t : Fin 16) (r : Fin 10), 5 ≤ t.val ∧ t.val < 8 →
        (∑ j : Fin 5, profileWidth t (orient r j) * profileWidth t (orient r (j+1))) = 21 := by decide +kernel
    exact known t r big
  by_cases balanced : t.val = 8
  · have all : ∀ j, profileWidth 8 j = 2 := by decide
    have eq : t = 8 := Fin.ext balanced
    exact Or.inr (Or.inr (Or.inl (fun j => (mass j).trans (eq ▸ all _))))
  by_cases uneven : t.val = 9 ∨ t.val = 10
  · have all : ∀ (t : Fin 16) (r : Fin 10), t.val = 9 ∨ t.val = 10 →
        ∃ a b : Fin 5, a ≠ b ∧ ∀ j, profileWidth t (orient r j) =
          (if j=a then 3 else if j=b then 1 else 2) := by decide +kernel
    obtain ⟨a,b,ab,eq⟩ := all t r uneven
    exact Or.inr (Or.inr (Or.inr ⟨a,b,ab,fun j => (mass j).trans (eq j)⟩))
  obtain ⟨f,sub⟩ := label_profile H p t r mass
  let K := H.comap f
  have count : K.edgeFinset.card = 18 := (SimpleGraph.Iso.comap f H).card_edgeFinset_eq.trans he
  have small : t.val < 5 := by
    by_contra! ns
    have last : 11 ≤ t.val := by omega
    have thin : ∀ t : Fin 16, 11 ≤ t.val → (profileEdges t).card < 18 := by decide +kernel
    have bound := card_le_card (SimpleGraph.edgeFinset_mono sub)
    rw [count,profile_edges_eq] at bound
    exact (thin t last).not_ge bound
  let typ : Fin 5 := ⟨t.val,small⟩
  obtain ⟨h,model⟩ := small_model typ K sub count
  let w := smallCuts typ h
  let adj := smallAdj typ h
  obtain ⟨checked,internal⟩ := small_cut_checks typ h
  have cap (A : Finset (Fin 10)) (ind : ∀ i ∈ A, ∀ j ∈ A, adj i j = false) :
      attachmentCost A w.first + attachmentCost A w.second ≤ 2 := by
    apply checked_attachment w A univ (presentPairs adj) (subset_univ _)
    · intro e incl
      obtain ⟨i,_,row⟩ := List.mem_flatMap.mp incl
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp row
      intro hi ha
      have yes := (List.mem_filter.mp hj).2
      simp only [Bool.and_eq_true] at yes
      exact Bool.noConfusion (yes.2.symm.trans (ind i hi j ha))
    · exact checked
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
  have cover : univ.map e = R := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      exact (f i).property
    · intro hy
      obtain ⟨i,hi⟩ := f.surjective ⟨y,hy⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  left
  apply two_cut_certificate G ht v e cover adj model w.first w.second 2 15 cap
  rw [dv]
  change modelLoss adj w.first + modelLoss adj w.second ≤ 16 at internal
  omega

/-- In the degree-eleven case, a pentagon homomorphism of the residual gives
the required cut unless its complete five-part template has exactly 21 edges. -/
theorem degree_eleven_pentagon_capacity (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    ∀ p : H →g SimpleGraph.cycleGraph 5,
      (∃ c, loss G c ≤ 34) ∨
      (∑ j : Fin 5, Fintype.card {y : R // p y = j} * Fintype.card {y : R // p y = j+1}) = 21 := by
  classical
  intro R H p
  by_cases he : H.edgeFinset.card = 18
  swap
  · exact Or.inl (degree_eleven_except_eighteen G ht hn v dv he)
  by_cases surj : Function.Surjective p
  swap
  · unfold Function.Surjective at surj
    push Not at surj
    obtain ⟨z,avoids⟩ := surj
    have color : ∀ z : Fin 5, ∃ c : Fin 5 → Fin 2,
        ∀ i j, i ≠ z → j ≠ z → (SimpleGraph.cycleGraph 5).Adj i j → c i ≠ c j := by decide +kernel
    obtain ⟨c,hc⟩ := color z
    exact Or.inl (degree_eleven_bipartite_residual G ht hn v dv
      ⟨SimpleGraph.Coloring.mk (fun y => c (p y)) (fun {x y} h => hc _ _ (avoids x) (avoids y) (p.map_rel h))⟩)
  rcases classified_pentagon_eighteen G ht hn v dv he p surj with cut | full | balanced | uneven
  · obtain ⟨c,hc⟩ := cut
    exact Or.inl ⟨c,by omega⟩
  · exact Or.inr full
  · exact Or.inl (degree_eleven_balanced_pentagon G ht hn v dv ⟨p,balanced⟩)
  · exact Or.inl (degree_eleven_uneven_pentagon G ht hn v dv ⟨p,uneven⟩)

/-- At eighteen residual edges, a pentagon homomorphism with two distinct
singleton fibers and template capacity at most twenty gives a cut losing
at most fifteen edges in the original graph. -/
theorem degree_eleven_pentagon_two_singletons (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 18 → ∀ p : H →g SimpleGraph.cycleGraph 5, Function.Surjective p →
    let n (j : Fin 5) := Fintype.card {y : R // p y = j}
    (∑ j, n j * n (j+1)) ≤ 20 →
    (∃ i j : Fin 5, i ≠ j ∧ n i = 1 ∧ n j = 1) → ∃ c, loss G c ≤ 30 := by
  classical
  intro R H he p surj n cap singles
  obtain ⟨i,j,ij,si,sj⟩ := singles
  rcases classified_pentagon_eighteen G ht hn v dv he p surj with cut | full | balanced | uneven
  · exact cut
  · change (∑ j, n j * n (j+1)) = 21 at full
    omega
  · have hi : n i = 2 := balanced i
    omega
  · obtain ⟨a,b,_,eq⟩ := uneven
    have one (k : Fin 5) (h : n k = 1) : k = b := by
      have hk : n k = _ := eq k
      rw [h] at hk
      by_contra ne
      by_cases ka : k = a <;> simp [ka,ne] at hk
    exact False.elim (ij ((one i si).trans (one j sj).symm))


-- Each twenty-one-edge template has eighteen present edges in the residual.
-- The edge indices, cut sides, and obstruction masks below are witnesses:
-- their coverage, attachment bounds, and internal costs are checked in Lean.
private def largeProfile (t : Fin 3) : Fin 16 := ⟨5 + t.val,by omega⟩

private def largeEdge (t : Fin 3) (k : Fin 21) : Fin 10 × Fin 10 :=
  let rows : Array (Array (Fin 10 × Fin 10)) := #[
    #[
    (0,1),(0,6),(0,7),(0,8),(0,9),(1,2),(2,3),(2,4),
    (2,5),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),
    (4,9),(5,6),(5,7),(5,8),(5,9)],
    #[
    (0,1),(0,7),(0,8),(0,9),(1,2),(1,3),(2,4),(2,5),
    (2,6),(3,4),(3,5),(3,6),(4,7),(4,8),(4,9),(5,7),
    (5,8),(5,9),(6,7),(6,8),(6,9)],
    #[
    (0,1),(0,8),(0,9),(1,2),(1,3),(2,4),(2,5),(2,6),
    (2,7),(3,4),(3,5),(3,6),(3,7),(4,8),(4,9),(5,8),
    (5,9),(6,8),(6,9),(7,8),(7,9)]]
  (rows[t.val]!)[k.val]!

private structure GuardedCuts where
  first : Finset (Fin 10)
  second : Finset (Fin 10)
  -- If an attachment costs more than two across the cuts, it contains both
  -- endpoints of every edge in at least one of these masks.
  guards : List ℕ
  deriving Inhabited

private def largeCuts (t : Fin 3) (s : Fin 7) : GuardedCuts :=
  let rows : Array (Array GuardedCuts) := #[
    #[
    ⟨{0,3,4,5},{0,2,6},[
      1,4,8,16,64,128,256,514,8194,8704,131074,131584,
      139264,279552,559104,1118208,52224,87040,104448]⟩,
    ⟨{0,2,3},{2,6,7,8,9},[
      2,4,8,16,32,128,256,576,1088,1536,2112,2560,
      3072,4160,4608,5120,6144,57344,90112,106496,114688,917504,1441792,1703936,
      1835008]⟩,
    ⟨{0,3,5},{6,7,8,9},[
      1,32,6,10,12,18,20,24,514,1028,1536,2056,
      2560,3072,4112,4608,5120,6144,131074,131584,262148,263168,393216,524296,
      526336,655360,786432,1048592,1052672,1179648,1310720,1572864,448,57344,90112,106496,
      114688]⟩,
    ⟨{0,3,4,5},{6,7,8,9},[
      32,6,10,12,18,20,24,514,1028,1536,2056,2560,
      3072,4112,4608,5120,6144,8194,8704,16388,17408,24576,32776,34816,
      40960,49152,65552,69632,73728,81920,98304,131074,131584,139264,262148,263168,
      278528,393216,524296,526336,557056,655360,786432,1048592,1052672,1114112,1179648,1310720,
      1572864]⟩,
    ⟨{3,4},{2,6,7,8,9},[
      192,576,1088,1536,2112,2560,3072,4160,4608,5120,6144,8320,
      8704,16512,17408,24576,32896,34816,40960,49152,65664,69632,73728,81920,
      98304,917504,1441792,1703936,1835008,15,23,27,29,39,43,45,
      51,53,57,131086,131094,131098,131334,131338,131346,262172,262412,262420,
      393504,524568,655648,786720,1179936,1311008,1573152]⟩,
    ⟨{4,5},{2,6,7,8,9},[
      384,8320,16512,24576,32896,40960,49152,65664,73728,81920,98304,131328,
      139264,262400,278528,393216,524544,557056,655360,786432,1048832,1114112,1179648,1310720,
      1572864,3584,5632,6656,7168,15,23,27,29,39,43,45,
      51,53,57,526,534,538,582,586,594,1052,1100,1108,
      1632,2136,2656,3168,4704,5216,6240]⟩,
    ⟨{3,5},{2,6,7,8,9},[
      320,576,1088,1536,2112,2560,3072,4160,4608,5120,6144,131328,
      131584,262400,263168,393216,524544,526336,655360,786432,1048832,1052672,1179648,1310720,
      1572864,57344,90112,106496,114688,15,23,27,29,39,43,45,
      51,53,57,8206,8214,8218,8326,8330,8338,16412,16524,16532,
      24736,32920,41120,49312,73888,82080,98464]⟩],
    #[
    ⟨{0,2,3},{0,1,4,5,6},[
      2,4,8,64,128,256,512,1024,2048,17,33,48,
      110592,184320,221184,798720,884736,1331200,1474560,1597440,1769472]⟩,
    ⟨{0,4,5,6},{2,7,8,9},[
      2,4,8,32,64,128,256,12288,20480,24576,36864,73728,
      98304,147456,163840,196608,266240,294912,532480,589824,786432,1064960,1179648,1310720,
      1572864]⟩,
    ⟨{0,4,5,6},{3,7,8,9},[
      2,4,8,16,512,1024,2048,12288,20480,24576,36864,73728,
      98304,147456,163840,196608,266240,294912,532480,589824,786432,1064960,1179648,1310720,
      1572864]⟩,
    ⟨{4,5},{2,3,7,8,9},[
      192,576,1152,1536,4160,4608,8256,8704,12288,16448,16896,20480,
      24576,32896,33792,36864,65664,66560,73728,98304,131200,132096,147456,163840,
      196608,1835008,15,23,27,29,39,43,45,51,53,57,
      2352,262158,262406,262410,264198,264202,264450,524556,526348,526596,786704,788512,
      1050888,1310992,1312800,1573136,1574944]⟩,
    ⟨{4,6},{2,3,7,8,9},[
      320,576,2304,2560,4160,4608,8256,8704,12288,16448,16896,20480,
      24576,262400,264192,266240,524544,526336,532480,786432,1048832,1050624,1064960,1310720,
      1572864,229376,15,23,27,29,39,43,45,51,53,57,
      1200,32782,32902,32906,33798,33802,33922,65676,66572,66692,98448,99360,
      132232,163984,164896,196752,197664]⟩,
    ⟨{5,6},{2,3,7,8,9},[
      384,1152,2304,3072,32896,33792,65664,66560,98304,131200,132096,163840,
      196608,262400,264192,294912,524544,526336,589824,786432,1048832,1050624,1179648,1310720,
      1572864,28672,15,23,27,29,39,43,45,51,53,57,
      624,4110,4166,4170,4614,4618,4674,8268,8716,8772,12368,12832,
      16968,20560,21024,24656,25120]⟩],
    #[
    ⟨{2,3},{1,4,5,6,7},[
      24,40,72,96,136,160,192,264,288,320,384,528,
      544,1040,1088,1536,2064,2176,2560,3072,4112,4352,4608,5120,
      6144,40963,81925,122880,139267,163843,172034,278533,327685,344068,417792,491520,
      532483,557059,565250,655363,663554,688130,1064965,1114117,1130500,1310725,1327108,1376260,
      1597440,1671168,1966080]⟩,
    ⟨{0,4,5,6,7},{8,9},[
      6,8194,16388,24576,32770,40960,65540,81920,98304,131074,139264,163840,
      262148,278528,327680,393216,524290,532480,557056,655360,1048580,1064960,1114112,1310720,
      1572864,105,169,201,232,297,329,360,393,424,456,736,
      864,928,1472,1553,1632,2577,2720,3089,3264,3600,4625,4896,
      5137,5440,5648,6161,6528,6672,7184]⟩]]
  let row := rows[t.val]!
  row[s.val % row.size]!


private def indexBits {n : ℕ} (indices : List (Fin n)) : ℕ :=
  indices.foldr (fun i m => 2^i.val ||| m) 0

private theorem indexBits_test {n : ℕ} (xs : List (Fin n)) (k : ℕ) :
    (indexBits xs).testBit k = true ↔ ∃ i ∈ xs, i.val = k := by
  induction xs with
  | nil => simp [indexBits]
  | cons i xs ih =>
    change (2^i.val ||| indexBits xs).testBit k = true ↔ _
    simp [Nat.testBit_two_pow,ih]

private def edgeBits (S : Finset (Fin 21)) : ℕ :=
  indexBits ((List.finRange 21).filter (fun i => decide (i ∈ S)))

private theorem edgeBits_test (S : Finset (Fin 21)) (k : ℕ) :
    (edgeBits S).testBit k = true ↔ ∃ i ∈ S, i.val = k := by simp [edgeBits,indexBits_test]

private theorem guard_mono {I D : Finset (Fin 21)} (sub : I ⊆ D) {g : ℕ}
    (included : (g &&& edgeBits I) = g) : (g &&& edgeBits D) = g := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases hg : g.testBit k
  · rfl
  · have h := congrArg (fun m : ℕ => m.testBit k) included
    simp only [Nat.testBit_and,hg,Bool.true_and] at h
    obtain ⟨i,hi,e⟩ := (edgeBits_test I k).mp h
    simpa using (edgeBits_test D k).mpr ⟨i,sub hi,e⟩

private def inducedIndices (t : Fin 3) (A : Finset (Fin 10)) : Finset (Fin 21) :=
  univ.filter fun k => (largeEdge t k).1 ∈ A ∧ (largeEdge t k).2 ∈ A

-- A certificate partitions all attachments by membership of individual vertices.
-- Each leaf either bounds the cost on its upper set, or locates a forbidden
-- group of edges in its lower set.
private inductive GuardTree
  | budget
  | hit (mask : ℕ)
  | branch (i : Fin 10) (inside outside : GuardTree)
  deriving Inhabited

private def checkTree (t : Fin 3) (w : GuardedCuts) (lo hi : Finset (Fin 10)) : GuardTree → Bool
  | .budget => decide (attachmentCost hi w.first + attachmentCost hi w.second ≤ 2)
  | .hit g => w.guards.contains g && (g &&& edgeBits (inducedIndices t lo) == g)
  | .branch i yes no =>
    checkTree t w (insert i lo) hi yes && checkTree t w lo (hi.erase i) no

private theorem tree_sound (t : Fin 3) (w : GuardedCuts) (tree : GuardTree)
    (A lo hi : Finset (Fin 10)) (low : lo ⊆ A) (high : A ⊆ hi)
    (ok : checkTree t w lo hi tree = true) :
    attachmentCost A w.first + attachmentCost A w.second ≤ 2 ∨
    w.guards.any (fun g => (g &&& edgeBits (inducedIndices t A)) == g) = true := by
  induction tree generalizing lo hi with
  | budget =>
    have bound := of_decide_eq_true ok
    have mono (P : Finset (Fin 10)) : attachmentCost A P ≤ attachmentCost hi P := by
      apply min_le_min
      · exact card_le_card (inter_subset_inter_right high)
      · exact Nat.add_le_add_left (card_le_card (inter_subset_inter_right high)) 1
    exact Or.inl ((Nat.add_le_add (mono _) (mono _)).trans bound)
  | hit g =>
    change (_ && _) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨member,hit⟩ := ok
    have sub : inducedIndices t lo ⊆ inducedIndices t A := by
      intro k hk
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hk).2
      exact mem_filter.mpr ⟨mem_univ _,low h₁,low h₂⟩
    exact Or.inr (List.any_eq_true.mpr ⟨g,List.contains_iff_mem.mp member,
      beq_iff_eq.mpr (guard_mono sub (beq_iff_eq.mp hit))⟩)
  | branch i yes no iy ineg =>
    change (_ && _) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨y,n⟩ := ok
    by_cases h : i ∈ A
    · exact iy _ _ (insert_subset h low) high y
    · exact ineg _ _ low (fun x hx => mem_erase.mpr ⟨fun (eq : x = i) => h (eq ▸ hx),high hx⟩) n

-- A tree is stored in preorder. Zero is a budget leaf, a positive entry
-- is an edge mask, and -(i+1) branches on vertex i. The checker below
-- validates the decoded tree independently of its representation.
private def unpackTree (code : List ℤ) : GuardTree :=
  let step (op : ℤ) (stack : List GuardTree) :=
    match op with
    | .ofNat 0 => .budget :: stack
    | .ofNat (n+1) => .hit (n+1) :: stack
    | .negSucc i =>
      match stack with
      | yes :: no :: rest => .branch (Fin.ofNat 10 i) yes no :: rest
      | _ => []
  (code.foldr step []).headD .budget

private def cutTree (t : Fin 3) (s : Fin 7) : GuardTree :=
  let rows : Array (Array (List ℤ)) := #[
    #[
    [
      -1,-2,1,-8,4,-9,8,-10,16,-3,-4,64,-5,128,-6,256,0,-7,-4,514,-5,8194,-6,131074,0,0,-3,-4,
      64,-5,128,-6,256,0,-4,-5,-7,8704,-6,-8,279552,-9,559104,-10,1118208,0,0,-6,-7,131584,0,
      0,-5,-6,-7,139264,0,0,0],
    [
      -1,-7,2,-8,4,-9,8,-10,16,-3,-2,32,-5,128,-6,256,0,0,-3,-2,32,-5,128,-6,256,-4,-7,576,-8,
      1088,-9,2112,-10,4160,0,0,-4,-7,-8,1536,-9,2560,-10,4608,0,-8,-9,3072,-10,5120,0,-9,-10,
      6144,0,0,-7,-8,-5,-9,57344,-10,90112,0,-6,-9,917504,-10,1441792,0,0,-9,-10,-5,106496,-6,
      1703936,0,0,0,-8,-9,-10,-5,114688,-6,1835008,0,0,0,0],
    [
      -1,-2,1,-4,-7,514,-8,1028,-9,2056,-10,4112,-3,-5,-6,448,0,0,0,-6,-7,131074,-8,262148,-9,
      524296,-10,1048592,0,-7,-8,6,-9,10,-10,18,0,-8,-9,12,-10,20,0,-9,-10,24,0,0,-4,-6,-7,
      131584,-8,263168,-9,526336,-10,1052672,0,-7,-8,1536,-9,2560,-10,4608,0,-8,-9,3072,-10,
      5120,0,-9,-10,6144,0,0,-6,-7,-8,393216,-9,655360,-10,1179648,0,-8,-9,786432,-10,1310720,
      0,-9,-10,1572864,0,0,-5,-7,-8,-9,57344,-10,90112,0,-9,-10,106496,0,0,-8,-9,-10,114688,0,
      0,0,-2,-3,32,0,0],
    [
      -1,-7,-4,514,-5,8194,-6,131074,-8,6,-9,10,-10,18,0,-8,-4,1028,-5,16388,-6,262148,-9,12,
      -10,20,0,-9,-4,2056,-5,32776,-6,524296,-10,24,0,-10,-4,4112,-5,65552,-6,1048592,0,-2,-3,
      32,0,0,-4,-7,-5,8704,-6,131584,-8,1536,-9,2560,-10,4608,0,-8,-5,17408,-6,263168,-9,3072,
      -10,5120,0,-9,-5,34816,-6,526336,-10,6144,0,-10,-5,69632,-6,1052672,0,-2,-3,32,0,0,-5,
      -6,-7,139264,-8,278528,-9,557056,-10,1114112,0,-7,-8,24576,-9,40960,-10,73728,0,-8,-9,
      49152,-10,81920,0,-9,-10,98304,0,0,-6,-7,-8,393216,-9,655360,-10,1179648,0,-8,-9,786432,
      -10,1310720,0,-9,-10,1572864,0,0,-2,-3,32,0,0],
    [
      -4,-3,-5,192,-7,576,-8,1088,-9,2112,-10,4160,0,-5,-7,8704,-8,17408,-9,34816,-10,69632,0,
      -7,-8,1536,-9,2560,-10,4608,0,-8,-9,3072,-10,5120,0,-9,-10,6144,0,0,-5,-3,-7,8320,-8,
      16512,-9,32896,-10,65664,0,-7,-8,24576,-9,40960,-10,73728,0,-8,-9,49152,-10,81920,0,-9,
      -10,98304,0,0,-6,-3,-1,-7,-8,131334,-9,131338,-10,131346,0,-8,-9,262412,-10,262420,0,-9,
      -10,524568,0,0,-2,-7,-8,393504,-9,655648,-10,1179936,0,-8,-9,786720,-10,1311008,0,-9,
      -10,1573152,0,0,0,-7,-8,-9,917504,-10,1441792,0,-9,-10,1703936,0,0,-8,-9,-10,1835008,0,
      0,0,-1,-2,-3,-7,-8,39,-9,43,-10,51,0,-8,-9,45,-10,53,0,-9,-10,57,0,0,-7,-8,-9,15,-10,23,
      0,-9,-10,27,0,0,-8,-9,-10,29,0,0,0,0,0],
    [
      -5,-3,-6,384,-7,8320,-8,16512,-9,32896,-10,65664,0,-6,-7,139264,-8,278528,-9,557056,-10,
      1114112,0,-7,-8,24576,-9,40960,-10,73728,0,-8,-9,49152,-10,81920,0,-9,-10,98304,0,0,-6,
      -3,-7,131328,-8,262400,-9,524544,-10,1048832,0,-7,-8,393216,-9,655360,-10,1179648,0,-8,
      -9,786432,-10,1310720,0,-9,-10,1572864,0,0,-4,-3,-1,-7,-8,582,-9,586,-10,594,0,-8,-9,
      1100,-10,1108,0,-9,-10,2136,0,0,-2,-7,-8,1632,-9,2656,-10,4704,0,-8,-9,3168,-10,5216,0,
      -9,-10,6240,0,0,0,-7,-8,-9,3584,-10,5632,0,-9,-10,6656,0,0,-8,-9,-10,7168,0,0,0,-1,-2,
      -3,-7,-8,39,-9,43,-10,51,0,-8,-9,45,-10,53,0,-9,-10,57,0,0,-7,-8,-9,15,-10,23,0,-9,-10,
      27,0,0,-8,-9,-10,29,0,0,0,0,0],
    [
      -4,-3,-6,320,-7,576,-8,1088,-9,2112,-10,4160,0,-6,-7,131584,-8,263168,-9,526336,-10,
      1052672,0,-7,-8,1536,-9,2560,-10,4608,0,-8,-9,3072,-10,5120,0,-9,-10,6144,0,0,-6,-3,-7,
      131328,-8,262400,-9,524544,-10,1048832,0,-7,-8,393216,-9,655360,-10,1179648,0,-8,-9,
      786432,-10,1310720,0,-9,-10,1572864,0,0,-5,-3,-1,-7,-8,8326,-9,8330,-10,8338,0,-8,-9,
      16524,-10,16532,0,-9,-10,32920,0,0,-2,-7,-8,24736,-9,41120,-10,73888,0,-8,-9,49312,-10,
      82080,0,-9,-10,98464,0,0,0,-7,-8,-9,57344,-10,90112,0,-9,-10,106496,0,0,-8,-9,-10,
      114688,0,0,0,-1,-2,-3,-7,-8,39,-9,43,-10,51,0,-8,-9,45,-10,53,0,-9,-10,57,0,0,-7,-8,-9,
      15,-10,23,0,-9,-10,27,0,0,-8,-9,-10,29,0,0,0,0,0]],
    #[
    [
      -1,-8,2,-9,4,-10,8,-3,-2,17,-5,64,-6,128,-7,256,0,-4,-2,33,-5,512,-6,1024,-7,2048,0,0,
      -3,-5,64,-6,128,-7,256,-2,-4,48,0,0,-4,-5,512,-6,1024,-7,2048,0,-5,-8,-6,-9,110592,-10,
      184320,0,-7,-9,798720,-10,1331200,0,0,-9,-10,-6,221184,-7,1597440,0,0,0,-6,-7,-8,-9,
      884736,-10,1474560,0,-9,-10,1769472,0,0,0,0],
    [
      -1,-8,2,-9,4,-10,8,-3,-5,64,-6,128,-7,256,0,-2,-4,32,0,0,-5,-3,64,-8,-6,36864,-7,266240,
      -9,12288,-10,20480,0,-9,-6,73728,-7,532480,-10,24576,0,-10,-6,147456,-7,1064960,0,-2,-4,
      32,0,0,-6,-3,128,-7,-8,294912,-9,589824,-10,1179648,0,-8,-9,98304,-10,163840,0,-9,-10,
      196608,0,0,-7,-3,256,-8,-9,786432,-10,1310720,0,-9,-10,1572864,0,0,-2,-4,32,0,0],
    [
      -1,-8,2,-9,4,-10,8,-4,-5,512,-6,1024,-7,2048,0,-2,-3,16,0,0,-5,-4,512,-8,-6,36864,-7,
      266240,-9,12288,-10,20480,0,-9,-6,73728,-7,532480,-10,24576,0,-10,-6,147456,-7,1064960,
      0,-2,-3,16,0,0,-6,-4,1024,-7,-8,294912,-9,589824,-10,1179648,0,-8,-9,98304,-10,163840,0,
      -9,-10,196608,0,0,-7,-4,2048,-8,-9,786432,-10,1310720,0,-9,-10,1572864,0,0,-2,-3,16,0,0],
    [
      -5,-3,-4,576,-6,192,-8,4160,-9,8256,-10,16448,0,-4,-6,1536,-8,4608,-9,8704,-10,16896,0,
      -6,-8,36864,-9,73728,-10,147456,0,-8,-9,12288,-10,20480,0,-9,-10,24576,0,0,-6,-3,-4,
      1152,-8,32896,-9,65664,-10,131200,0,-4,-8,33792,-9,66560,-10,132096,0,-8,-9,98304,-10,
      163840,0,-9,-10,196608,0,0,-7,-3,-1,-4,-8,264450,-9,526596,-10,1050888,0,-8,-9,262406,
      -10,262410,0,-9,-10,524556,0,0,-2,-4,2352,-8,-9,786704,-10,1310992,0,-9,-10,1573136,0,0,
      0,-4,-8,-1,-9,264198,-10,264202,0,-2,-9,788512,-10,1312800,0,0,-9,-10,-1,526348,-2,
      1574944,0,0,0,-8,-9,-10,1835008,0,0,0,-1,-2,-3,-4,-8,51,-9,53,-10,57,0,-8,-9,23,-10,27,
      0,-9,-10,29,0,0,-4,-8,-9,39,-10,43,0,-9,-10,45,0,0,-8,-9,-10,15,0,0,0,0,0],
    [
      -5,-3,-4,576,-7,320,-8,4160,-9,8256,-10,16448,0,-4,-7,2560,-8,4608,-9,8704,-10,16896,0,
      -7,-8,266240,-9,532480,-10,1064960,0,-8,-9,12288,-10,20480,0,-9,-10,24576,0,0,-7,-3,-4,
      2304,-8,262400,-9,524544,-10,1048832,0,-4,-8,264192,-9,526336,-10,1050624,0,-8,-9,
      786432,-10,1310720,0,-9,-10,1572864,0,0,-6,-3,-1,-4,-8,33922,-9,66692,-10,132232,0,-8,
      -9,32902,-10,32906,0,-9,-10,65676,0,0,-2,-4,1200,-8,-9,98448,-10,163984,0,-9,-10,196752,
      0,0,0,-4,-8,-1,-9,33798,-10,33802,0,-2,-9,99360,-10,164896,0,0,-9,-10,-1,66572,-2,
      197664,0,0,0,-8,-9,-10,229376,0,0,0,-1,-2,-3,-4,-8,51,-9,53,-10,57,0,-8,-9,23,-10,27,0,
      -9,-10,29,0,0,-4,-8,-9,39,-10,43,0,-9,-10,45,0,0,-8,-9,-10,15,0,0,0,0,0],
    [
      -6,-3,-4,1152,-7,384,-8,32896,-9,65664,-10,131200,0,-4,-7,3072,-8,33792,-9,66560,-10,
      132096,0,-7,-8,294912,-9,589824,-10,1179648,0,-8,-9,98304,-10,163840,0,-9,-10,196608,0,
      0,-7,-3,-4,2304,-8,262400,-9,524544,-10,1048832,0,-4,-8,264192,-9,526336,-10,1050624,0,
      -8,-9,786432,-10,1310720,0,-9,-10,1572864,0,0,-5,-3,-1,-4,-8,4674,-9,8772,-10,16968,0,
      -8,-9,4166,-10,4170,0,-9,-10,8268,0,0,-2,-4,624,-8,-9,12368,-10,20560,0,-9,-10,24656,0,
      0,0,-4,-8,-1,-9,4614,-10,4618,0,-2,-9,12832,-10,21024,0,0,-9,-10,-1,8716,-2,25120,0,0,0,
      -8,-9,-10,28672,0,0,0,-1,-2,-3,-4,-8,51,-9,53,-10,57,0,-8,-9,23,-10,27,0,-9,-10,29,0,0,
      -4,-8,-9,39,-10,43,0,-9,-10,45,0,0,-8,-9,-10,15,0,0,0,0,0]],
    #[
    [
      -3,-2,-4,24,-5,40,-6,72,-7,136,-8,264,0,-4,-5,544,-6,1088,-7,2176,-8,4352,0,-5,-6,96,-7,
      160,-8,288,0,-6,-7,192,-8,320,0,-7,-8,384,0,0,-4,-2,-5,528,-6,1040,-7,2064,-8,4112,0,-5,
      -6,1536,-7,2560,-8,4608,0,-6,-7,3072,-8,5120,0,-7,-8,6144,0,0,-1,-2,-5,-9,-6,40963,-7,
      139267,-8,532483,0,-10,-6,81925,-7,278533,-8,1064965,0,0,-6,-7,-9,163843,-10,327685,0,
      -8,-9,557059,-10,1114117,0,0,-7,-8,-9,655363,-10,1310725,0,0,0,-5,-6,-7,-9,172034,-10,
      344068,0,-8,-9,565250,-10,1130500,0,0,-7,-8,-9,663554,-10,1327108,0,0,0,-6,-7,-8,-9,
      688130,-10,1376260,0,0,0,0,-9,-10,-5,-6,122880,-7,417792,-8,1597440,0,-6,-7,491520,-8,
      1671168,0,-7,-8,1966080,0,0,0,0],
    [
      -9,-1,-5,8194,-6,32770,-7,131074,-8,524290,-10,6,0,-5,-6,40960,-7,139264,-8,532480,-10,
      24576,0,-6,-7,163840,-8,557056,-10,98304,0,-7,-8,655360,-10,393216,0,-8,-10,1572864,0,0,
      -10,-1,-5,16388,-6,65540,-7,262148,-8,1048580,0,-5,-6,81920,-7,278528,-8,1064960,0,-6,
      -7,327680,-8,1114112,0,-7,-8,1310720,0,0,-2,-1,-3,-5,-6,105,-7,169,-8,297,0,-6,-7,201,
      -8,329,0,-7,-8,393,0,0,-4,-5,-6,1553,-7,2577,-8,4625,0,-6,-7,3089,-8,5137,0,-7,-8,6161,
      0,0,0,-5,-6,-3,-7,232,-8,360,0,-4,-7,3600,-8,5648,0,0,-7,-8,-3,424,-4,6672,0,0,0,-6,-7,
      -8,-3,456,-4,7184,0,0,0,0,-3,-4,-5,-6,1632,-7,2720,-8,4896,0,-6,-7,3264,-8,5440,0,-7,-8,
      6528,0,0,0,0]]]
  let row := rows[t.val]!
  unpackTree row[s.val % row.size]!


set_option maxRecDepth 16000 in
private theorem guarded_attachment (t : Fin 3) (s : Fin 7) :
    let w := largeCuts t s
    ∀ A : Finset (Fin 10), attachmentCost A w.first + attachmentCost A w.second ≤ 2 ∨
      w.guards.any (fun g => (g &&& edgeBits (inducedIndices t A)) == g) = true := by
  intro w A
  apply tree_sound t w (cutTree t s) A ∅ univ (empty_subset _) (subset_univ _)
  fin_cases t <;> fin_cases s <;> decide +kernel

private def fullAdj (t : Fin 3) (i j : Fin 10) : Bool :=
  decide ((SimpleGraph.cycleGraph 5).Adj (profileLabel (largeProfile t) i) (profileLabel (largeProfile t) j))

private theorem guarded_internal (t : Fin 3) (s : Fin 7) :
    let w := largeCuts t s
    modelLoss (fullAdj t) w.first + modelLoss (fullAdj t) w.second ≤ 26 := by
  fin_cases t <;> fin_cases s <;> decide +kernel

private def survives (w : GuardedCuts) (bits : ℕ) : Bool :=
  w.guards.all (fun g => (g &&& bits) != g)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
private theorem all_triples (t : Fin 3) (a b c : Fin 21) (ab : a < b) (bc : b < c) :
    ∃ s : Fin 7, survives (largeCuts t s) (indexBits [a,b,c]) = true := by
  revert ab bc
  fin_cases t <;> fin_cases a <;> decide +revert +kernel


private theorem surviving_pair (t : Fin 3) (D : Finset (Fin 21)) (sz : D.card = 3) :
    ∃ s : Fin 7, survives (largeCuts t s) (edgeBits D) = true := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp sz
  have sorted : ∃ a b c : Fin 21, a < b ∧ b < c ∧ ({i,j,k} : Finset (Fin 21)) = {a,b,c} := by
    rcases lt_or_gt_of_ne ij with h₁ | h₁ <;> rcases lt_or_gt_of_ne ik with h₂ | h₂ <;>
      rcases lt_or_gt_of_ne jk with h₃ | h₃
    all_goals first
      | omega
      | exact ⟨i,j,k,by omega,by omega,rfl⟩
      | exact ⟨i,k,j,by omega,by omega,by ext x; simp only [mem_insert,mem_singleton]; tauto⟩
      | exact ⟨j,i,k,by omega,by omega,by ext x; simp only [mem_insert,mem_singleton]; tauto⟩
      | exact ⟨j,k,i,by omega,by omega,by ext x; simp only [mem_insert,mem_singleton]; tauto⟩
      | exact ⟨k,i,j,by omega,by omega,by ext x; simp only [mem_insert,mem_singleton]; tauto⟩
      | exact ⟨k,j,i,by omega,by omega,by ext x; simp only [mem_insert,mem_singleton]; tauto⟩
  obtain ⟨a,b,c,ab,bc,ord⟩ := sorted
  have bits : edgeBits {a,b,c} = indexBits [a,b,c] := by
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Bool.eq_iff_iff,edgeBits_test,indexBits_test]
    simp
  rw [ord,bits]
  exact all_triples t a b c ab bc

private def largePair (t : Fin 3) : Fin 21 ↪ Sym2 (Fin 10) where
  toFun k := s((largeEdge t k).1,(largeEdge t k).2)
  inj' := by fin_cases t <;> decide +kernel

private theorem large_labeled (ht : G.CliqueFree 3) (v : V) (dv : G.degree v = 11)
    (e : Fin 10 ↪ V) (range_eq : univ.map e = (G.neighborFinset v)ᶜ.erase v)
    (he : (G.comap e).edgeFinset.card = 18) (t : Fin 3)
    (sub : G.comap e ≤ profileGraph (largeProfile t)) :
    ∃ c, loss G c ≤ 34 := by
  classical
  let K := G.comap e
  let L := univ.map (largePair t)
  have allEdges : ∀ u : Fin 3, univ.map (largePair u) = profileEdges (largeProfile u) := by decide +kernel
  have contained : K.edgeFinset ⊆ L := by
    change K.edgeFinset ⊆ univ.map (largePair t)
    rw [allEdges,← profile_edges_eq]
    exact SimpleGraph.edgeFinset_mono sub
  let D := univ.filter (fun k => largePair t k ∉ K.edgeFinset)
  have diff : D.map (largePair t) = L \ K.edgeFinset := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hz
      exact mem_sdiff.mpr ⟨mem_map.mpr ⟨k,mem_univ _,rfl⟩,(mem_filter.mp hk).2⟩
    · intro hz
      obtain ⟨k,_,rfl⟩ := mem_map.mp (mem_sdiff.mp hz).1
      exact mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩,rfl⟩
  have count := congrArg Finset.card diff
  rw [card_map,card_sdiff_of_subset contained,show L.card = 21 by simp [L],he] at count
  obtain ⟨s,fit⟩ := surviving_pair t D count
  let w := largeCuts t s
  let adj (i j : Fin 10) := decide (K.Adj i j)
  have model (i j : Fin 10) : adj i j = true ↔ G.Adj (e i) (e j) := decide_eq_true_iff
  have cap (A : Finset (Fin 10)) (ind : ∀ i ∈ A, ∀ j ∈ A, adj i j = false) :
      attachmentCost A w.first + attachmentCost A w.second ≤ 2 := by
    rcases guarded_attachment t s A with good | hit
    · exact good
    have inside : inducedIndices t A ⊆ D := by
      intro k hk
      obtain ⟨hi,hj⟩ := (mem_filter.mp hk).2
      refine mem_filter.mpr ⟨mem_univ _,fun member => ?_⟩
      have yes : adj (largeEdge t k).1 (largeEdge t k).2 = true :=
        (model _ _).mpr (SimpleGraph.mem_edgeFinset.mp member)
      exact Bool.noConfusion (yes.symm.trans (ind _ hi _ hj))
    obtain ⟨g,hg,inc⟩ := List.any_eq_true.mp hit
    have forced := guard_mono inside (beq_iff_eq.mp inc)
    have ok := List.all_eq_true.mp fit g hg
    simp [forced] at ok
  have unit (i j : Fin 10) : (adj i j).toNat ≤ (fullAdj t i j).toNat := by
    by_cases h : K.Adj i j
    · have yes : fullAdj t i j = true := decide_eq_true (sub h)
      simp [adj,h,yes]
    · simp [adj,h]
  have internal (P : Finset (Fin 10)) : modelLoss adj P ≤ modelLoss (fullAdj t) P := by
    have square (S : Finset (Fin 10)) := sum_le_sum (s := S) (fun i _ =>
      sum_le_sum (s := S) (fun j _ => unit i j))
    exact Nat.add_le_add (square P) (square Pᶜ)
  apply two_cut_certificate G ht v e range_eq adj model w.first w.second 2 17 cap
  have total := (Nat.add_le_add (internal w.first) (internal w.second)).trans (guarded_internal t s)
  rw [dv]
  omega

/-- Whenever the ten vertices outside the closed neighborhood of a
degree-eleven vertex map to the pentagon, the original graph admits a cut
losing at most seventeen edges. -/
theorem degree_eleven_pentagon_hom (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    Nonempty (H →g SimpleGraph.cycleGraph 5) → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H ⟨p⟩
  rcases degree_eleven_pentagon_capacity G ht hn v dv p with good | capacity
  · exact good
  by_cases he : H.edgeFinset.card = 18
  swap
  · exact degree_eleven_except_eighteen G ht hn v dv he
  by_cases surj : Function.Surjective p
  swap
  · unfold Function.Surjective at surj
    push Not at surj
    obtain ⟨z,avoids⟩ := surj
    have color : ∀ z : Fin 5, ∃ c : Fin 5 → Fin 2,
        ∀ i j, i ≠ z → j ≠ z → (SimpleGraph.cycleGraph 5).Adj i j → c i ≠ c j := by decide +kernel
    obtain ⟨c,hc⟩ := color z
    exact degree_eleven_bipartite_residual G ht hn v dv
      ⟨SimpleGraph.Coloring.mk (fun y => c (p y)) (fun {x y} h => hc _ _ (avoids x) (avoids y) (p.map_rel h))⟩
  have ten : Fintype.card R = 10 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  obtain ⟨t,r,mass⟩ := fiber_profile p surj ten
  change (∑ j : Fin 5, Fintype.card {y : R // p y = j} * Fintype.card {y : R // p y = j+1}) = 21 at capacity
  simp_rw [mass] at capacity
  have classify : ∀ (z : Fin 16) (r : Fin 10),
      (∑ j : Fin 5, profileWidth z (orient r j) * profileWidth z (orient r (j+1))) = 21 →
      5 ≤ z.val ∧ z.val < 8 := by decide +kernel
  obtain ⟨lower,upper⟩ := classify t r capacity
  let typ : Fin 3 := ⟨t.val-5,by omega⟩
  have tag : largeProfile typ = t := Fin.ext (by dsimp [largeProfile,typ]; omega)
  obtain ⟨f,sub⟩ := label_profile H p t r mass
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
  have cover : univ.map e = R := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      exact (f i).property
    · intro hy
      obtain ⟨i,hi⟩ := f.surjective ⟨y,hy⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  apply large_labeled G ht v dv e cover ((SimpleGraph.Iso.comap f H).card_edgeFinset_eq.trans he) typ
  rw [tag]
  exact sub

/-- Number of edges between vertices outside the image of an induced pentagon. -/
noncomputable def pentagonExteriorEdges (f : SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) G) : ℕ :=
  let O := ((univ : Finset (Fin 5)).map f.toEmbedding)ᶜ
  (G.comap (Subtype.val : O → V)).edgeFinset.card

/-- Any outstanding degree-eleven obstruction has a non-pentagon-colorable
eighteen-edge residual. Outside each induced pentagon it spans four to six edges. -/
theorem degree_eleven_exterior_obstruction (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    (∃ c, loss G c ≤ 34) ∨ (H.edgeFinset.card = 18 ∧
      Nonempty (SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) H) ∧
      ¬ Nonempty (H →g SimpleGraph.cycleGraph 5) ∧
      ∀ f : SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) H,
        let k := pentagonExteriorEdges H f
        4 ≤ k ∧ k ≤ 6) := by
  classical
  intro R H
  by_cases cut : ∃ c, loss G c ≤ 34
  · exact Or.inl cut
  obtain ⟨he,cycle⟩ := (degree_eleven_pentagon_residual G ht hn v dv).resolve_left cut
  have nh : ¬ Nonempty (H →g SimpleGraph.cycleGraph 5) :=
    fun hom => cut (degree_eleven_pentagon_hom G ht hn v dv hom)
  refine Or.inr ⟨he,cycle,nh,?_⟩
  intro f k
  have ten : Fintype.card R = 10 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  obtain ⟨_,h₃,h₆,_⟩ := pentagon_profile H (induced_tri G ht R) ten he f
  change 3 ≤ k at h₃
  change k ≤ 6 at h₆
  have ne : k ≠ 3 := by
    intro three
    obtain ⟨p,_⟩ := pentagon_three_retraction H (induced_tri G ht R) ten he f three
    exact nh ⟨p⟩
  exact ⟨by omega,h₆⟩


/-- Neighbors in the eight-vertex Wagner graph. Labels 0 through 4 form a
pentagon. Vertex 5 joins 0, 6 and 7, while 6 and 7 see the pairs (1,3)
and (2,4) on the pentagon. -/
def wagnerNeighbors : Fin 8 → Finset (Fin 8) :=
  ![{1,4,5},{0,2,6},{1,3,7},{2,4,6},{0,3,7},{0,6,7},{1,3,5},{2,4,5}]

/-- An edge-preserving copy of the Wagner graph. In a triangle-free host
the edge conditions alone force an induced embedding. -/
def ContainsWagner : Prop :=
  ∃ g : Fin 8 → V, ∀ i j, j ∈ wagnerNeighbors i → G.Adj (g i) (g j)

private def coreVertex (i : Fin 8) : Fin 10 := ⟨i.val,by omega⟩

private def wagnerShell (A B : Finset (Fin 8)) (edge : Bool) (i j : Fin 10) : Bool :=
  if hi : i.val < 8 then
    let u : Fin 8 := ⟨i.val,hi⟩
    if hj : j.val < 8 then decide (⟨j.val,hj⟩ ∈ wagnerNeighbors u)
    else if j = 8 then decide (u ∈ A) else decide (u ∈ B)
  else if hj : j.val < 8 then
    let u : Fin 8 := ⟨j.val,hj⟩
    if i = 8 then decide (u ∈ A) else decide (u ∈ B)
  else decide (i ≠ j) && edge

private def independentRow (a : Fin 33) : Finset (Fin 8) :=
  (#[
    ∅,{0},{1},{2},{0,2},{3},{0,3},{1,3},{4},
    {1,4},{2,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},
    {2,4,5},{6},{0,6},{2,6},{0,2,6},{4,6},{2,4,6},{7},{0,7},
    {1,7},{3,7},{0,3,7},{1,3,7},{6,7},{0,6,7}] : Array (Finset (Fin 8)))[a.val]!

private theorem row_coverage (S : Finset (Fin 8)) (ind : ∀ i ∈ S, ∀ j ∈ S, j ∉ wagnerNeighbors i) :
    ∃ a, S = independentRow a := by
  decide +revert +kernel

-- The nine representatives of the 176 labeled eighteen-edge extensions.
private def wagnerRows : Fin 9 → Finset (Fin 8) × Finset (Fin 8) × Bool :=
  ![({0,2},{1,3,5},true),
    ({0,2},{1,4,5},true),
    ({1,3},{2,4,5},true),
    ({1,3},{0,2,6},true),
    ({1,3,5},{1,3,5},false),
    ({1,3,5},{1,4,5},false),
    ({1,3,5},{2,4,5},false),
    ({1,3,5},{0,2,6},false),
    ({1,3,5},{2,4,6},false)]

private def wagnerModel (k : Fin 9) :=
  let rows := wagnerRows k
  wagnerShell rows.1 rows.2.1 rows.2.2

private def wagnerCuts : Fin 9 → CutWindow :=
  ![⟨{1,3,5,8},{0,2,6,9},0,0⟩,
    ⟨{0,2,6,9},{1,5,8},0,0⟩,
    ⟨{2,4,5,8},{3,7,9},0,0⟩,
    ⟨{0,2,6,8},{1,3,9},0,0⟩,
    ⟨{1,3,5},{0,2,6,8,9},0,0⟩,
    ⟨{0,2,6,7,8,9},{1,5},0,0⟩,
    ⟨{0,2,6,7,8},{1,5},0,0⟩,
    ⟨{0,2,6,8},{1,3,5,9},0,0⟩,
    ⟨{2,4,6,8},{1,3,9},0,0⟩]

private theorem wagner_cut_checks (k : Fin 9) :
    let w := wagnerCuts k
    let adj := wagnerModel k
    checkAttachments w univ (presentPairs adj) = true ∧ modelLoss adj w.first + modelLoss adj w.second ≤ 26 := by
  fin_cases k <;> decide +kernel

private def wagnerRelabel (p : Fin 32) (i : Fin 10) : Fin 10 :=
  let rows : Array (Fin 10 → Fin 10) := #[
    ![0,1,2,3,4,5,6,7,8,9],
    ![0,1,2,3,4,5,6,7,9,8],
    ![0,4,3,2,1,5,7,6,8,9],
    ![0,4,3,2,1,5,7,6,9,8],
    ![1,0,4,7,2,6,5,3,8,9],
    ![1,0,4,7,2,6,5,3,9,8],
    ![1,2,7,4,0,6,3,5,8,9],
    ![1,2,7,4,0,6,3,5,9,8],
    ![2,1,0,5,7,3,6,4,8,9],
    ![2,1,0,5,7,3,6,4,9,8],
    ![2,7,5,0,1,3,4,6,8,9],
    ![2,7,5,0,1,3,4,6,9,8],
    ![3,4,0,5,6,2,7,1,8,9],
    ![3,4,0,5,6,2,7,1,9,8],
    ![3,6,5,0,4,2,1,7,8,9],
    ![3,6,5,0,4,2,1,7,9,8],
    ![4,0,1,6,3,7,5,2,8,9],
    ![4,0,1,6,3,7,5,2,9,8],
    ![4,3,6,1,0,7,2,5,8,9],
    ![4,3,6,1,0,7,2,5,9,8],
    ![5,6,3,2,7,0,1,4,8,9],
    ![5,6,3,2,7,0,1,4,9,8],
    ![5,7,2,3,6,0,4,1,8,9],
    ![5,7,2,3,6,0,4,1,9,8],
    ![6,3,4,7,5,1,2,0,8,9],
    ![6,3,4,7,5,1,2,0,9,8],
    ![6,5,7,4,3,1,0,2,8,9],
    ![6,5,7,4,3,1,0,2,9,8],
    ![7,2,1,6,5,4,3,0,8,9],
    ![7,2,1,6,5,4,3,0,9,8],
    ![7,5,6,1,2,4,0,3,8,9],
    ![7,5,6,1,2,4,0,3,9,8]]
  rows[p.val]! i

private def wagnerEmbedding (p : Fin 32) : Fin 10 ↪ Fin 10 where
  toFun := wagnerRelabel p
  inj' := by fin_cases p <;> decide +kernel

-- Each entry selects a representative and a permutation of its ten labels.
private def wagnerCode (a b : Fin 33) : ℕ :=
  let rows : Array (Array ℕ) := #[
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,40,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,2,0,0,0,0,0,44,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,96,0,114,0,0,0,0,0,0,0,82],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,0,0,0,0,0,0,48,0,0,4],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,0,0,0,0,98,102,0,70],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,104,0,94,0,0,0,0,72,0,0,126],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,42,0,54],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,46,0,0,0,0,0,0,0,52],
    #[0,0,0,0,1,0,0,0,0,0,67,0,0,0,0,128,0,160,192,0,111,117,224,57,256,0,75,0,0,200,168,59,264],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,0,0,0,0,0,0,108,90,0,122],
    #[0,0,0,0,33,0,35,0,0,0,0,0,0,0,0,161,0,154,163,0,113,93,271,0,221,0,101,0,89,267,217,27,229],
    #[0,0,0,0,0,0,3,65,0,0,0,0,0,0,0,193,0,162,130,0,79,0,204,0,172,0,107,61,119,226,258,63,261],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,110,0,112,78,0,0,0,0,0,0,0,0,0,0,0,80,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,116,0,92,0,0,0,0,0,0,0,0,0,0,0,84,124,0,0],
    #[0,0,0,0,0,0,0,97,0,37,0,0,105,0,15,225,77,270,205,0,0,0,142,0,167,0,0,39,87,212,275,0,165],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,0,0,50,18,0,0],
    #[0,0,0,0,0,0,45,115,0,0,0,0,95,0,47,257,0,220,173,0,0,0,166,0,134,0,69,7,121,262,230,0,197],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,74,0,100,106,0,0,0,0,0,68,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,38,0,6,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,118,0,0,0,86,0,120,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,49,99,0,73,11,0,201,109,266,227,0,0,85,213,51,263,0,0,0,0,138,170,0,177],
    #[0,0,0,0,41,0,0,0,0,0,103,0,0,43,0,169,91,216,259,0,81,125,274,19,231,0,0,0,0,171,146,0,209],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,26,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,83,0,5,71,0,127,55,53,265,123,228,260,0,0,0,164,0,196,0,0,0,0,176,208,0,132]]
  (rows[a.val]!)[b.val]!

set_option maxRecDepth 12000 in
private theorem wagner_classification (a b : Fin 33) (edge : Bool)
    (mass : (independentRow a).card + (independentRow b).card + edge.toNat = 6)
    (separate : edge = true → Disjoint (independentRow a) (independentRow b)) :
    let code := wagnerCode a b
    let p := wagnerRelabel (Fin.ofNat 32 code)
    ∀ i j, wagnerShell (independentRow a) (independentRow b) edge (p i) (p j) =
      wagnerModel (Fin.ofNat 9 (code / 32)) i j := by
  revert mass separate
  fin_cases a <;> decide +revert +kernel

omit [Fintype V] in
private theorem wagner_faithful (ht : G.CliqueFree 3) (g : Fin 8 → V)
    (edges : ∀ i j, j ∈ wagnerNeighbors i → G.Adj (g i) (g j)) :
    Function.Injective g ∧ ∀ i j, G.Adj (g i) (g j) ↔ j ∈ wagnerNeighbors i := by
  have paths : ∀ i j : Fin 8, i ≠ j → j ∈ wagnerNeighbors i ∨
      ∃ a b, a ∈ wagnerNeighbors i ∧ b ∈ wagnerNeighbors a ∧ j ∈ wagnerNeighbors b := by decide
  have two : ∀ i j : Fin 8, i ≠ j → j ∉ wagnerNeighbors i →
      ∃ a, a ∈ wagnerNeighbors i ∧ a ∈ wagnerNeighbors j := by decide
  constructor
  · intro i j eq
    by_contra ne
    rcases paths i j ne with adj | ⟨a,b,ia,ab,bj⟩
    · exact (edges _ _ adj).ne eq
    · have bi := edges _ _ bj
      rw [← eq] at bi
      exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨edges _ _ ia,bi.symm,edges _ _ ab⟩)
  · intro i j
    refine ⟨fun h => ?_,edges i j⟩
    by_contra miss
    obtain ⟨a,ia,ja⟩ := two i j (fun eq => h.ne (congrArg g eq)) miss
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨h,edges _ _ ia,edges _ _ ja⟩)

private theorem extend_wagner_labels (hn : Fintype.card V = 10) (g : Fin 8 ↪ V) :
    ∃ f : Fin 10 ≃ V, ∀ i, f (coreVertex i) = g i := by
  classical
  let U := univ.map g
  have sz : Uᶜ.card = 2 := by rw [card_compl,hn]; simp [U]
  obtain ⟨x,y,_,comp⟩ := card_eq_two.mp sz
  let h (i : Fin 10) := if hi : i.val < 8 then g ⟨i.val,hi⟩ else if i = 8 then x else y
  have first (i : Fin 8) : h (coreVertex i) = g i := by simp [h,coreVertex]
  have onto : Function.Surjective h := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      exact ⟨_,first i⟩
    · have outside := mem_compl.mpr hz
      rw [comp] at outside
      rcases mem_insert.mp outside with rfl | hy
      · exact ⟨8,by simp [h]⟩
      · obtain rfl := mem_singleton.mp hy
        exact ⟨9,by simp [h]⟩
  exact ⟨Equiv.ofBijective h ((Fintype.bijective_iff_surjective_and_card h).mpr
    ⟨onto,by simp [hn]⟩),first⟩

private theorem shell_mass (A B : Finset (Fin 8)) (edge : Bool) :
    modelLoss (wagnerShell A B edge) univ = 2*(12+A.card+B.card+edge.toNat) := by
  let adj := wagnerShell A B edge
  have split (F : Fin 10 → ℕ) : (∑ i, F i) = (∑ i : Fin 8, F (coreVertex i)) + F 8 + F 9 := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    rfl
  have csum (S : Finset (Fin 8)) : (∑ i : Fin 8, (decide (i ∈ S)).toNat) = S.card := by
    have point (i : Fin 8) : (decide (i ∈ S)).toNat = (if i ∈ S then 1 else 0) := by
      by_cases h : i ∈ S <;> simp [h]
    simp_rw [point]
    simp
  have degree : ∀ i : Fin 8, (∑ j : Fin 8, (decide (j ∈ wagnerNeighbors i)).toNat) = 3 := by decide
  have core (i : Fin 8) : (∑ j, (adj (coreVertex i) j).toNat) =
      3+(decide (i ∈ A)).toNat+(decide (i ∈ B)).toNat := by
    rw [split]
    simpa [adj,wagnerShell,coreVertex,i.isLt] using congrArg
      (fun n => n+(decide (i ∈ A)).toNat+(decide (i ∈ B)).toNat) (degree i)
  have lastA : (∑ j, (adj 8 j).toNat) = A.card + edge.toNat := by
    rw [split]; simpa [adj,wagnerShell,coreVertex] using congrArg (· + edge.toNat) (csum A)
  have lastB : (∑ j, (adj 9 j).toNat) = B.card + edge.toNat := by
    rw [split]; simpa [adj,wagnerShell,coreVertex] using congrArg (· + edge.toNat) (csum B)
  unfold modelLoss
  simp only [compl_univ,sum_empty,Nat.add_zero]
  change (∑ i, ∑ j, (adj i j).toNat) = _
  rw [split,lastA,lastB]
  simp_rw [core]
  rw [sum_add_distrib,sum_add_distrib,csum,csum]
  simp
  omega

private theorem wagner_model (ht : G.CliqueFree 3) (hn : Fintype.card V = 10)
    (he : G.edgeFinset.card = 18) (hw : ContainsWagner G) :
    ∃ (f : Fin 10 ≃ V) (k : Fin 9), ∀ i j, wagnerModel k i j = true ↔ G.Adj (f i) (f j) := by
  classical
  obtain ⟨g,edges⟩ := hw
  obtain ⟨inj,faithful⟩ := wagner_faithful G ht g edges
  obtain ⟨f,first⟩ := extend_wagner_labels hn (⟨g,inj⟩ : Fin 8 ↪ V)
  change ∀ i, f (coreVertex i) = g i at first
  let K := G.comap f
  let row (z : Fin 10) := univ.filter (fun i : Fin 8 => G.Adj (g i) (f z))
  have indep (z : Fin 10) (i) (hi : i ∈ row z) (j) (hj : j ∈ row z) (ij : j ∈ wagnerNeighbors i) : False :=
    ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨edges i j ij,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩)
  obtain ⟨a,ra⟩ := row_coverage (row 8) (indep 8)
  obtain ⟨b,rb⟩ := row_coverage (row 9) (indep 9)
  let edge := decide (G.Adj (f 8) (f 9))
  let adj := wagnerShell (independentRow a) (independentRow b) edge
  have criterion (i j : Fin 10) : adj i j = true ↔ G.Adj (f i) (f j) := by
    have cases10 : ∀ k : Fin 10, (∃ u, k = coreVertex u) ∨ k = 8 ∨ k = 9 := by decide
    unfold adj
    rw [← ra,← rb]
    rcases cases10 i with ⟨u,rfl⟩ | rfl | rfl <;> rcases cases10 j with ⟨w,rfl⟩ | rfl | rfl
    · rw [first,first]
      simp [wagnerShell,coreVertex]
      exact decide_eq_true_iff.trans (faithful u w).symm
    all_goals try rw [first]
    all_goals simp [wagnerShell,coreVertex,row,edge,G.adj_comm]
  have mass : (independentRow a).card + (independentRow b).card + edge.toNat = 6 := by
    have point (i j : Fin 10) : (adj i j).toNat = arc K i j := by
      by_cases h : G.Adj (f i) (f j)
      · simp [arc,show K.Adj i j from h,(criterion i j).mpr h]
      · have no : adj i j = false := by simpa using mt (criterion i j).mp h
        simp [arc,show ¬ K.Adj i j from h,no]
    have total : modelLoss adj univ = 2 * K.edgeFinset.card := by
      unfold modelLoss
      simp only [compl_univ,sum_empty,Nat.add_zero]
      simp_rw [point,arc_sum]
      exact K.sum_degrees_eq_twice_card_edges
    have count : K.edgeFinset.card = 18 := (SimpleGraph.Iso.comap f G).card_edgeFinset_eq.trans he
    rw [count] at total
    have h := shell_mass (independentRow a) (independentRow b) edge
    change modelLoss adj univ = _ at h
    omega
  have dis : edge = true → Disjoint (independentRow a) (independentRow b) := by
    intro yes
    rw [← ra,← rb]
    exact disjoint_left.mpr fun i hi hj => ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,of_decide_eq_true yes⟩)
  let c := wagnerCode a b
  let p := wagnerEmbedding (Fin.ofNat 32 c)
  let perm := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨p.injective,rfl⟩)
  refine ⟨perm.trans f,Fin.ofNat 9 (c / 32),fun i j => ?_⟩
  rw [← wagner_classification a b edge mass dis i j]
  exact criterion (p i) (p j)

private theorem degree_eleven_checked_model (ht : G.CliqueFree 3) (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    ∀ (f : Fin 10 ≃ R) (adj : Fin 10 → Fin 10 → Bool),
      (∀ i j, adj i j = true ↔ G.Adj (f i).val (f j).val) → ∀ w : CutWindow,
      checkAttachments w univ (presentPairs adj) = true →
      modelLoss adj w.first + modelLoss adj w.second ≤ 26 → ∃ c, loss G c ≤ 34 := by
  classical
  intro R f adj model w checked internal
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
  have cover : univ.map e = R := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      exact (f i).property
    · intro hy
      obtain ⟨i,hi⟩ := f.surjective ⟨y,hy⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  apply two_cut_certificate G ht v e cover adj model w.first w.second 2 17
  · intro A ind
    apply checked_attachment w A univ (presentPairs adj) (subset_univ _)
    · intro e incl
      obtain ⟨i,_,row⟩ := List.mem_flatMap.mp incl
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp row
      intro hi ha
      have yes := (List.mem_filter.mp hj).2
      simp only [Bool.and_eq_true] at yes
      exact Bool.noConfusion (yes.2.symm.trans (ind i hi j ha))
    · exact checked
  · rw [dv]
    omega

/-- An eighteen-edge residual containing the eight-vertex Wagner graph
admits a two-cut certificate. Other edge counts were settled separately. -/
theorem degree_eleven_wagner (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    ContainsWagner H → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H hw
  by_cases he : H.edgeFinset.card = 18
  swap
  · exact degree_eleven_except_eighteen G ht hn v dv he
  have ten : Fintype.card R = 10 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  obtain ⟨f,k,model⟩ := wagner_model H (induced_tri G ht R) ten he hw
  obtain ⟨checked,internal⟩ := wagner_cut_checks k
  exact degree_eleven_checked_model G ht v dv f (wagnerModel k) model (wagnerCuts k) checked internal

omit [Fintype V] in
private theorem wagner_pattern (u : Fin 5 → V)
    (ring : ∀ i j, (SimpleGraph.cycleGraph 5).Adj i j → G.Adj (u i) (u j))
    (z x y : V) (z₀ : G.Adj z (u 0)) (zx : G.Adj z x) (zy : G.Adj z y)
    (x₁ : G.Adj x (u 1)) (x₃ : G.Adj x (u 3))
    (y₂ : G.Adj y (u 2)) (y₄ : G.Adj y (u 4)) : ContainsWagner G := by
  refine ⟨![u 0,u 1,u 2,u 3,u 4,z,x,y],?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((by decide : ¬ _) h)
    | exact ring _ _ (by decide)
    | exact z₀ | exact z₀.symm | exact zx | exact zx.symm | exact zy | exact zy.symm
    | exact x₁ | exact x₁.symm | exact x₃ | exact x₃.symm
    | exact y₂ | exact y₂.symm | exact y₄ | exact y₄.symm

/-- With four exterior edges there is exactly one vertex having a single
pentagon neighbor. If neither possible color extends across that vertex,
its two conflicting neighbors complete an eight-vertex Wagner graph. -/
theorem pentagon_four_alternatives (ht : G.CliqueFree 3) (hn : Fintype.card V = 10)
    (he : G.edgeFinset.card = 18) (f : SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) G)
    (four : pentagonExteriorEdges G f = 4) :
    Nonempty (G →g SimpleGraph.cycleGraph 5) ∨ ContainsWagner G := by
  classical
  let O := ((univ : Finset (Fin 5)).map f.toEmbedding)ᶜ
  let n (y : V) := (univ : Finset (Fin 5)).filter (fun i => G.Adj y (f i))
  obtain ⟨_,_,_,_,deficit,profile⟩ := pentagon_profile G ht hn he f
  change (∑ y ∈ O, (2 - (n y).card)) + 3 = pentagonExteriorEdges G f at deficit
  rw [four] at deficit
  have one : (∑ y ∈ O, (2 - (n y).card)) = 1 := by omega
  have someShort : ∃ z ∈ O, (n z).card < 2 := by
    by_contra! full
    have zero : (∑ y ∈ O, (2 - (n y).card)) = 0 :=
      sum_eq_zero (fun y hy => Nat.sub_eq_zero_of_le (full y hy))
    omega
  obtain ⟨z,hz,short⟩ := someShort
  have split := sum_erase_add (f := fun y => 2 - (n y).card) O hz
  rw [one] at split
  have single : (n z).card = 1 := by omega
  obtain ⟨i,zi⟩ := card_eq_one.mp single
  have edge₀ : G.Adj z (f i) := (mem_filter.mp (show i ∈ n z by rw [zi]; simp)).2
  have full (x : V) (ne : x ≠ z) : (n x).card = 2 := by
    by_cases outside : x ∈ O
    · have h := single_le_sum (f := fun y => 2-(n y).card) (fun _ _ => Nat.zero_le _)
          (mem_erase.mpr ⟨ne,outside⟩ : x ∈ O.erase z)
      have upper : (n x).card ≤ 2 := (profile x).1
      omega
    · have inside : x ∈ (univ : Finset (Fin 5)).map f.toEmbedding := by simpa [O] using outside
      obtain ⟨j,_,rfl⟩ := mem_map.mp inside
      have eq : n (f j) = (SimpleGraph.cycleGraph 5).neighborFinset j := by ext k; simp [n,f.map_rel_iff]
      change (n (f j)).card = 2
      rw [eq,SimpleGraph.card_neighborFinset_eq_degree]
      exact SimpleGraph.cycleGraph_degree_three_le
  let label (x : V) : Fin 5 := if h : x = z then i else Classical.choose ((profile x).2 (full x h))
  have witness (x : V) (h : x ≠ z) : n x = {label x-1,label x+1} := by
    simp only [label,dif_neg h]
    exact (Classical.choose_spec ((profile x).2 (full x h))).1
  have apart {x y : V} (xy : G.Adj x y) : Disjoint (n x) (n y) :=
    disjoint_left.mpr fun k hk hj => ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨xy,(mem_filter.mp hk).2,(mem_filter.mp hj).2⟩)
  by_cases good : ∃ q : Fin 5, ∀ x, G.Adj z x → (SimpleGraph.cycleGraph 5).Adj q (label x)
  · obtain ⟨q,hq⟩ := good
    refine Or.inl ⟨⟨fun x => if x=z then q else label x,?_⟩⟩
    intro x y xy
    by_cases hx : x=z
    · subst x
      simpa [xy.ne.symm] using hq y xy
    by_cases hy : y=z
    · subst y
      simpa [hx] using (hq x xy.symm).symm
    simp only [if_neg hx,if_neg hy]
    have dis := apart xy
    rw [witness x hx,witness y hy] at dis
    have fullPairs : ∀ a b : Fin 5, Disjoint ({a-1,a+1} : Finset (Fin 5)) {b-1,b+1} →
        (SimpleGraph.cycleGraph 5).Adj a b := by decide
    exact fullPairs _ _ dis
  push Not at good
  obtain ⟨x,zx,badX⟩ := good (i-1)
  obtain ⟨y,zy,badY⟩ := good (i+1)
  have avoids (a : V) (za : G.Adj z a) : i ∉ ({label a-1,label a+1} : Finset (Fin 5)) := by
    rw [← witness a za.ne.symm]
    apply disjoint_left.mp (apart za)
    simp [zi]
  have leftFail : ∀ i j : Fin 5, i ∉ ({j-1,j+1} : Finset (Fin 5)) →
      ¬ (SimpleGraph.cycleGraph 5).Adj (i-1) j → {j-1,j+1} = ({i+1,i+3} : Finset (Fin 5)) := by decide
  have rightFail : ∀ i j : Fin 5, i ∉ ({j-1,j+1} : Finset (Fin 5)) →
      ¬ (SimpleGraph.cycleGraph 5).Adj (i+1) j → {j-1,j+1} = ({i+2,i+4} : Finset (Fin 5)) := by decide
  have X := (witness x zx.ne.symm).trans (leftFail i _ (avoids x zx) badX)
  have Y := (witness y zy.ne.symm).trans (rightFail i _ (avoids y zy) badY)
  have rotation : ∀ i a b : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b →
      (SimpleGraph.cycleGraph 5).Adj (i+a) (i+b) := by decide
  apply Or.inr
  apply wagner_pattern G (fun j => f (i+j)) (fun a b h => f.map_rel_iff.mpr (rotation i a b h)) z x y
  · simpa using edge₀
  · exact zx
  · exact zy
  · exact (mem_filter.mp (show i+1 ∈ n x by simp [X])).2
  · exact (mem_filter.mp (show i+3 ∈ n x by simp [X])).2
  · exact (mem_filter.mp (show i+2 ∈ n y by simp [Y])).2
  · exact (mem_filter.mp (show i+4 ∈ n y by simp [Y])).2

/-- Four edges among the five vertices outside any induced pentagon give
the seventeen-deletion bound on the original twenty-two vertices. -/
theorem degree_eleven_exterior_four (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    ∀ f : SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) H,
      pentagonExteriorEdges H f = 4 → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H f four
  by_cases he : H.edgeFinset.card = 18
  swap
  · exact degree_eleven_except_eighteen G ht hn v dv he
  have ten : Fintype.card R = 10 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  rcases pentagon_four_alternatives H (induced_tri G ht R) ten he f four with hom | core
  · exact degree_eleven_pentagon_hom G ht hn v dv hom
  · exact degree_eleven_wagner G ht hn v dv core

/-- An outstanding degree-eleven obstruction contains no Wagner graph and
every one of its induced pentagons leaves five or six exterior edges. -/
theorem degree_eleven_exterior_five_or_six (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    (∃ c, loss G c ≤ 34) ∨ (H.edgeFinset.card = 18 ∧
      Nonempty (SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) H) ∧
      ¬ Nonempty (H →g SimpleGraph.cycleGraph 5) ∧ ¬ ContainsWagner H ∧
      ∀ f : SimpleGraph.Embedding (SimpleGraph.cycleGraph 5) H,
        pentagonExteriorEdges H f = 5 ∨ pentagonExteriorEdges H f = 6) := by
  classical
  intro R H
  by_cases cut : ∃ c, loss G c ≤ 34
  · exact Or.inl cut
  obtain ⟨he,cycle,nh,ext⟩ := (degree_eleven_exterior_obstruction G ht hn v dv).resolve_left cut
  refine Or.inr ⟨he,cycle,nh,fun core => cut (degree_eleven_wagner G ht hn v dv core),fun f => ?_⟩
  have bounds := ext f
  change 4 ≤ pentagonExteriorEdges H f ∧ pentagonExteriorEdges H f ≤ 6 at bounds
  have ne : pentagonExteriorEdges H f ≠ 4 := fun eq => cut (degree_eleven_exterior_four G ht hn v dv f eq)
  omega

-- The census removes a vertex of degree at most the average. At each
-- order the minimum retained edge count is forced by this deletion.
private def censusFloor (n : ℕ) : ℕ :=
  (#[0,0,1,2,3,5,7,9,12,15,18] : Array ℕ)[n]?.getD 0

private def censusSize (n : ℕ) : ℕ :=
  (#[1,1,1,1,3,3,7,18,37,93,242] : Array ℕ)[n]?.getD 0

-- A graph stores its edge count in the low five bits, followed by the
-- strict lower triangle of its adjacency matrix, one row at a time.
private def censusGraphs : ℕ → Array ℕ
  | 0 => #[
      0x0]
  | 1 => #[
      0x0]
  | 2 => #[
      0x21]
  | 3 => #[
      0x62]
  | 4 => #[
      0x163,0x263,0x664]
  | 5 => #[
      0x3165,0x6265,0x3666]
  | 6 => #[
      0x33167,0x53167,0x8b167,0xc3167,0x33668,0x4b668,0xcb669]
  | 7 => #[
      0x633169,0xa33169,0x1133169,0x1833169,0x3033169,0xc53169,0x1853169,0x118b169,0x188b169,
      0x18c3169,0x63366a,0x93366a,0x193366b,0x114b66a,0x304b66a,0xcb669,0x1cb66a,0x19cb66c]
  | 8 => #[
      0x3863316c,0xc463316c,0xe063316c,0x1c063316c,0x38a3316c,0xc4a3316c,0xe0a3316c,0x144a3316c,
      0x1c0a3316c,0x3913316c,0xc513316c,0xe113316c,0xc583316c,0x3b03316c,0xc703316c,0x38c5316c,
      0x1c0c5316c,0x19185316c,0x398c316c,0x1863366c,0x6463366d,0x2493366c,0x6493366d,0xc493366d,
      0x1c093366d,0x6593366e,0xa593366e,0x10993366d,0x11993366e,0x18193366d,0x18914b66d,0x640cb66c,
      0x641cb66d,0x981cb66d,0x659cb66f,0x999cb66f,0x1999cb670]
  | 9 => #[
      0x1c3863316f,0x623863316f,0x703863316f,0xe03863316f,0x1223863316f,0x62c463316f,0x70c463316f,
      0xa2c463316f,0xb0c463316f,0xe0c463316f,0x10cc463316f,0x114c463316f,0x190c463316f,0x70e063316f,
      0xb0e063316f,0xe0e063316f,0x10ce063316f,0x182e063316f,0xe1c063316f,0x10dc063316f,0x115c063316f,
      0x1c38a3316f,0x6238a3316f,0x7038a3316f,0xa238a3316f,0xe038a3316f,0x12238a3316f,0x18238a3316f,
      0x62c4a3316f,0xe0c4a3316f,0xa2e0a3316f,0x10ce0a3316f,0x182e0a3316f,0x188e0a3316f,0xe144a3316f,
      0x119c0a3316f,0x703913316f,0x1223913316f,0x1603913316f,0x62c513316f,0x70c513316f,0x10cc513316f,
      0x10ce113316f,0x184e113316f,0x62c583316f,0x10cc583316f,0x623b03316f,0x62c703316f,0x10cc703316f,
      0x1c38c5316f,0x1c398c316f,0x3264633670,0x5264633670,0xc264633670,0x10c64633670,0x1c064633670,
      0x3264933670,0x6264933670,0xe064933670,0x62c4933670,0x70c4933670,0x10cc4933670,0x184c4933670,
      0xe1c0933670,0x3265933671,0x5265933671,0x7265933672,0x8465933670,0x8c65933671,0xc065933670,
      0x18065933670,0x18465933671,0x18c65933672,0x1c065933671,0x62a5933671,0x72a5933672,0xc0a5933670,
      0x8d09933670,0x8d19933671,0xc119933670,0xc98914b670,0x32640cb66f,0x4c640cb66f,0x32641cb670,
      0x4c641cb670,0x4c981cb670,0x130981cb670,0x32659cb672,0xcc659cb673,0x180999cb671,0x1999cb670,
      0x3999cb671,0xcd999cb674]
  | 10 => #[
      0x1c1c38633172,0x621c38633172,0x701c38633172,0xe01c38633172,0x1221c38633172,0x3021c38633172,
      0x626238633172,0x706238633172,0xa26238633172,0xb06238633172,0xe06238633172,0x1226238633172,
      0x1606238633172,0x1826238633172,0x1a06238633172,0x20c6238633172,0x2146238633172,
      0x2906238633172,0x3806238633172,0x707038633172,0xb07038633172,0xe07038633172,0xe0e038633172,
      0x122e038633172,0x20ce038633172,0x214e038633172,0x302e038633172,0x1232238633172,
      0x1432238633172,0x20d2238633172,0x2152238633172,0x2512238633172,0x2c12238633172,0x6262c4633172,
      0x7062c4633172,0xa262c4633172,0xb062c4633172,0xe062c4633172,0x10c62c4633172,0x11462c4633172,
      0x19062c4633172,0x30462c4633172,0x31062c4633172,0x38062c4633172,0xa270c4633172,0xb070c4633172,
      0xe070c4633172,0x10c70c4633172,0x11470c4633172,0x19070c4633172,0x20c70c4633172,0x28270c4633172,
      0x30470c4633172,0x38070c4633172,0xc2a2c4633172,0xd0a2c4633172,0xe0a2c4633172,0x10ca2c4633172,
      0x114a2c4633172,0x190a2c4633172,0x304a2c4633172,0x310a2c4633172,0xb0b0c4633172,0xd0b0c4633172,
      0xe0b0c4633172,0x10cb0c4633172,0x114b0c4633172,0x190b0c4633172,0x20cb0c4633172,0x242b0c4633172,
      0x304b0c4633172,0xe0e0c4633172,0x10ce0c4633172,0x114e0c4633172,0x190e0c4633172,0x20ce0c4633172,
      0x214e0c4633172,0x304e0c4633172,0x310e0c4633172,0x10d0cc4633172,0x1150cc4633172,
      0x1910cc4633172,0x2610cc4633172,0x11514c4633172,0x11914c4633172,0x19114c4633172,
      0x22314c4633172,0x26114c4633172,0x28314c4633172,0x2a114c4633172,0x19190c4633172,
      0x20d90c4633172,0x22390c4633172,0x26190c4633172,0xb070e0633172,0x18270e0633172,0x30270e0633172,
      0x30470e0633172,0x38070e0633172,0xd0b0e0633172,0xe0b0e0633172,0x182b0e0633172,0x302b0e0633172,
      0x304b0e0633172,0xe0e0e0633172,0x182e0e0633172,0x10d0ce0633172,0x1830ce0633172,0x2610ce0633172,
      0x18382e0633172,0x21582e0633172,0x23182e0633172,0x26182e0633172,0xe0e1c0633172,0x10ce1c0633172,
      0x114e1c0633172,0x302e1c0633172,0x304e1c0633172,0x310e1c0633172,0x10d0dc0633172,
      0x1150dc0633172,0x11915c0633172,0x22315c0633172,0x1c1c38a33172,0x701c38a33172,0x1221c38a33172,
      0x3021c38a33172,0x626238a33172,0xa26238a33172,0xe06238a33172,0x1826238a33172,0x1a06238a33172,
      0x20c6238a33172,0x2146238a33172,0x2186238a33172,0x3806238a33172,0xa27038a33172,0x1227038a33172,
      0x20c7038a33172,0x2887038a33172,0x3027038a33172,0xc2a238a33172,0xe0a238a33172,0x122a238a33172,
      0x1a0a238a33172,0x218a238a33172,0xe0e038a33172,0x214e038a33172,0x218e038a33172,0x1232238a33172,
      0x20d2238a33172,0x2152238a33172,0x2192238a33172,0x2512238a33172,0x2892238a33172,
      0x1838238a33172,0x2158238a33172,0x2198238a33172,0x6262c4a33172,0xe062c4a33172,0x10c62c4a33172,
      0x11862c4a33172,0x30862c4a33172,0xe0e0c4a33172,0x118e0c4a33172,0x218e0c4a33172,0x188a2e0a33172,
      0x218a2e0a33172,0x10d0ce0a33172,0x1830ce0a33172,0x1890ce0a33172,0x2610ce0a33172,
      0x18982e0a33172,0x22388e0a33172,0x118e144a33172,0x218e144a33172,0x308e144a33172,
      0x28319c0a33172,0x1c07039133172,0x1232239133172,0x1612239133172,0x20d2239133172,
      0x2152239133172,0x2912239133172,0x1616039133172,0x20d6039133172,0x6262c5133172,0x7062c5133172,
      0x10c62c5133172,0x10c70c5133172,0x20c70c5133172,0x28470c5133172,0x10d0cc5133172,
      0x2430cc5133172,0x2510cc5133172,0x2610cc5133172,0x2c10cc5133172,0x10d0ce1133172,
      0x2430ce1133172,0x2510ce1133172,0x2610ce1133172,0x18984e1133172,0x6262c5833172,0x10c62c5833172,
      0x10d0cc5833172,0x2430cc5833172,0x2510cc5833172,0x62623b033172,0x122623b033172,0x160623b033172,
      0x20c623b033172,0x6262c7033172,0x10c62c7033172,0x10d0cc7033172,0x2230cc7033172,0x2310cc7033172,
      0x2610cc7033172,0x1c1c38c53172,0x3021c38c53172,0x1c1c398c3172,0x1221c398c3172,0x3021c398c3172,
      0x3003264633672,0x3003264933672,0x30070c4933672,0x7265933672,0x1048465933672,0x1088465933672,
      0x140c065933672,0x2018465933672,0x18c65933672,0x72a5933672,0x120c0a5933672,0x3232640cb672,
      0x3804c640cb672,0x3004c641cb672,0x20330981cb672,0x28130981cb672,0x20201999cb672,0x203999cb672,
      0x403999cb672,0x1003999cb672]
  | _ => #[]

-- Each expansion contains its neighborhood mask (nine bits), the target
-- graph index (eight bits), and a permutation (four bits per vertex).
-- The kernel checks both that every admissible mask occurs and that each
-- displayed permutation identifies the extension with its target.
private def censusSteps : ℕ → Array (List ℕ)
  | 0 => #[
    [
      0x0]]
  | 1 => #[
    [
      0x200001]]
  | 2 => #[
    [
      0x4200001,0x4020002]]
  | 3 => #[
    [
      0x64200001,0x64200202,0x62400204,0x64200406]]
  | 4 => #[
    [
      0x864200006,0x84620000a,0x84260000c],
    [
      0x468020006,0x486200009,0x86420020c],
    [
      0x684200001,0x648020002,0x640820004,0x864200406,0x604280008,0x846020409]]
  | 5 => #[
    [
      0xa864200006,0xa86420020a,0xa86240020c,0xa864200411,0xa864200618],
    [
      0x4a68020606,0x4a86200609,0x4280a6060c,0x48a2600611,0x482a060612],
    [
      0x6a84200001,0x6a48020402,0x6a40820404,0xa864200806,0x6a04280008,0xa864200a09,0x60a4280010,
      0xa684200a11,0xa604280a18,0xa864200c19]]
  | 6 => #[
    [
      0xca864200006,0xca86420020a,0xca86240020c,0xca864200411,0xca864200618,0xc8a64200421,
      0xc8a64200628,0xca864200830],
    [
      0xac864200206,0xa8c4620020a,0xca864200a0c,0xa64c8020211,0xca864200c18,0xa468c020221,
      0xc8a46200c24,0xc64a8020a30],
    [
      0xac864200406,0x6a4c802020a,0x6a4c082020c,0xca864200e11,0xca864201018,0xa486c200422,
      0xa4862c00424,0x604ca820228],
    [
      0xac864200606,0xac864200c0a,0xac862400c0c,0xac864201011,0xca864201218,0xc60a4281221,
      0x482ca060c22,0x482c0a60c24],
    [
      0x6ca84200001,0x6ca48020e02,0x6ca40820e04,0xca864201406,0x6ca04280008,0xca864201609,
      0x6c0a4280010,0xca684201611,0xca604281618,0xca864201819,0x60ca4280020,0xc6a84201621,
      0xc6a04281628,0xc8a64201829,0xc60a4281630,0xc86a4201831,0xc86042a1838],
    [
      0x6ca84200401,0x6ac48020402,0x6ac40820404,0xac864201606,0x6ca04280408,0xa8c46021609,
      0x6c0a4280810,0xca864201a11,0xca804261a18,0x8ac46021819,0x60c4a820820,0xc8a46021a22,
      0xc8a40621a24,0x8ca64201826,0xca864201c30],
    [
      0xca864201e00,0xca864202001,0xc8a46022002,0xc8a40622004,0xac864201806,0xca804262008,
      0xa8c46021809,0xca084262010,0xa84c6021811,0xa84260c1818,0xca864202219,0xc0a48622020,
      0xa486c201822,0xa4862c01824,0xc8a46022226]]
  | 7 => #[
    [
      0xeca86420000e,0xeca864200231,0xeca864200438,0xeac864200251,0xeac864200458,0xea8c64200261,
      0xea8c64200468,0xeca864200670],
    [
      0xeca86420080e,0xeca864200a31,0xeca864200c38,0xeca864200e51,0xec8a64200e61,0xeca864201070],
    [
      0xeca86420120e,0xeca864201431,0xeca864201638,0xaec864200246,0xcea864200e4a,0xcea862400e4c,
      0x60e4ca820c68],
    [
      0xa6c0e428040e,0xeca864201831,0xc426a8e0c38,0xaec864200446,0x64eca820c61],
    [
      0xeca864201a0e,0xeca864201c31,0xc426a8e0438,0xcea864200646,0xcea86420104a,0xcea86240104c],
    [
      0xeca864201e0e,0xa6e4c0821031,0xae64c8021051,0xae468c021061,0xeca864202070],
    [
      0x46ce0a82160e,0x46a0ec281631,0xaec864200c46,0xae468c020c61,0xeca864202264],
    [
      0x6a84ce02080e,0xace864201426,0x6ae4c802082a,0x6ae4c082082c,0xaec864201446,0x6ea4c802084a,
      0x6ea4c082084c,0xae486c201462,0xae4862c01464,0x6e04ca820868],
    [
      0xa6c0e428160e,0xace864201826,0xa640ec28162a,0xa640e2c8162c,0xaec864201646,0xae486c201662,
      0xae4862c01664],
    [
      0xeca86420240e,0x4c026a8e0c26,0x40c26a8e0c46,0xe4280ca62461,0x4a82ec060c62,0x4a82e0c60c64],
    [
      0xeca864202606,0x6ca8e4200009,0x6cae84200011,0x6cae04280018,0xeca864202819,0x6cea84200021,
      0x6cea04280028,0xec8a64202829,0x6ce0a4280030,0xec86a4202831,0xec86042a2838,0x6eca84200041,
      0x6eca04280048,0xe8ca64202849,0x6ec0a4280050,0xe8c6a4202851,0xe8c6042a2858,0x6e0ca4280060,
      0xe86ca4202861,0xe86c042a2868,0xe860c42a2870],
    [
      0xc6a8e4200006,0xeca864202a09,0x6cae84201211,0x6cae04281218,0xeca864202c19,0x6cea84201221,
      0x6cea04281228,0xec8a64202c29,0xc6a8e4201a30,0xeca864202e31,0xeca804262e38,0xc6a8e4200842,
      0xc6a8e2400844,0x8eca64202846,0x6ec0a4280450,0x6e0ca4280460,0xeca864203070],
    [
      0x6eca84200201,0x6ace48021402,0x6ace40821404,0xcea864202806,0x6eca04280208,0xcea864202c09,
      0x6ec0a4280210,0xcea684202c11,0xcea604282c18,0xeca864203219,0x6e0ca4280620,0xce6a84202e21,
      0xce6a04282e28,0xeca864203429,0xce60a4282e30,0xeca684203431,0xeca604283438,0x60ce4a821c40,
      0xeca864203642,0xeca862403644,0xeca864203846,0xeca864203a60],
    [
      0xa6ce84201206,0xac864e020809,0xa8c46e020811,0xca864e021e18,0x8eac46023619,0xa64c8e200e22,
      0xa64c82e00e24,0xace684202e26,0x6ce0a4281630,0xa468ce200e42,0xa468c2e00e44,0xaec864202e46,
      0x6eca04281648,0x6c0e4a821060,0xeca864203c62,0xeca862403c64],
    [
      0xc6e0a4280406,0xc60e4a820409,0xc6e0a4281611,0xc6e0842a1618,0x8eac46023a19,0xc60e4a821622,
      0xc60e48a21624,0x8eca64203a26,0xca864e022430,0xc60e4a820c41,0xc6e0a4280c42,0xc6e0a2480c44,
      0xaec864203046,0xc60e2a840c48,0xae8c46023049],
    [
      0xeca864203e19,0xec8a46023e26,0x6eca4280646,0x6ce4a820649,0x6c4ea820651,0x6c42a8e0658,
      0x64cae280662,0x64ca2e80664],
    [
      0xc6ea84200206,0xc6ea84201409,0xc6e8a4201411,0xc6ea84201c18,0xeca864204019,0xc64a8e200222,
      0xc64a82e00224,0xeca864204226,0xc6ea84200a42,0xc6ea82400a44,0x6cea84202e46,0xc6ea84201848,
      0xc6e8a4201850,0xae84260c3a58,0xc62a8e400a60,0x6c4a8e202e62,0x6c4a82e02e64],
    [
      0xcea864203e00,0xcea864204001,0xce8a46024202,0xce8a40624204,0xaec864203206,0xcea804264008,
      0xae8c46023809,0xcea084264010,0xae84c6023811,0xae84260c3818,0xeca864204419,0xce0a48624220,
      0xae486c203222,0xae4862c03224,0xeca864204626,0xc0ea48624240,0xa4e86c203242,0xa4e862c03244,
      0xeac864204646,0xa4286ec03260,0xea486c204662,0xea4862c04664,0xeca864204866]]
  | 8 => #[
    [
      0x10eca86420000e,0x10eca864200231,0x10eca864200438,0x10eac864200251,0x10eac864200458,
      0x10ea8c64200261,0x10ea8c64200468,0x10eca864200670,0x10eca864200891,0x10ec8a642008a1,
      0x100ca8642e02b0,0x10e8ca642008c1,0x100ac8642e02d0,0x100a8c642e02e0],
    [
      0xf0ca86420020e,0x10eca864200a31,0x10eca864200c38,0x10eca864200e51,0x10eca864201058,
      0x10ec8a64200e61,0x10ec8a64201068,0x10eca864201270,0x10eca864201486,0x10eca86420168a,
      0x10eca86240168c,0x10eca8642018c8],
    [
      0xf0ca86420040e,0xf0ca864200c31,0x10eca864201a38,0xf0ac864201051,0x10eca864201c58,
      0xf0a8c64201061,0x10ec8a64201c68,0x10eca864201e70,0x10eca864202086,0x10eca8642022c1],
    [
      0xf0ca86420060e,0xf0ca864201231,0xf0ca864201e38,0xf0ac864201251,0xf0ac864201e58,
      0xf0a8c64201261,0xf0a8c64201e68,0x10eca864202470,0x10eca864202686,0x10eca86420288a,
      0x10eca86240288c],
    [
      0x10eca864202a0e,0x10eca864202c31,0x10eca864202e38,0x10eca864203051,0x10ec8a64203061,
      0x10eca864203270,0x10eca864203491,0x10ec8a642034a1,0x100ca8642e2cb0,0x10eca8642036c1,
      0x60caf042830d0,0x60ceb042830e0],
    [
      0xf0ca864202c0e,0x10eca864203831,0xca643080e1838,0xea704c8022c51,0xea650c8022c61,
      0x10eca864203a70,0x10a6e4c8023886,0xe4ca870202c8a,0x10a6e4c8023a8c,0xc50a862e018c4],
    [
      0xf0ca864202e0e,0xac643080e1831,0xa8642ec102238,0x10eca864203c51,0x10ec8a64203c61,
      0xc10426a8e1c70,0x10eca864203e86,0x10eca8642040c1,0x10eca8642042c4],
    [
      0xf0ca86420300e,0xae704c8022c31,0xf0ca864203c38,0xa846ed0021651,0x8e506ac023061,
      0x10eca864204470,0xaf0c864201686,0xa48cf06202c8a,0x10846eac02448c,0xe8470ac023ca8],
    [
      0xf0ca86420320e,0xf0ca864203a31,0xd0426a8e1c38,0xf0ca864204451,0xf0c8a64204461,0xe40a8702c3a70,
      0xcf0a864202886,0xa48e1062c328a,0x10eca86420468c],
    [
      0xa86cf0420020e,0x86b04ce023431,0x10eca864204838,0xaf0c864200246,0xcf0a86420304a,
      0xcf0a86240304c,0x6b00ce4281c68,0x10eca864204a91,0x84d06ae0234a1,0x10eca864204cb0,
      0x1086aec42048e0],
    [
      0x68b04ce02340e,0x10eca864204e31,0x10eca864205038,0xcf0a864200e46,0x6af04c8022c4a,
      0x6af04c0822c4c,0x700e4ca823e68,0x10eca864205286,0x6eb04c802348a,0x6eb04c082348c,
      0xc50a86e200ec2,0xc50a862e00ec4,0x60f04ca822cc8],
    [
      0xf0ca86420480e,0xf0ca864205031,0xa8c430e062e38,0xb0ec864201046,0xcf0a864203c4a,
      0xcf0a862403c4c,0xc10246a8e4268,0x10eca864205486,0x10eca8642056c2,0x10eca8624056c4],
    [
      0xce6a10428100e,0x10eca864205831,0x10c426a8e3e38,0xcf0a864201046,0x1064eca823e61,
      0x10eca864205a86,0xc46a10e28108a,0xc46a102e8108c,0xc50a86e2010c2,0xc50a862e010c4],
    [
      0xca6e10428060e,0x10eca864205c31,0x10c426a8e1a38,0xcf0a864200646,0xcf0a86420324a,
      0xcf0a86240324c,0x10a6e0c4285c91,0x10a60ec4285ca1,0x100ca8642e5cb0,0x470eca821ac1],
    [
      0xf0ca864205c0e,0x10eca864205e31,0x10c426a8e2038,0xcf0a864201246,0xcf0a864203a4a,
      0xcf0a862403a4c,0x10eca864206086,0xe4ca870205c8a,0xe4ca863005c8c,0xc50a86e2012c2,
      0xc50a862e012c4,0xc30a86e403ac8],
    [
      0x10eca86420620e,0xae704c0824431,0xaf064c8024451,0xaf0468c024461,0x6b0c0e4284670,
      0xa46d00e824c91,0xa470ce0824ca1,0xa2704c08e44b0,0xa506ce8024cc1,0xa3064c80e44d0,
      0xa30468c0e44e0],
    [
      0xa70c0e428460e,0xb06e4c0824631,0xb0e64c8024651,0xb0e468c024661,0xa8e430c064670,
      0xaf0c864204686,0xaf08c4620468a,0xae90c4260468c],
    [
      0xac700e248420e,0xa6ce300844231,0xb0ec864204246,0xb0e468c024261,0xa84300ec64264,
      0xaf08c4620428a,0xaf064c8024291,0xa4902e0c64298],
    [
      0x10eca86420640e,0xca700e4282226,0xcb060e4282246,0x4ca8e30604061,0x50a82ec064062,
      0xcb060e2484064,0x104ca68e026491,0xc470e0a8222a1,0xc506e0a8222c1,0xc306e0a8440e0],
    [
      0x6ca90e4200019,0x6cb08e4200029,0x6cb0e84200031,0x6cb0e04280038,0x6d0a8e4200049,
      0x6d0ae84200051,0x6d0ae04280058,0x6d0ea84200061,0x6d0ea04280068,0x6d0e0a4280070,
      0x70ca8e4200089,0x70cae84200091,0x70cae04280098,0x70cea842000a1,0x70cea042800a8,
      0x70ce0a42800b0,0x70eca842000c1,0x70eca042800c8,0x70ec0a42800d0,0x70e0ca42800e0],
    [
      0xc6a90e4200006,0x70ca8e4200809,0x70cae84200811,0x70cae04280818,0x10eca864206619,
      0x70cea84200221,0x70cea04280228,0x10eca864206829,0x70ce0a4280230,0x10eca684206831,
      0x10eca604286838,0x70eca84200241,0x70eca04280248,0x10eac864206849,0x70ec0a4280250,
      0x10eac684206851,0x10eac604286858,0x70e0ca4280660,0x10eca864206a61,0x10eca804266a68,
      0x10eca084266a70,0xc6a90e4202a82,0xc6a90e2402a84,0x10eca864206c86,0x6ec10a42820a0,
      0x6e0d0a42820c0,0x10eca864206ee0],
    [
      0x8ca704e020819,0x8cb064e020829,0xca9064e023631,0xca9062e043638,0x870cae4200846,
      0x6c10e4a821a70,0x906cae4200886,0x60d0e4a821ab0,0xd06a8e42036c2,0xd06a8e24036c4,
      0x70ec0a4281ad0,0x70e0ca4281ae0],
    [
      0xd06a8e4200806,0xc8a704e020809,0x70cae84204a11,0x70cae04284a18,0x10eca864207019,
      0xc8a704e023421,0xc8a702e043428,0xa8d0e46026829,0x70ce0a4285c30,0x10eca864207231,
      0x10eca804267238,0xd06a8e4203442,0xd06a8e2403444,0xaf0c864206846,0x6f0c0a4280c50,
      0x70e0ca4281e60,0x10eca864207470,0x6ead048024a82,0x6ead040824a84,0x108ace46027086,
      0x60d0e4a820ca0,0x60ed04a825cc0,0x108ace460272c2,0x108ace406272c4,0x108ace460274e0],
    [
      0xd06a8e4200206,0xac9064e023609,0xa8d046e023411,0x70cae04284c18,0xf0ca864207219,
      0xa8c506e023421,0x70cea04284c28,0xf0c8a64207229,0xd06a8e4205c30,0x10eca864207631,
      0x10eca864207838,0xd06a8e4202c42,0xd06a8e2402c44,0x90eca64206a46,0x6f0a0c4281050,
      0x6f00ac4281060,0xcf060a4287470,0xc46a90e201682,0xc46a902e01684,0x10eca864207a86,
      0x6ed0a04285488,0x60ce50a823ac0,0x10eca864207cc2,0x10eca862407cc4],
    [
      0xd06a8e4200406,0xc610e4a821a09,0xd06a8e4204811,0xc70e0842a4818,0xf0ca864207419,
      0xd068ae4204821,0xc700e842a4828,0xf0c8a64207429,0xc06430a8e1a30,0xed060a4287431,
      0xed060842a7438,0xd06a8e4202e42,0xd06a8e2402e44,0x90eca64206e46,0x70ec0a4282250,
      0x70e0ca4282260,0x10eca864207e70,0x6f0a8c4202281,0xc70e0a4282e82,0xc70e0a2482e84,
      0x8f060c42a6e86,0x6f0a8042c2288,0x6c10e4a827e89],
    [
      0x70eca84200a01,0x70ace48025202,0x70ace40825204,0xd0ea864206606,0x70eca04280a08,
      0xd0ea864207009,0x70ec0a4280a10,0xd0ea684207011,0xd0ea604287018,0x10eca864208019,
      0x70e0ca4282420,0xd0e6a84207621,0xd0e6a04287628,0x10eca864208229,0xd0e60a4287630,
      0x10eca684208231,0x10eca604288238,0x10eca864208439,0x700ce4a826040,0x10eca864208642,
      0x10eca862408644,0x10eca864208846,0x10eca864208a60,0x610ce4a826080,0x10cea864208682,
      0x10cea862408684,0x10cea864208886,0x10cea864208aa0,0x10eca864208cc0,0x10eca864208ec2,
      0x10eca862408ec4,0x10eca8642090c6,0x10eca8642092e0],
    [
      0x70eca84200e01,0x6cb0e48020e02,0x6cb0e40820e04,0xd0ea864206806,0x70eca04280e08,
      0xca90e46026809,0x70ec0a4281210,0xd0ea684207211,0xd0ea604287218,0xf0ca864208219,
      0x6f00ca4281220,0xcf06a84207221,0xcf06a04287228,0xed08a64208229,0xd0e60a4287830,
      0x10eca864209431,0x10eca804269438,0x10eca864209639,0x6c10e4a821240,0xca70e48027242,
      0xca70e40827244,0xea90c46028246,0x10eca864209860,0x60cf04a821280,0xc6af048027282,
      0xc6af040827284,0xe8ad046028286,0x10ce8a64209890,0xc610e4a8278c0,0x10a8ec460294c2,
      0x10a8ec406294c4,0x10a8ec460296c6],
    [
      0xac690e4202a06,0xa6ed048024a09,0xa6ec508024a11,0xa6ec428104a18,0xf0ca864208619,
      0x6c50a8e201621,0x6c50a0e281628,0xac70e48027229,0x6c500ae281630,0xac704e8027231,
      0xac704280e7238,0xa84d0e6202a42,0xca690e4206244,0x10eca864209a46,0x6c10e4a825060,
      0x70eca84201681,0x70ace40825084,0x70eca04281688,0xb08ce46027289,0x70ec0a4281690,
      0xb08c4e6027291,0xb08c4260e7298,0x70e0ca42828a0,0xd0e6a84207ca1,0xd0e6a04287ca8,
      0xd0e60a4287cb0],
    [
      0x70eca84201401,0x70ace48024e02,0x70ace40824e04,0xd0ea864206c06,0x70eca04281408,
      0xb08ce46027009,0x70ec0a4281410,0xb08c4e6027011,0xb08c4260e7018,0xf0ca864208819,
      0x70e0ca4282620,0xd0e6a84207a21,0xd0e6a04287a28,0xae90c46028229,0xd0e60a4287a30,
      0xae904c6028231,0xae904260c8238,0x8ead046029639,0x700ce4a825e40,0xf0ca864209a42,
      0xf0ca862409a44,0x10eca864209c46,0x10eca864209e60,0x60ed0a4281480,0xa48d0e6027081,
      0xa48d0260e7088,0xe8cb064208889,0xa48c3060e7090,0xe8ca704208891,0xe8ca604308898,
      0xf0ca864209099,0xc0e70a4287aa0,0xa490ec60282a1,0xa490e260c82a8,0xb08ec460296a9,
      0xa4902e60c82b0,0xb08e4c60296b1,0xb08e4260c96b8],
    [
      0xc6e10a4282006,0xc610e4a820c09,0xc6104ea820c11,0xc61042a8e0c18,0xf0ca864208a19,
      0xc6e10a4285421,0xc6e10842a5428,0xf0ca864209829,0xc6e09042a5430,0xf0ca684209831,
      0xf0ca604289838,0xc610e4a825042,0xc610e48a25044,0xf0ca864209e46,0xca690e4206460,
      0x70eca84201881,0xc6e10a4283e82,0xc6e10a2483e84,0xd0ea864206e86,0x70eca04281888,
      0xb08ce46027489,0x70ec0a4281890,0xb08c4e6027491,0xb08c4260e7498],
    [
      0xac70e84203006,0xa6cf048023009,0xa6ec508023011,0x6b04c0e284418,0xad06e48027c19,
      0xa904ce6203022,0x70ac4e0824424,0xb0ce684207c26,0x6d00e4a825630,0xa850ec6203042,
      0x70cae40824444,0xb0ec864207c46,0x6c104ea825648,0x6ec104a824460,0xa8e506c207c62,
      0x10eca86420a064,0xa48f06c023081,0x6f0ac40825684,0x6d0ea04284488,0xaf08c46027c89,
      0x6cf00a4284490,0xae904c6027c91,0x10ce8a4602a098],
    [
      0x10eca86420a219,0x10eca86420a426,0x106eca4282446,0x106ce4a822649,0x106c4ea822651,
      0x106c42a8e2658,0x1064cae282462,0x1064ca2e82464,0x10ace86420a486,0x10ac486e20a4a2,
      0x10ac4862e0a4a4,0x470cae2824c2,0x470ca2e824c4,0x462cb0e824e0],
    [
      0xd06ea84200a06,0xd06ea84204e09,0xd06e8a4204e11,0xd06ea84205e18,0x10eca86420a619,
      0xd064a8e200a22,0xd064a82e00a24,0x10eca86420a826,0xd06ea84203842,0xd06ea82403844,
      0x70cea84207646,0xd06ea84205848,0xd06e8a4205850,0xaf084260c9e58,0xd062a8e403860,
      0x70c4a8e207662,0x70c4a82e07664,0xc470a8e200a82,0xc470a82e00a84,0x10ace86420a886,
      0xc462a90e00aa0,0x10ac486e20a8a2,0x10ac4862e0a8a4,0xc270a8e4038c0,0x64d0a8e2076c2,
      0x64d0a82e076c4,0x64c2a90e076e0],
    [
      0xd06ea84201406,0xd06ea84205209,0xd06e8a4205211,0xd06ea84206018,0xf0ca86420a819,
      0xd064a8e201422,0xd064a82e01424,0x10eca86420aa26,0x70cae48023842,0x70cae40823844,
      0x70cea84207a46,0xd06ea84205a48,0xd06e8a4205a50,0xaf084260c8a58,0x70c0e4a823860,
      0x70c4a8e207a62,0x70c4a82e07a64,0xc86f0a4205281,0xca6f084206088,0xe8cb06420a889,
      0xca6e904206090,0xe8ca70420a891,0x10eca86420ac98,0xc86f0a4205ac0,0xa508e260c8ac8,
      0xa5082e60c8ad0],
    [
      0xd0ea86420a200,0xd0ea86420a601,0xd0e8a4602aa02,0xd0e8a4062aa04,0xb0ec864208006,
      0xd0ea80426a608,0xb0e8c46029c09,0xd0ea08426a610,0xb0e84c6029c11,0xb0e84260c9c18,
      0x10eca86420ae19,0xd0e0a4862aa20,0xb0e486c208022,0xb0e4862c08024,0xaed0864208426,
      0xd00ea4862aa40,0xb04e86c208042,0xb04e862c08044,0xaf0c864208446,0xb04286ec08060,
      0xaf0486c208462,0xaf04862c08464,0x10eca86420b066,0xc10ea4862aa80,0xa50e86c208082,
      0xa50e862c08084,0xb0ec864208486,0xa50286ec080a0,0xb0e486c2084a2,0xb0e4862c084a4,
      0x10cea86420b0a6,0xa43086ec080c0,0xb04e86c2084c2,0xb04e862c084c4,0x10cae86420b0c6,
      0xb04286ec084e0,0x10ca486e20b0e2,0x10ca4862e0b0e4],
    [
      0xd0ea86420a400,0xd0ea86420a801,0xcf08a4602a802,0xcf08a4062a804,0xb0ec864208806,
      0xd0ea80426a808,0xaf08c46028809,0xd0ea08426a810,0xaf084c6028811,0xaf084260c8818,
      0xead0864208419,0xcf00a4862a820,0xb0e486c208822,0xb0e4862c08824,0xeca9046028426,
      0xd00ea4862ac40,0xb04e86c208e42,0xb04e862c08e44,0xeca9046029646,0xb04286ec08e60,
      0xeca7048029662,0xeca7040829664,0xcf08a4602b066,0xc10ae8426ac80,0xa508ec6028e81,
      0xa508e260c8e88,0xead0864209689,0xa5082e60c8e90,0xead0684209691,0xead0604289698,
      0xd0ea86420b099,0x10eca86420b2c0],
    [
      0x10eca86420b400,0x10eca86420b601,0x10ce8a4602b602,0x10ce8a4062b604,0xb0ec864209006,
      0x10eca80426b608,0xaf08c46029009,0x10eca08426b610,0xaf084c6029011,0xaf084260c9018,
      0xf0ca86420b019,0x10ce0a4862b620,0xb0e486c209022,0xb0e4862c09024,0xed08a4602b026,
      0x10c0ea4862b640,0xb04e86c209042,0xb04e862c09044,0xec90a4602b046,0xb04286ec09060,
      0xec86a5002b062,0xec86a4102b064,0x10eca86420b866,0x100cae8426b680,0xa508ec6029081,
      0xa508e260c9088,0xe8cb06420b089,0xa5082e60c9090,0xe8ca70420b091,0xe8ca60430b098,
      0x10ce8a4602b899]]
  | 9 => #[
    [
      0x130eca86420000e,0x130eca864200231,0x130eca864200438,0x130eac864200251,0x130eac864200458,
      0x130ea8c64200261,0x130ea8c64200468,0x130eca864200670,0x130eca864200891,0x130ec8a642008a1,
      0x1300ca8642e02b0,0x130e8ca642008c1,0x1300ac8642e02d0,0x1300a8c642e02e0,0x12f0ca864200911,
      0x12f0c8a64200921,0x1210ca8642e0330,0x12f08ca64200941,0x1210ac8642e0350,0x1210a8c642e0360,
      0x130eca864200b81,0x6e0cb124280990,0x6e0d0b242809a0,0x6e10cb242809c0],
    [
      0x112eca86420020e,0x130eca864200c31,0x130eca864200e38,0x130eca864201051,0x130eca864201258,
      0x130ec8a64201061,0x130ec8a64201268,0x130eca864201470,0x130eca864201691,0x130ec8a642016a1,
      0x130eca8642018b0,0x130eca864201ac1,0x130eca864201cd0,0x130ec8a64201ce0,0x130eca864201f06,
      0x130eca86420210a,0x130eca86240210c,0x130eca864202348,0x130eca8642025c0],
    [
      0x112eca86420040e,0x112eca864200e31,0x130eca864202638,0x112eac864201251,0x130eca864202858,
      0x112ea8c64201261,0x130ec8a64202868,0x130eca864202a70,0x106ace124280e91,0x106ac0f24280ea1,
      0x1120ca8642e0eb0,0x126ace104282ac1,0x1120ac8642e12d0,0x1120a8c642e12e0,0x106ace124280506,
      0x126ace104282941,0x126ace104282781,0x1268ce1042a29c0],
    [
      0x112eca86420060e,0x112eca864201431,0x112eca864202a38,0x112eac864201451,0x112eac864202a58,
      0x112ea8c64201461,0x112ea8c64202a68,0x130eca864202c70,0x130eca864202e91,0x130ec8a64202ea1,
      0x1120ca8642e14b0,0x130e8ca64202ec1,0x1120ac8642e14d0,0x1120a8c642e14e0,0x130eca864203106,
      0x130eca86420330a,0x130eca86240330c,0x130eca864203581],
    [
      0x112eca86420080e,0x112eca864201631,0x70ace124280e38,0x112eac864201651,0x70aec124280e58,
      0x112ea8c64201a61,0x72ae0d04282a68,0x112eca864202e70,0x130eca864203691,0x130eca8642038a1,
      0x1120ca8642e16b0,0x130eac8642038c1,0x1120ac8642e16d0,0x1120a8c642e1ae0,0x130eca864203b06,
      0x130eca864203d0a,0x130eca862403d0c,0x130eca864203f28,0x130eac864203f48,0x130eca864204160],
    [
      0xf30ca864200c0e,0x130eca864204231,0x130eca864204438,0x130eca864204651,0x130eca864204858,
      0x130ec8a64204661,0x130ec8a64204868,0x130eca864204a70,0x130eca864204c86,0x130eca864204e8a,
      0x130eca862404e8c,0x130eca8642050c8,0x12f0ca864204d06,0x12f0ca864204f0a,0x12f0ca862404f0c,
      0x12f0ca864205148,0x130eca864205382,0x130eca862405384,0x130eca864205588,0x130eca8642057c0],
    [
      0xf30ca864200e0e,0x112eca864204431,0xca86432e104038,0x130eca864205851,0x130eca864205a58,
      0x130ec8a64205861,0x130ec8a64205a68,0x130eca864205c70,0x130eca864205e86,0x130eca86420608a,
      0x130eca86240608c,0x130eca8642062c8,0x130eca864206506,0x130eca864206741,0x130eca864206982,
      0x130eca862406984,0x130eca864206bc0],
    [
      0xf30ca86420100e,0x112eca864204631,0x112eca864205838,0x10f2ac864204651,0x10f2ac864205858,
      0x130eca864206c61,0x130eca864206e68,0x130eca864207070,0x130eca864207286,0x130eca86420748a,
      0x130eca86240748c,0x130eca8642076c8,0x12f0ac864207306,0x12f0ac86420750a,0x12f0ac86240750c,
      0x12f0ac864207728,0x130eca864207982,0x130eca862407984,0x130eca864207b88],
    [
      0xf30ca86420120e,0x112eca864204831,0x112eca864205a38,0xf12ac864205851,0x130eca864207c58,
      0x112ec8a64206e61,0x130eca864207e68,0x130eca864208070,0x130eca864208286,0x130eca86420848a,
      0x130eca86240848c,0x130eca8642086c8,0x130eca864208906,0x130eca864208b21,0x130eca864208d82,
      0x130eca862408d84],
    [
      0xf30ca86420140e,0x112eca864204a31,0x112eca864205c38,0x112eca864207051,0x112eca864208058,
      0x112ec8a64207061,0x112ec8a64208068,0x130eca864208e70,0x130eca864209086,0x130eca86420928a,
      0x130eca86240928c,0x130eca8642094c8,0x130eca864209706,0x130eca86420990a,0x130eca86240990c,
      0x130eca864209b82,0x130eca862409b84,0x130eca864209d88],
    [
      0xf30ca864201e0e,0x112eca864204c31,0x112eca864205e38,0x112eca864207251,0x112eca864208258,
      0x112ec8a64207261,0x112ec8a64208268,0x112eca864209070,0x130eca864209e86,0x130eca86420a08a,
      0x130eca86240a08c,0x130eca86420a2c8,0x10aed2864204d11,0x10aed2864205f18,0x10aec9264204d21,
      0x10aec9264205f28,0x130eca86420a530,0x108ed2a64207341,0x108ed2a64208348,0x10aed2864209150,
      0x10aec9264209160],
    [
      0xf30ca86420200e,0x112eca864204e31,0x112eca864206038,0x112eca864207451,0x112eca864208458,
      0x112ec8a64207461,0x112ec8a64208468,0x112eca864209270,0x112eca86420a086,0x130eca86420a68a,
      0x130eca86420a88c,0x130eca86420aac8,0x130eca86420ad11,0x130ec8a6420ad21,0x130eca86420af30,
      0x130eca86420b141,0x130eca86420b350,0x130ec8a6420b360],
    [
      0xf30ca86420220e,0x112eca864205031,0x112eca864206238,0x112eca864207651,0x112eca864208658,
      0x112ec8a64207661,0x112ec8a64208668,0x112eca864209470,0x112eca86420a286,0x112eca86420aa8a,
      0x112eca86240aa8c,0x130eca86420b4c8,0x130eca86420b706,0x130eca86420b911,0x130ec8a6420b921,
      0x130eca86420bb30],
    [
      0xf30ca86420260e,0x8ca6432e104031,0xca86430e123438,0xf30ac864207c51,0x130eca86420bc58,
      0xf30a8c64207c61,0x130ec8a6420bc68,0xce12426a902a70,0x870ce1242a3e86,0x130eca86420bec1,
      0x906ce1242a3f06,0x12f0ca86420bf41,0x130eca86420c181,0x130eca86420c382,0x130eca86240c384,
      0x130eca86420c5c0],
    [
      0xf30ca86420280e,0xf30ca864205a31,0x112eca86420bc38,0xf12ac864205a51,0x10f2ac86420bc58,
      0xf30a8c64207e61,0x130eca86420c668,0x130eca86420c870,0xa70e81242c2286,0x130eca86420cac1,
      0xb068e1242c2306,0x12f0ac86420cb21,0x130eca86420cd81,0x130eca86420cf82,0x130eca86240cf84],
    [
      0xf30ca864202a0e,0xf30ca864205c31,0xec12426a902a38,0xf30ac864208051,0x112eca86420c858,
      0xf30a8c64208061,0x112ec8a6420c868,0x130eca86420d070,0xec12426a905c86,0x130eca86420d2c1,
      0x12c10426a8ed106,0x10c12426a8ec90a,0x10c124268aec90c,0x12c10426a8ed381,0xea12426c908182,
      0xea124268d08184],
    [
      0xb06ce12428040e,0xf30ca864206431,0x690ce1242a3e38,0xf30ac864208851,0x6b0e81242c2258,
      0xf30a8c64208861,0x6b0e09242c2268,0xce12426a905c70,0x130eca86420d486,0x130eca86420d6c1,
      0xeb0d2864206511,0x6f0c81242a3f18,0xeb0c9264206521,0x6f0c09242a3f28,0x130eca86420d930,
      0xe90b2c64208941,0x610ea9242c2348,0xc412e26a905d50,0xc4122e6a905d60],
    [
      0xb26ce10428280e,0xf30ca864206631,0x112eca86420be38,0xf30ac864208a51,0x112eca86420ca58,
      0xf30a8c64208a61,0x112ec8a6420ca68,0x112eca86420d270,0x112eca86420d686,0x130eca86420dac1,
      0xaf092c6420b706,0x130eca86420dd0a,0x130eca86240dd0c,0x130eca86420df18,0x130ec8a6420df28,
      0x130eca86420e130],
    [
      0xf30ca864202c0e,0xf30ca864208e31,0xf30ca86420d038,0xf30ac864208e51,0xf30ac86420d058,
      0xf30a8c64208e61,0xf30a8c6420d068,0x130eca86420e270,0x130eca86420e486,0x130eca86420e68a,
      0x130eca86240e68c,0x12f0ca86420e506,0x12f0ca86420e70a,0x12f0ca86240e70c,0x130eca86420e981,
      0x130eca86420eb82,0x130eca86240eb84,0x130eca86420ed88],
    [
      0xf30ca86420300e,0xf30ca864209631,0x12d0426a8ed038,0xf30ac864209651,0x12c5026a8ed058,
      0xf30a8c64209661,0x12c4306a8ed068,0x112eca86420e470,0x130eca86420ee86,0x130eca86420f08a,
      0x130eca86240f08c,0xeb12c864209711,0x4d3026a8ed118,0xeb128c64209721,0x4d2306a8ed128,
      0x10cf2a86420e530,0xeb092c64209741,0x4c3306a8ed148,0x10ceb286420e550,0x10cea926420e560],
    [
      0xf30ca86420320e,0xf30ca864209831,0x10d2426a8ec838,0xf30ac864209851,0x10c5226a8ec858,
      0xf30a8c64209861,0x10c4326a8ec868,0x112eca86420e670,0x112eca86420f086,0xe04ca87032328a,
      0x130eca86420f28c,0x130eca86420f511,0x130ec8a6420f521,0xe04ca870329930,0x130e8ca6420f541,
      0xe04ac870329950,0xe04a8c70329960],
    [
      0x130eca86420f60e,0x6a8d304e20a631,0x130eca86420f838,0x6a92cf04202051,0x6a92ed04202061,
      0x6cb2e104283270,0x130eca86420fa91,0x130ec8a6420faa1,0x6a0d304e28a6b0,0x68f2cb04203cc1,
      0x6a12cf042820d0,0x6a12ed042820e0,0x12f0ca86420fb11,0x12f0c8a6420fb21,0x60ad304e28a730,
      0x6e92cb04203d41,0x60b2cf04282150,0x60b2ed04282160,0x130eca86420fd81,0x12e0ca86430fb90,
      0x12e0c8a6430fba0,0x6e12cb04283dc0],
    [
      0xa68d304e20a60e,0x130eca86420fe31,0xcb2643080eb838,0x130eca864210051,0x130ec8a64210061,
      0x130eca864210270,0xace70528027491,0xace651280274a1,0xcb0643280e7ab0,0x130eca8642104c1,
      0x130eca8642106d0,0x130ec8a642106e0,0x130eca864210906,0x130eca864210b0a,0x130eca864210d0c,
      0xc512a862e0ab44,0x130eca864210fc0],
    [
      0x112eca86420f80e,0xad2643080eb831,0xa92642ec10da38,0x130eca864211051,0x130ec8a64211061,
      0xc112426a8ebc70,0x130eca864211291,0x130ec8a642112a1,0xace6430812b8b0,0xa64f300c827cc1,
      0x1300ca8642f10d0,0x1300c8a642f10e0,0x130eca864211506,0x6ed2a90420dd41,0x130eca864211744,
      0x130eca864211981,0x6e12a9042cddc0],
    [
      0xa692cf0420200e,0x112eca864210031,0x112eca864211038,0xa9246ed002b051,0x130eca864211a61,
      0x130eca864211c70,0x130eca864211e91,0x1068caf242100a1,0x1120ca8642f06b0,0xace4729002b0c1,
      0x130eca8642120d0,0x1268caf04211ce0,0xb0f2c864202106,0xb0e8d246210b0a,0x130eca86421230c,
      0x70b20ce428cf28,0x1068caf242111a0],
    [
      0xc6b2e10428320e,0x112eca864210231,0xd12426a8ebc38,0x112eca864211c51,0x112ec8a64211c61,
      0x130eca864212470,0x106ace124290291,0x106ac0f242902a1,0x1120ca8642f02b0,0x126ace1042924c1,
      0x1068ce1242b1cd0,0x1068c0f242b1ce0,0xd0f2a864203306,0x130eca86421270a,0x130eca86421290c,
      0x6530eca82bd81],
    [
      0x112eca86420fa0e,0xcae70528027431,0x112eca864211238,0x112eca864211e51,0x708ceb24210061,
      0x70ace124290270,0x130eca864212a91,0xca4730e80210a1,0xca2705280e74b0,0xac50728e021ac1,
      0x720caf04291ed0,0xca2730e80500e0,0x130eca864212d06,0x130eca864212f0a,0x130eca86421310c,
      0x130eca864213328,0x130eca864213544,0x60530eca825b60],
    [
      0x86f2cb04203c0e,0x112eca864210431,0x6a4f300c827c38,0xcae4729002b051,0xcae5269002b061,
      0x72ace104292470,0xca50728e021a91,0xca51268e021aa1,0xca31268e0504b0,0x130eca8642136c1,
      0xca2472900eb0d0,0xca2526900eb0e0,0x90f2ca64203d06,0x130eca86421390a,0x130eca864213b0c,
      0x70b2c0e428c318,0x70b20ce428c328,0x604f30ac827d30],
    [
      0xf30ca86420fe0e,0x130eca864213c31,0xd0a643280ea238,0xf2a704c8030851,0xf2a650c8030861,
      0x130eca864213e70,0x130eca864214086,0xf24ca87020fe8a,0x130eca86421428c,0xd052a862e050c4,
      0x12f0ca864214106,0xe52ca87020ff0a,0x12f0ca86421430c,0xc512a862e05144,0x12e4ca870214182,
      0x130eca864214584,0x12e4ca870214388,0xc432a870e051c0],
    [
      0xf30ca86421020e,0x112eca864213e31,0xcea64328102238,0xf2a704c8030c51,0xf2a650c8030c61,
      0x130eca864214670,0x112a6e4c8034286,0xf24ca87021028a,0x130eca86421488c,0xd250a862e0bac4,
      0xd0f2a864209906,0xe520a8702d250a,0x130eca864214b0c,0xd052a86e209982,0xd052a862e09d84,
      0x1304ca86e214b88],
    [
      0xf30ca86421100e,0xb0c643280eaa31,0xb28642ec10dc38,0xa9246ed002aa51,0xca650e1282ce61,
      0xd210426a8ece70,0xa70c81242f0e86,0xace4709202dcc1,0x130eca864214cc4,0xaf12c864208506,
      0xa528cf06210f0a,0x130eca864214f0c,0x6130e4ca834d28,0xe46ac112291182,0x1246ac0f0294f84],
    [
      0xf30ca86421140e,0xb0c643280e7631,0xce86430a128a38,0x6b0c81242f0e51,0x6b0c09242f0e61,
      0xce12426a905a70,0x130eca864215086,0x130eca8642152c1,0x130eca8642154c4,0xa4c703280e7711,
      0xc486e30a128b18,0xa4c631280e7721,0xc4862f0a128b28,0x130eca864215730,0x610ca9242f0f41,
      0xc412e26a905b50,0xc4122e6a905b60],
    [
      0xc6f2a90420dc0e,0xb2c643080eb431,0xb28642ec10de38,0xcae4709202dc51,0xcae5069202dc61,
      0xd210426a8ecc70,0x112eca864215286,0x10ae5268c0352c1,0x130eca8642158c4,0xd0f2a86420dd06,
      0xa4c93026e0b50a,0xc40b2630e8cd0c,0xa48d2e2700df18,0xa48cf22700df28,0xae86432c10df30],
    [
      0xf30ca86421160e,0xb0c643280e8631,0xb08642ec12ca38,0x112eca864214c51,0x112ec8a64214c61,
      0xb20e426c90ca70,0x112eca864215486,0x112eca8642158c1,0xa850e1226d16c4,0x10026a8c4f3590a,
      0x130eca864215b11,0xa49302e0c74d18,0x130ec8a64215b21,0xa49230e0c74d28,0xae124268d08730],
    [
      0xf30ca864211c0e,0xb2e704c8030c31,0xd30426a8ece38,0xb2846ed002a851,0x92e506ac032261,
      0xa8e304d2070c70,0xb2f0c86420b286,0xb248cf0621068a,0x130eca864215c8c,0xf28470ac034ea8,
      0xcf30a86420f506,0xa508e1262d1d0a,0x130eca864215f0c,0xa4e0c87230b382,0x130eca864216184,
      0x10c826eb2055d88],
    [
      0xf30ca86421280e,0xf30ca864214a31,0x12d0426a8ec638,0xf30ca864215e51,0xf30c8a64215e61,
      0xf240a8702d4a70,0xd2f0a86420f286,0xb248e1062d288a,0xa852e1026d288c,0xed12a862415f11,
      0xed128a62415f21,0xe052a8630d4b30,0x130eca864216341,0xb084e32c075f50,0xb0842f2c075f60],
    [
      0xb286cf0420240e,0x926b04ce033431,0xa92c430e071838,0xb2f0c864201246,0xd0f2a86421104a,
      0xd0f2a86241104c,0x72b00ce428ca68,0x8d0a632e053491,0x924d06ae0332a1,0x8b0c432e0732b0,
      0x130eca8642164e0,0xb0c681242e2506,0xc6b2e104291142,0xc6b2e102491144,0xb04d268e031981,
      0x6e10a9242ccbc0],
    [
      0xb286cf0420160e,0x906b24ce02fa31,0xc90a632e053438,0xb2f0c864201646,0xd2f0a864211e4a,
      0xd2f0a862411e4c,0x72b00ce428c868,0x130eca864216691,0x904d26ae02faa1,0x130eca8642168b0,
      0xc83270ae0534e0,0x130eca864216b06,0x130eca864216d0a,0x130eca862416d0c,0x60ed052a826128,
      0x13086aec4216d42,0x13086aec2416d44,0x130eca864216f48,0x60530eca826160],
    [
      0xb286cf04201c0e,0x926b04ce033031,0xa90c432e073238,0xb2f0c864201c46,0xd012a8642f064a,
      0xd012a8624f064c,0x6e920b042c7e68,0x112eca864216891,0x924d06ae0330a1,0x130eca8642170b0,
      0xa83250ce0732e0,0x130eca864217306,0xc486a12e30b30a,0xc486a122f0b30c,0xc412a86e30b342,
      0xc412a862f0b344,0x6032e4ca914b48],
    [
      0x728b04ce032c0e,0x130eca864217431,0x130eca864217638,0xd0f2a864204646,0x72af04c803084a,
      0x72af04c083084c,0x7300e4ca835068,0x130eca864217886,0x72eb04c8032c8a,0x72eb04c0832c8c,
      0xd052a86e2046c2,0xd052a862e046c4,0x720f04ca8308c8,0x12f0ca864217906,0x6f2b04c8032d0a,
      0x6f2b04c0832d0c,0xc512a86e204742,0xc512a862e04744,0x612f04ca830948,0x12e4ca870217982,
      0x12e4ca863017984,0x6e0b04d2832d88,0xc432a870e047c0],
    [
      0x728b04ce03340e,0x112eca864217631,0xa90c432e06f838,0xd0f2a864205846,0x6cb043280eaa4a,
      0x6cb043208eaa4c,0xc112246a8f5468,0x130eca864217a86,0x72eb04c803348a,0x72eb04c083348c,
      0xd052a86e2058c2,0xd052a862e058c4,0x6c10432a8eaac8,0x130eca864217d06,0x130eca864217f42,
      0x130eca862417f44,0x1304ca86e217d82,0x1304ca862e17d84,0x1302ca86e417fc0],
    [
      0x728b04ce032a0e,0x112eca864217831,0x112eca864217a38,0xd2f0a864207246,0x72af04c802fe4a,
      0x72af04c082fe4c,0x7300e4ca835668,0x130eca864218086,0x72eb04c8032a8a,0x72eb04c0832a8c,
      0xd250a86e2072c2,0xd250a862e072c4,0x720f04ca82fec8,0x10aed2864217911,0x10aed2864217b18,
      0x130eca864218321,0x130eca864218528,0x130eca864218730,0x6f0124ca835748,0x130eca864218960],
    [
      0xcb0681242e240e,0xf30ca864217c31,0xb28c430e071238,0xb30ec864208846,0xcb0681242f0e4a,
      0xcb0681224f0e4c,0x6af009242c8668,0x130eca864218a86,0xce12426a917ec2,0xce124268b17ec4,
      0xeb0d2864217d11,0xa48d230e071318,0x130eca864218d21,0x130eca864218f28,0x130eca864219130,
      0x60f0a9242c8748,0xc4122e6a906b60],
    [
      0xac72e10429100e,0xf30ca864217e31,0xb28c430e071038,0xb30ec864208c46,0xae64c11229104a,
      0xb264c0e3094e4c,0xcae30872415a68,0xec12426a917e86,0xe40ac272917ec2,0x130eca8642192c4,
      0xd0f2a862415b0c,0xeb05286c217f11,0xa48f230c071118,0x12c10426a8f9321,0xa49230ec074f28,
      0xae12426c908d30],
    [
      0xd0e6a12428480e,0x130eca864219431,0x130c426a8f5038,0xd0f2a864204846,0x13064eca835061,
      0x130eca864219686,0xd046a12e28488a,0xd046a122e8488c,0xd052a86e2048c2,0xd052a862e048c4,
      0x12f0ca864219706,0xc506a12e28490a,0xc506a122e8490c,0xc512a86e204942,0xc512a862e04944,
      0x12e4ca870219782,0x12e4ca863019784,0xc426a130e84988,0xc432a870e049c0],
    [
      0xd2e6a10428820e,0x112eca864219631,0x130c426a8f5638,0xd2f0a864208246,0x13064eca835661,
      0x130eca864219886,0xd246a10e28828a,0xd246a102e8828c,0xd250a86e2082c2,0xd250a862e082c4,
      0x10aed2864219711,0x50d226a8f5718,0x130eca864219b21,0x130eca864219d28,0x130e6a0c4299b30,
      0x5072eca835741,0x130e6a0c4299d60],
    [
      0xd2a6e104282e0e,0x130eca864219e31,0xa86c432e103e38,0xd0f2a864201446,0xd0f2a86421024a,
      0xd0f2a86241024c,0x130eca86421a091,0x130ec8a6421a0a1,0x130eca86421a2b0,0x12470eca82c2c1,
      0x130eca86421a506,0x6eca4328116f0a,0x6eca4320916f0c,0xc530a86e209342,0xc530a862e09344,
      0xc330a86e414948,0x6e130ac4298fc0],
    [
      0xf30ca864219e0e,0x130eca86421a631,0x130c426a8ed438,0xd0f2a864204a46,0xd0f2a864213e4a,
      0xd0f2a862413e4c,0x130eca86421a886,0xf24ca870219e8a,0xf24ca863019e8c,0xd052a86e204ac2,
      0xd052a862e04ac4,0xd032a86e413ec8,0x12f0ca86421a906,0xe52ca870219f0a,0xe52ca863019f0c,
      0xc512a86e204b42,0xc512a862e04b44,0xc312a86e413f48,0x12e4ca87021a982,0x12e4ca86301a984,
      0xe42ca873019f88,0xc432a870e04bc0],
    [
      0xf30ca86421a40e,0x112eca86421a831,0x130c426a8ed838,0xd2f0a864209046,0x70b2e4c803424a,
      0x70b2e4c083424c,0x130eca86421aa86,0xf24ca87021a48a,0xf24ca86301a48c,0xd250a86e2090c2,
      0xd250a862e090c4,0x7012e4ca8342c8,0x130eca86421ad11,0x130eca86421af18,0x130ec8a6421ad21,
      0x130ec8a6421af28,0x130eca86421b130,0xc8f30a64218941,0x60f30ac4299d48],
    [
      0x130eca86421b20e,0x6a8d3042e0a831,0x6a92d04e20a851,0x6a930ce420a861,0x6cb300e428f270,
      0xb046d20e836891,0xb0472ce08368a1,0x6a0d3042e8a8b0,0xb0526ce80368c1,0x6a12d04e28a8d0,
      0x6a130ce428a8e0,0xa506d20e836911,0xa5072ce0836921,0x60ad3042e8a930,0xa5126ce8036941,
      0x60b2d04e28a950,0x60b30ce428a960,0x130eca86421b581,0xa426d20e916990,0xa4272ce09169a0,
      0xa4326ce81169c0],
    [
      0x130eca86421b60e,0xd0a720e428d626,0xd0b260e428d646,0x6a930ce420b461,0xd0b260e4295262,
      0xd0b260e2495264,0x130eca86421b891,0xce47300a8266a1,0xce52700a8266c1,0x6a130ce428b4e0,
      0x12f0ca86421b911,0xc4e7300a826721,0xc4f2700a826741,0x60b30ce428b560,0x130eca86421bb81,
      0x12e0ca86431b990,0xc427300a8e67a0,0xc432700a8e67c0],
    [
      0xd26a90e4200a06,0x730ca8e4203609,0x730cae84203611,0x730cae04283618,0x730cea84200c21,
      0x730cea04280c28,0x730ce0a4280c30,0x730eca84200c41,0x730eca04280c48,0x730ec0a4280c50,
      0x730e0ca4282c60,0xd26a90e420fc82,0xd26a90e240fc84,0x72ec10a428d8a0,0x72e0d0a428d8c0,
      0xc72a90e420fd02,0xc72a90e240fd04,0x6f2c10a428d920,0x6f20d0a428d940,0x130eca86421bd80],
    [
      0xc72b08e4200806,0xca87304e023809,0x712cae84201611,0x712cae04281618,0x730cea84201621,
      0x730cea04281628,0x730ce0a4281830,0x730eca84201041,0x730eca04281048,0x730ec0a4281450,
      0x712e0ca4281460,0xd26a90e420fa82,0xd26a90e240fa84,0x6f0c12a42864a0,0x6c112e4a825cc0,
      0xc72b08e420fb02,0xc72b08e240fb04,0x70ed20a4286510,0x60d0f24a825d40,0x6e0d304a83a380],
    [
      0xd26a90e4200206,0x712a8ce4201a09,0x712a8ec4201a11,0x712cae04282e18,0x730cea84201a21,
      0x730cea04281c28,0x730ce0a4281c30,0x730eca84201a41,0x730eca04281c48,0x730ec0a4281c50,
      0x730e0ca4282e60,0xc6530a8e20a682,0xc6530a82e0a684,0x6f0a12c42888a0,0x6f00b2c42888c0,
      0xc46a930e20a702,0xc46a9302e0a704,0x70f2ca04288908,0x70f2c0a4288910,0x6c130e4a834780],
    [
      0xd26a90e4200006,0x730ca8e4203a09,0x730cae84203a11,0x730cae04283a18,0x730cea84201e21,
      0x730cea04281e28,0x730ce0a4281e30,0x730eca84201e41,0x730eca04281e48,0x730ec0a4281e50,
      0x730e0ca4283060,0xd26a90e420f682,0xd26a90e240f684,0x72ec10a428d4a0,0x72e0d0a428d4c0,
      0x6f0cb284203b01,0x6f0cb204283b08,0x6f0ca124283b10,0x610cf2a4281f20,0x610ed2a4281f40],
    [
      0xd26a90e4200406,0x730ca8e4204009,0x730cae84204011,0x730cae04284018,0x730cea84202421,
      0x730cea04282428,0x730ce0a4282430,0x730eca84202441,0x730eca04282448,0x730ec0a4282450,
      0x730e0ca4283460,0xd26a90e420f882,0xd26a90e240f884,0x72ec10a428d6a0,0x72e0d0a428d6c0,
      0x70f2ca8420b701,0xc70e12a4291502,0xc70e12a2491504,0x70f2ca0428b708,0x70f2c0a428b710],
    [
      0xd306a8e4203606,0xd28a704e023a09,0x730cae84216611,0x730cae04296618,0xd28a704e032c21,
      0xd28a702e052c28,0x730ce0a4299e30,0xd306a8e4212a42,0xd306a8e2412a44,0x70f2c0a4284450,
      0x730e0ca428d060,0x72ead048036a82,0x72ead040836a84,0x720d0e4a825ea0,0x720ed04a83a4c0,
      0x6f2ad048036b02,0x6f2ad040836b04,0x612d0e4a825f20,0x612ed04a83a540,0x130eca86421bf80],
    [
      0xd126a8e4201606,0xd28a704e023c09,0xa90d246e02fa11,0x730cae04296818,0xd28a704e032e21,
      0xd28a702e053028,0xd126a8e421a030,0x6cb304e8027442,0x6cb304e0827444,0x72f0c0a4285850,
      0x6f300ac4288060,0xa64d2e90216c82,0xa64d2e83016c84,0x720d0e4a8268a0,0x6c1304ea8292c0,
      0xc526a90e20ad02,0xc526a902e0ad04,0x70ed2a04297d08,0x60d2e50a829940,0x700d2e4a82af80],
    [
      0xc712e0a4280e06,0xd28a704e023e09,0xac92630e053411,0xac92624e113418,0xd28a704e033221,
      0xd28a702e053228,0xc126430a8ec230,0xd126a8e4211242,0xd126a8e2411244,0x72f0c0a4286650,
      0x730e0ca428d260,0xc65120ae286082,0xc65120a2e86084,0x720d0e4a826aa0,0xc6812e50a38ec0,
      0x70f2c8a4208b01,0x70ad2e4802b902,0x70ad2e4082b904,0x70f2c8042a8b08,0x700d2e4a82bb80],
    [
      0xd306a8e4200c06,0xb2c9064e033809,0xb28d046e032c11,0x730cae04297018,0xb28c506e032c21,
      0x730cea04297028,0xd306a8e4219e30,0xd306a8e420fe42,0xd306a8e240fe44,0x70f2a0c4284850,
      0x70f20ac4284860,0xd046a92e204e82,0xd046a922e04e84,0x72ed0a04299088,0xd026a92e4142c0,
      0xc506a92e204f02,0xc506a922e04f04,0x6f2d0a04299108,0xc306a92e414340,0xc426a930e05580],
    [
      0xd306a8e4201806,0xb2c9064e033a09,0xb28d046e033011,0xa92d042e073018,0xb28c506e033021,
      0xa92c502e073028,0xd306a8e421a230,0x6cb243080e7a42,0x6cb243008e7a44,0x70f280c42a6e50,
      0x70f208c42a6e60,0xd246a90e20ae82,0xd246a902e0ae84,0x72ed0a04298c88,0x6c12430a8e9cc0,
      0x6f2d0a84218d01,0xc526a80e30af02,0xc526a802f0af04,0x60d242ea909d40,0x130eca86421c180],
    [
      0xd306a8e4201e06,0xb2c9064e033609,0xb28d046e032a11,0x730cae04297218,0xb28c506e032a21,
      0x730cea04297228,0xd306a8e421a430,0xd306a8e4210842,0xd306a8e2410844,0x72f0a0c4288250,
      0x72f00ac4288260,0xd046a92e20a082,0xd046a922e0a084,0x72ed0a04298a88,0x700ce52a833ec0,
      0xa48d306e032b01,0x6f0d2a04297308,0xcb0728e421a510,0xcb0692e421a520,0x60f12ac4288340],
    [
      0xd306a8e4202006,0x6c52a90e20b009,0xa6ed2508031e11,0x6c52a10e28b218,0xa6ec5308031e21,
      0x6c520b0e28b228,0xa6f242c8116e30,0xd306a8e4210a42,0xd306a8e2410c44,0x72f0a0c4288c50,
      0x72f00ac4288c60,0xce46a930202082,0xd246a902e0a884,0x6c12e50a837e88,0xce26a930410cc0,
      0x70f2a8c420b101,0x70b2e4c0837f04,0x70f2ca0428f508,0x70f2a0c428b310,0x70f20ac428b320],
    [
      0xd306a8e4202606,0xd2610e4a82c009,0xca90432e071811,0xca90426e131818,0xca90252e071821,
      0xca90246e131828,0xce06432a902630,0x6a8e432c10da42,0x6a8e4320d0da44,0x730ec0a428da50,
      0x730e0ca428da60,0x72f0a8c420e081,0xd270e0a4291882,0xd270e0a2491884,0x72f0a8042ce088,
      0x6f30a8c420e101,0xc730e0a4291902,0xc730e0a2491904,0x6f30a8042ce108,0xc420a930e6c180],
    [
      0x730eca84204201,0x730ace48038002,0x730ace40838004,0x730eca04284208,0x730ec0a4284210,
      0x730e0ca428e220,0x7300ce4a83aa40,0x7210ce4a83aa80,0x6130ce4a83ab00],
    [
      0x730eca84204601,0x6d2b0e48027202,0x6d2b0e40827204,0x730eca04284608,0x730ec0a4284a10,
      0x6f300ca4288e20,0x6d210e4a829040,0x6c130e4a829080,0x612cf04a829700],
    [
      0x130eca86421c200],
    [
      0xad2690e420fc06,0xa72ed048036a09,0xa72ec508036a11,0xa72ec428116a18,0x6d052a8e204e21,
      0x6d052a0e284e28,0x6d0520ae284e30,0xa924d0e620fc42,0xcb2690e421b444,0x6d210e4a837a60,
      0x130eca86421c482,0x130eca86421c684,0x6c0b2e5083aea0,0x12ae5086c21c6c0,0x730eca84204f01,
      0x712ace40837b04,0x730eca04284f08,0x730ec0a4284f10,0x730e0ca428e720,0x7210ce4a83af80],
    [
      0x730eca84204c01,0x712ace48037802,0x712ace40837804,0x730eca04284c08,0x730ec0a4284c10,
      0x730e0ca428e420,0x7120ce4a83a840,0x7210ce4a83b080,0x612ed0a428a500],
    [
      0xc72e10a428d806,0xc7210e4a825e09,0xc72104ea825e11,0xc721042a8e5e18,0xc72e10a4299021,
      0xc72e10842b9028,0xc72e09042b9030,0xc7210e4a837a42,0xc7210e48a37a44,0xcb2690e421ba60,
      0xc6a12e5083ae82,0xc6a12e4903ae84,0x130eca86421c8a0,0xc6812e50a384c0,0x730eca84205101,
      0xc72e10a4295702,0xc72e10a2495704,0x730eca04285108,0x730ec0a4285110,0xc6812e50a39d80],
    [
      0xd30ea86421bc06,0xd30ea86421be09,0xd30ea68421be11,0xd30ea60429be18,0x6c432a90e05421,
      0x6c432a10e85428,0x6c4320b0e85430,0xb2e5086c21c642,0xb2e50862c1c644,0x6c812e50a38460,
      0xb24f086c21c682,0xb24f0862c1c684,0x6c092e50a384a0,0xca432870e1bcc0,0x730eca84205501,
      0x730ace48038502,0x730ace40838504,0x730eca04285508,0x730ec0a4285510,0x730e0ca428ed20],
    [
      0x730eca84205201,0x730ace48038202,0x730ace40838604,0x730eca04285208,0x730ec0a4285210,
      0x730e0ca428ea20,0x7300ce4a83ac40,0x7210ce4a83ac80,0x130eca86421cb00],
    [
      0x130eca86421cc00],
    [
      0x730eca84205601,0x730ace48038802,0x730ace40838804,0x730eca04285608,0x730ec0a4285610,
      0x730e0ca428e820,0x6c812e50a38840,0x6c092e50a38880,0x60432cb0e8e900],
    [
      0x730eca84206c01,0x72cb0e48027802,0x72cb0e40827804,0x730eca04287008,0x712ec0a4287010,
      0x70f20ca4287020,0x72c10e4a829a40,0x720cf04a829a80,0x612ce50a829b00],
    [
      0x130eca86421ce00],
    [
      0xc6f012a4286406,0xc7210e4a826409,0xc72104ea826811,0xc721042a8e6818,0xc6f012a4297c21,
      0xc6f012842b7c28,0xc72e09042b8c30,0xc7210e4a837c42,0xc7210e48a37c44,0xcb2690e421b860,
      0xc65012ae286882,0xc65012a2e86884,0x130eca86421d090,0xc680f250a38cc0,0x730eca84207701,
      0x72acf048027702,0x72acf040827704,0x730eca04287708,0x730ec0a4289510,0x720cf04a829580],
    [
      0xb2c690e420f606,0xb26ed048036609,0xb26ec508036611,0xb26ec428116618,0x70c52a8e20a021,
      0x70c52a0e28a028,0x70c520ae28a030,0xb284d0e620f642,0xd2a690e421b244,0x70c12e4a837660,
      0x712eca8420a081,0x712ace40837684,0x712eca0428a088,0x712ec0a428a090,0x712e0ca428f0a0,
      0xa46ed308036701,0xa46ed228116708,0xa46ec328116710,0x60c530ae28a120,0x612ed0a428a180],
    [
      0x730eca84209e01,0x730ace48037402,0x730ace40837404,0x730eca04289e08,0x730ec0a4289e10,
      0x730e0ca428ee20,0x7300ce4a83a640,0x720ed0a4289e80,0x612ed0a4289f00],
    [
      0xc72e10a428d406,0xc7012e4a824409,0xc70124ea824411,0xc701242a8e4418,0xc72e10a4298a21,
      0xc72e10842b8a28,0xc72e09042b8a30,0xc7012e4a837642,0xc7012e48a37644,0xcb2690e421b660,
      0xc64130ea824481,0xc641302a8e4488,0xc641230a8e4490,0xc68e13042b8aa0,0x730eca8420a301,
      0xc72e10a4295102,0xc72e10a2495104,0x730eca0428a308,0x730ec0a428a310,0x720ed0a428a380],
    [
      0xb2c70e84212206,0xb26cf048032009,0xb26ec508032011,0x72b04c0e296018,0xb2904ce6212222,
      0xa9304ce2612224,0x730ce0a4299230,0xb2850ec6212242,0xa9250ec2612244,0x730eca04299248,
      0xa8e432d0612260,0xb248f06c032081,0x720c50ae299284,0x72d0ea04296088,0x72cf00a4296090,
      0xa528f060c32101,0x612c50a2e99302,0x6d30ea02496108,0x6d2f00a2496110,0x6c0e32b0496180],
    [
      0x130eca86421d219,0xaed3086421c226,0x1306eca428e246,0x1306ce4a82ee49,0x1306c4ea82ee51,
      0x1306c42a8eee58,0x13064cae28e262,0x13064ca2e8e264,0xaf12c86421c286,0xaf12486c21c2a2,
      0xaf124862c1c2a4,0x12470cae28e2c2,0x12470ca2e8e2c4,0x12462cb0e8e2e0,0xb0f2c86421c306,
      0xb0f2486c21c322,0xb0f24862c1c324,0x5270cae28e342,0x5270ca2e8e344,0x5262cb0e8e360,
      0xb052e86c21c382,0xb052e862c1c384,0xb052286ec1c3a0,0x4272cb0e8e3c0],
    [
      0xead3086421c219,0xecb2904603c226,0x1306eca428e446,0x1126ce4a82e449,0x1126c4ea82e451,
      0x1126c42a8ee458,0x13064cae28e462,0x13064ca2e8e464,0xecb2904603ce86,0xecb2704803cea2,
      0xecb2704083cea4,0x12470cae28eac2,0x12470ca2e8eac4,0x12462cb0e8eae0,0xead3086421cf09,
      0xead3068421cf11,0xead3060429cf18,0x526d0ea82eb41,0x526d02a8eeb48,0x526c30a8eeb50,
      0x130eca86421d5c0],
    [
      0xd306ea84204206,0xd306ea84217409,0xd306e8a4217411,0xd306ea8421a618,0xd3064a8e204222,
      0xd3064a82e04224,0xd306ea84213c42,0xd306ea82413c44,0xd306ea84219448,0xd306e8a4219450,
      0xd3062a8e413c60,0xd2470a8e204282,0xd2470a82e04284,0xd2462a90e042a0,0xd2270a8e413cc0,
      0xc5270a8e204302,0xc5270a82e04304,0xc5262a90e04320,0xc3270a8e413d40,0xc4272a90e04380],
    [
      0xd306ea84204c06,0xd306ea84217809,0xd306e8a4217811,0xd306ea8421a818,0xd3064a8e204c22,
      0xd3064a82e04c24,0xd306ea84214042,0xd306ea82414044,0xd306ea84219648,0xd306e8a4219650,
      0xd3062a8e414060,0xd2470a8e205282,0xd2470a82e05284,0xd2462a90e052a0,0xd2270a8e4144c0,
      0xc926f0a4218301,0xcb26f08421ad08,0xcb26e90421ad10,0xc926f0a4219b40,0x130eca86421d780],
    [
      0xd306ea84209e06,0xd306ea84218009,0xd306e8a4218011,0xd306ea8421aa18,0xd3064a8e209e22,
      0xd3064a82e09e24,0x730cae48033c42,0x730cae40833c44,0xd306ea84219848,0xd306e8a4219850,
      0x730c0e4a833c60,0xd286f0a4218081,0xd2a6f08421aa88,0xd2a6e90421aa90,0xd286f0a42198c0,
      0xc926f0a4218101,0xcb26f08421ab08,0xcb26e90421ab10,0xc926f0a4219940,0xca86f30421ab80],
    [
      0xd306ea8420a406,0xd306ea84218609,0xd306e8a4218611,0xd306ea8421b018,0xd3064a8e20a422,
      0xd3064a82e0a424,0x730cae48034442,0x730cae40834444,0x730cea04299a48,0x730ce0a4299a50,
      0x730c0e4a834460,0xd286f0a4218681,0xd2a6f08421b088,0xd2a6e90421b090,0x720cf0a4299ac0,
      0x130eca86421d901,0xa492e60c31cb02,0xa492e602d1cb04,0xa492260ed1cb20,0x130eca86421db40],
    [
      0xd30ea86421d200],
    [
      ],
    [
      0xd30ea86421d601,0xd2f08a4603d602,0xd2f08a4063d604,0xd30ea80427d608,0xd30ea08427d610,
      0xd2f00a4863d620,0xd300ea4863d840,0xd210ae8427d880,0xd30ea86421d500],
    [
      0xb30ec86421cc06,0xb2f08c4603cc09,0xb2f084c603cc11,0xb2f084260dcc18,0xb30e486c21cc22,
      0xb30e4862c1cc24,0xb304e86c21cc42,0xb304e862c1cc44,0xb304286ec1cc60,0xb2508ec603cc81,
      0xb2508e260dcc88,0xb25082e60dcc90,0x130eca86421dd01,0x130ce8a4603dd02,0x130ce8a4063dd04,
      0x130eca80427dd08,0x130eca08427dd10,0x130ce0a4863dd20,0x130c0ea4863dd40,0x1300cae8427dd80],
    [
      0x130eca86421de01,0x130eca86421e002,0x130eca86241e004,0x130eca86421e208,0x130eca68421e210,
      0x130ec286a41e020,0x130e2c86a41e040,0x1306cae8421e280,0x112eca86421dd00],
    [
      ]]
  | _ => #[]


private def censusAt (n k : ℕ) := (censusGraphs n)[k]?.getD 0
private def censusRow (n k : ℕ) := (censusSteps n)[k]?.getD []
-- The census removes a vertex of degree at most the average. At each
-- order the minimum retained edge count is forced by this deletion.
private def floor24 (n : ℕ) : ℕ :=
  (#[0,0,1,2,4,6,8,10,13,16,20,24] : Array ℕ)[n]?.getD 0

private def size24 (n : ℕ) : ℕ :=
  (#[1,1,1,1,1,1,3,7,15,40,78,124] : Array ℕ)[n]?.getD 0

-- A graph stores its edge count in the low five bits, followed by the
-- strict lower triangle of its adjacency matrix, one row at a time.
private def graphs24 : ℕ → Array ℕ
  | 0 => #[
      0x0]
  | 1 => #[
      0x0]
  | 2 => #[
      0x21]
  | 3 => #[
      0x62]
  | 4 => #[
      0x664]
  | 5 => #[
      0x3666]
  | 6 => #[
      0x33668,0x4b668,0xcb669]
  | 7 => #[
      0x63366a,0x93366a,0x193366b,0x114b66a,0x304b66a,0x1cb66a,0x19cb66c]
  | 8 => #[
      0x6463366d,0x6493366d,0xc493366d,0x1c093366d,0x6593366e,0xa593366e,0x10993366d,0x11993366e,
      0x18193366d,0x18914b66d,0x641cb66d,0x981cb66d,0x659cb66f,0x999cb66f,0x1999cb670]
  | 9 => #[
      0x3264633670,0x5264633670,0xc264633670,0x10c64633670,0x1c064633670,0x3264933670,0x6264933670,
      0xe064933670,0x62c4933670,0x70c4933670,0x10cc4933670,0x184c4933670,0xe1c0933670,0x3265933671,
      0x5265933671,0x7265933672,0x8465933670,0x8c65933671,0xc065933670,0x18065933670,0x18465933671,
      0x18c65933672,0x1c065933671,0x62a5933671,0x72a5933672,0xc0a5933670,0x8d09933670,0x8d19933671,
      0xc119933670,0xc98914b670,0x32641cb670,0x4c641cb670,0x4c981cb670,0x130981cb670,0x32659cb672,
      0xcc659cb673,0x180999cb671,0x1999cb670,0x3999cb671,0xcd999cb674]
  | 10 => #[
      0x723264633674,0xd23264633674,0x30c3264633674,0x3c03264633674,0x725264633674,0xb25264633674,
      0xe25264633674,0x30c5264633674,0x72c264633674,0xf0c264633674,0x30cc264633674,0x73c064633674,
      0xd3c064633674,0x723264933674,0x30c3264933674,0x3843264933674,0x726264933674,0x3846264933674,
      0x72e064933674,0x7262c4933674,0x30c62c4933674,0x38462c4933674,0x7270c4933674,0x30c70c4933674,
      0x38470c4933674,0x18d0cc4933674,0x18d84c4933674,0x312e1c0933674,0x323265933674,0x723265933675,
      0x1843265933674,0x18c3265933675,0x1c03265933674,0x3803265933674,0x3843265933675,
      0x3c03265933675,0x725265933675,0x18c5265933675,0x28c5265933675,0x3845265933675,0x727265933676,
      0x8c7265933675,0xc07265933674,0x1847265933675,0x18c7265933676,0x20c7265933675,0x28c7265933676,
      0x18c8465933674,0x18c8c65933675,0x18cc065933674,0x18d8065933674,0x18d8465933675,
      0x18d8c65933676,0x1c18c65933675,0x2338c65933676,0x7062a5933674,0x7262a5933675,0x38462a5933675,
      0x7272a5933676,0xc072a5933674,0x18c72a5933676,0x8c8d19933674,0x330c98914b674,0x14c32641cb674,
      0x14c4c641cb674,0x3304c981cb674,0x13330981cb674,0x3232659cb675,0xcccc659cb677,0x14ccc659cb677,
      0x232cc659cb677,0x300cc659cb675,0xcc01999cb674,0xcc03999cb675,0x13203999cb675,0xcccd999cb678,
      0x132cd999cb678,0x332cd999cb679]
  | 11 => #[
      0xe4723264633678,0x164723264633678,0x1a4723264633678,0x618723264633678,0x780723264633678,
      0xa18723264633678,0xe08723264633678,0xf00723264633678,0x1a4d23264633678,0x1c4d23264633678,
      0x780d23264633678,0x61b0c3264633678,0x7830c3264633678,0x8670c3264633678,0x783c03264633678,
      0x867c03264633678,0xe4725264633678,0x164725264633678,0x1c4725264633678,0x618725264633678,
      0xa18725264633678,0xe08725264633678,0xf00725264633678,0x164b25264633678,0x1a4b25264633678,
      0x1c4b25264633678,0x1c4e25264633678,0x1e0e25264633678,0x618e25264633678,0xa18e25264633678,
      0xe08e25264633678,0x61b0c5264633678,0x9270c5264633678,0xe472c264633678,0x16472c264633678,
      0x1a472c264633678,0x1e072c264633678,0xa1872c264633678,0xc1872c264633678,0xe0872c264633678,
      0x1e0f0c264633678,0x618f0c264633678,0xa18f0c264633678,0xe08f0c264633678,0x61b0cc264633678,
      0xe473c064633678,0x16473c064633678,0x1a473c064633678,0xa1873c064633678,0xc1873c064633678,
      0x1a4d3c064633678,0xa18d3c064633678,0xe4723264933678,0x918723264933678,0x61b0c3264933678,
      0x70b0c3264933678,0x70b843264933678,0x713843264933678,0x867843264933678,0x8c7843264933678,
      0xe4726264933678,0x918726264933678,0xa18726264933678,0x713846264933678,0xe472e064933678,
      0x91872e064933678,0xa1872e064933678,0xe47262c4933678,0x7087262c4933678,0x9187262c4933678,
      0xa187262c4933678,0x61b0c62c4933678,0x70b0c62c4933678,0x8c70c62c4933678,0x8e30c62c4933678,
      0x7138462c4933678,0xe47270c4933678,0x9187270c4933678,0xa187270c4933678,0x61b0c70c4933678,
      0x70b0c70c4933678,0x7138470c4933678,0x3198d0cc4933678,0x3198d84c4933678,0xe4323265933678,
      0x708323265933678,0x780323265933678,0xf00323265933678,0x308723265933678,0x700723265933678,
      0x818723265933678,0x319843265933678,0x3818c3265933678,0x7018c3265933678,0x70b803265933678,
      0x783803265933678,0x180727265933678,0x5088c7265933678,0x318c07265933678,0x518c07265933678,
      0x618c07265933678,0xc018c7265933678,0x3198c8465933678,0x8658c8465933678,0x3198cc065933678,
      0x8658cc065933678,0x3198d8065933678,0x8658d8065933678,0xe47062a5933678,0x1807272a5933678,
      0x318c072a5933678,0x2994c32641cb678,0x4994c32641cb678,0x8654c32641cb678,0x2994c4c641cb678,
      0x8654c4c641cb678,0xc614c4c641cb678,0x663304c981cb678,0x89b304c981cb678,0x2653330981cb678,
      0x8993330981cb678,0x643232659cb678,0x198cc01999cb678,0x264cc01999cb678]
  | _ => #[]

-- Each expansion contains its neighborhood mask (ten bits), the target
-- graph index (eight bits), and a permutation (four bits per vertex).
-- The kernel checks both that every admissible mask occurs and that each
-- displayed permutation identifies the extension with its target.
private def steps24 : ℕ → Array (List ℕ)
  | 0 => #[
    [
      0x0]]
  | 1 => #[
    [
      0x400001]]
  | 2 => #[
    [
      0x8400001,0x8040002]]
  | 3 => #[
    [
      0xc8400006]]
  | 4 => #[
    [
      0x10c8400006,0x108c040009]]
  | 5 => #[
    [
      0x150c8400006,0x150c8400409,0x14d08400411,0x14c08500418,0x150c8400819]]
  | 6 => #[
    [
      0x1950c8400006,0x1950c8400409,0x194d08400411,0x194c08500418,0x1950c8400819,0x18d508400421,
      0x18d408500428,0x1914c8400829,0x18c148500430,0x190d48400831,0x190c08540838],
    [
      0x1590c8400406,0x15188c040409,0x1950c8400c11,0x1950084c0c18,0x11588c040819,0x19148c040c22,
      0x191480c40c24,0x1194c8400826,0x1950c8401030],
    [
      0x1950c8401401,0x19148c041402,0x191480c41404,0x1590c8400806,0x1950084c1408,0x15188c040809,
      0x1941084c1410,0x15098c040811,0x15084c180818,0x1950c8401819,0x181490c41420,0x1490d8400822,
      0x1490c5800824,0x19148c041826]]
  | 7 => #[
    [
      0x1d950c8400019,0x1d914c8400029,0x1d90d48400031,0x1d90c08540038,0x1d194c8400049,
      0x1d18d48400051,0x1d18c08540058,0x1d0d948400061,0x1d0d808540068,0x1d0c188540070],
    [
      0x1d950c8400419,0x1d914c8400429,0x1d950c8400831,0x1d950084c0838,0x11d94c8400046,
      0x1d950c8400c70],
    [
      0x19d50c8400006,0x19d50c8400409,0x19d4d08400411,0x19d4c08500418,0x1d950c8401019,
      0x19cd508400821,0x19cd408500828,0x1d950c8401429,0x19cc148500830,0x1d94d08401431,
      0x1d94c08501438,0x1d950c8401842,0x1d950c4801844,0x1d950c8401c46,0x1d950c8402060],
    [
      0x11d588c041819,0x159cd08400826,0x15d90c8400846,0x1d950c8402462,0x1d950c4802464],
    [
      0x11d588c042019,0x11d94c8402026,0x15d90c8400c46,0x15d188c040c49],
    [
      0x1d950c8402819,0x1d950c8402c26,0xd9d508400846,0x15d084c182058,0xd8951c400862,0xd89505c00864],
    [
      0x19d50c8402801,0x19d148c042c02,0x19d1480c42c04,0x15d90c8401006,0x19d50084c2808,
      0x15d188c041c09,0x19d41084c2810,0x15d098c041c11,0x15d084c181c18,0x1d950c8403019,
      0x19c1490c42c20,0x15c90d8401022,0x15c90c5801024,0x1d950c8403426,0x181d490c42c40,
      0x149d0d8401042,0x149d0c5801044,0x1d590c8403446,0x14850dd801060,0x1d490d8403462,
      0x1d490c5803464,0x1d950c8403866]]
  | 8 => #[
    [
      0x21d950c8400019,0x21d950c8400429,0x21d94d08400431,0x21d94c08500438,0x21d590c8400449,
      0x21d58d08400451,0x21d58c08500458,0x21d950c8400861,0x21d950084c0868,0x21d941084c0870,
      0x21d950c8400c86,0x21d950c84010e0],
    [
      0x21d950c8401419,0x151a1c8c040429,0x21d950c8401831,0x21d950084c1838,0x15e190c8400446,
      0x21d950c8401c70,0x21159c8c041486,0x21159c8c0418c2,0x21159c80c418c4,0x21159c8c041ce0],
    [
      0x1e1950c8401819,0x1e1914c8401829,0x21d950c8402031,0x21d950c8402438,0x121d94c8400846,
      0x19e0c148501c70,0x21d950c8402886,0x21d950c8402cc2,0x21d950c4802cc4],
    [
      0x1e1950c8401c19,0x1e1914c8401c29,0x1da0c148501c31,0x1da0c108541c38,0x121d94c8401046,
      0x21d950c8403070,0x11e0c188541086,0xd821c95043089],
    [
      0x1a1d50c8400006,0x1a1d50c8401409,0x1a1d4d08401411,0x1a1d4c08501418,0x21d950c8403419,
      0x1a1cd508402021,0x1a1cd408502028,0x21d950c8403829,0x1a1cc148502030,0x21d94d08403831,
      0x21d94c08503838,0x21d950c8403c39,0x21d950c8404042,0x21d950c4804044,0x21d950c8404446,
      0x21d950c8404860,0x219d50c8404082,0x219d50c4804084,0x219d50c8404486,0x219d50c84048a0,
      0x21d950c8404cc0,0x21d950c84050c2,0x21d950c48050c4,0x21d950c84054c6,0x21d950c84058e0],
    [
      0x1a1d50c8400406,0x19521c8c040409,0x1a1d4d08401811,0x1a1d4c08501818,0x1e1950c8403819,
      0x19e0d508401821,0x19e0d408501828,0x1da114c8403829,0x1a1cc148502430,0x21d950c8405c31,
      0x21d950084c5c38,0x21d950c8406039,0x194e1c90041842,0x194e1c81041844,0x1d52188c043846,
      0x21d950c8406460,0x18d5e090041882,0x18d5e081041884,0x1d15a08c043886,0x219d14c8406490,
      0x18c21c950424c0,0x2151d88c045cc2,0x2151d880c45cc4,0x2151d88c0460c6],
    [
      0x1e1950c8404019,0x158e1c90041829,0x158e09d0041831,0x158e08501c1838,0x21d950c8406846,
      0x16119c8c041889,0x161189cc041891,0x1611884c1c1898,0x1a1cd508402ca1,0x1a1cd408502ca8,
      0x1a1cc148502cb0],
    [
      0x1a1d50c8400c06,0x16119c8c041409,0x161189cc041411,0x1611884c1c1418,0x1e1950c8404419,
      0x1a1cd508402821,0x1a1cd408502828,0x15d2188c043829,0x1a1cc148502830,0x15d2098c043831,
      0x15d2084c183838,0x11d5a08c046039,0x1e1950c8406842,0x1e1950c4806844,0x21d950c8406c46,
      0x21d950c8407060,0x1491a1cc041481,0x1491a04c1c1488,0x1d1960c8404489,0x1491860c1c1490,
      0x1d194e08404491,0x1d194c08604498,0x1e1950c8405499,0x181ce1485028a0,0x14921d8c0438a1,
      0x14921c4c1838a8,0x1611d88c0460a9,0x149205cc1838b0,0x1611c98c0460b1,0x1611c84c1860b8],
    [
      0x1e1950c8404819,0x1e1950c8406429,0x1e194d08406431,0x1e194c08506438,0x1e1950c8407046,
      0x1a1d50c8401086,0x16119c8c041c89,0x161189cc041c91,0x1611884c1c1c98],
    [
      0x15a0dc90042c19,0x1619cd08402c26,0x161d90c8402c46,0x151ca0d8402c62,0x21d950c8407464,
      0x15e1188c042c89,0x15d2098c042c91,0x219d148c047498],
    [
      0x21d950c8407819,0x21d950c8407c26,0xe19d508402046,0x15e1084c187058,0xe18951c402062,
      0xe189505c02064,0x2159d0c8407c86,0x215890dc407ca2,0x215890c5c07ca4,0xc9a151c4020c2,
      0xc9a1505c020c4,0xc985521c020e0],
    [
      0x1e1950c8407c19,0x21d950c8408026,0xe19d508402846,0x15e1084c184858,0xe18951c402862,
      0xe189505c02864,0x1d1960c8407c89,0x1d194e08407c91,0x21d950c8408498,0x14a11c4c1848c8,
      0x14a105cc1848d0],
    [
      0x1a1d50c8407801,0x1a1d148c048002,0x1a1d1480c48004,0x161d90c8403406,0x1a1d50084c7808,
      0x161d188c046c09,0x1a1d41084c7810,0x161d098c046c11,0x161d084c186c18,0x21d950c8408819,
      0x1a1c1490c48020,0x161c90d8403422,0x161c90c5803424,0x15da10c8403c26,0x1a01d490c48040,
      0x1609d0d8403442,0x1609d0c5803444,0x15e190c8403c46,0x160850dd803460,0x15e090d8403c62,
      0x15e090c5803c64,0x21d950c8408c66,0x1821d490c48080,0x14a1d0d8403482,0x14a1d0c5803484,
      0x161d90c8403c86,0x14a050dd8034a0,0x161c90d8403ca2,0x161c90c5803ca4,0x219d50c8408ca6,
      0x148610dd8034c0,0x1609d0d8403cc2,0x1609d0c5803cc4,0x2195d0c8408cc6,0x160850dd803ce0,
      0x219490dc408ce2,0x219490c5c08ce4],
    [
      0x1a1d50c8407c01,0x19e1148c047c02,0x19e11480c47c04,0x161d90c8404406,0x1a1d50084c7c08,
      0x15e1188c044409,0x1a1d41084c7c10,0x15e1098c044411,0x15e1084c184418,0x1d5a10c8403c19,
      0x19e01490c47c20,0x161c90d8404422,0x161c90c5804424,0x1d95208c043c26,0x1a01d490c48440,
      0x1609d0d8405042,0x1609d0c5805044,0x1d95208c046046,0x160850dd805060,0x1d94e090046062,
      0x1d94e081046064,0x19e1148c048c66,0x18215d084c8480,0x14a11d8c045081,0x14a11c4c185088,
      0x1d5a10c8406089,0x14a105cc185090,0x1d5a0d08406091,0x1d5a0c08506098,0x1a1d50c8408c99,
      0x21d950c84090c0],
    [
      0x21d950c8409400,0x21d950c8409801,0x219d148c049802,0x219d1480c49804,0x161d90c8405406,
      0x21d950084c9808,0x15e1188c045409,0x21d941084c9810,0x15e1098c045411,0x15e1084c185418,
      0x1e1950c8408c19,0x219c1490c49820,0x161c90d8405422,0x161c90c5805424,0x1da1148c048c26,
      0x2181d490c49840,0x1609d0d8405442,0x1609d0c5805444,0x1d92148c048c46,0x160850dd805460,
      0x1d90d4a0048c62,0x1d90d482048c64,0x21d950c8409c66,0x20195d084c9880,0x14a11d8c045481,
      0x14a11c4c185488,0x1d1960c8408c89,0x14a105cc185490,0x1d194e08408c91,0x1d194c08608c98,
      0x219d148c049c99]]
  | 9 => #[
    [
      0x261d950c8400039,0x261d590c8400059,0x261d950c8400469,0x261d94d08400471,0x261d94c08500478,
      0x261d950c8400986,0x261d950c8400de0],
    [
      0x261d950c8401039,0x261d950c8401459,0x25e1914c8401469,0x261d950c8401871,0x261d950084c1878,
      0x261d950c8401d86],
    [
      0x261d950c8402039,0x261d590c8402059,0x25e10d948402069,0x25e10d588402071,0x261d950c8402478,
      0x261d950c8402986],
    [
      0x1d61924c8401c39,0x1d611a4c8401c59,0x211d94e48402869,0x211d964c8402871,0x211d964084c2878,
      0x225d950c8400919,0x225d950c8401d29,0x225d94d08401d31,0x225d94c08501d38,0x225d590c8401d49,
      0x225d58d08401d51,0x225d58c08501d58,0x225d950c8402961,0x225d950084c2968,0x225d941084c2970],
    [
      0x261d950c8402c39,0x261d590c8402c59,0x261d950c8403069,0x261d94d08403071,0x261d94c08503078,
      0x225d950c8400d19],
    [
      0x261d950c8403439,0x15e6190c84010c6,0x165e190c8401146,0x261d950c8403986,0x261d950c8403dc2,
      0x261d950c4803dc4,0x1cc1224994431e0],
    [
      0x261d950c8404039,0x1225d94c84020c6,0x165e190c8401946,0x225159c8c043d86,0x261d950c84045c2,
      0x261d950c48045c4],
    [
      0x261d950c8404839,0x1225d94c8402cc6,0xde610188543186],
    [
      0x261d950c8404c39,0x15e610d884020c6,0x165e10d88402146,0x261d950c8405186,0x261d950c84055c2,
      0x261d950c48055c4],
    [
      0x261d950c8405839,0x1225d94084c24c6,0x1261d94c8402546,0x261d950c8405d86,0x261d950c84061c2,
      0x261d950c48061c4],
    [
      0x11a561c8c043c39,0x261d950c84064c6,0x122559c8c043d19,0x12255d88c043d29,0x225d950c8405131,
      0x225d950c8405d38,0x1d260c188542d70],
    [
      0x20c99525c405439,0x261d950c84068c6,0x1e61950c8404519,0x1e61914c8404529,0x225d950c8405531,
      0x225d950c8406138],
    [
      0x11964860c1c0c39,0x121e4c188540d86,0x261d950c8406d89],
    [
      0x261d950c8407019,0xe1519ca4046429,0xe15189e4046431,0xe15188641c6438,0x261d950c8407439,
      0x161e590c8400046,0x1625d90c8400086,0x261d950c84078c2,0x261d950c48078c4,0x261d950c8407cc6,
      0x261d950c84080e0,0x1661d90c8400106,0x25e1950c8407942,0x25e1950c4807944,0x25e1950c8407d46,
      0x25e1950c8408160,0x25da150c8407982,0x25da150c4807984,0x25da150c8407d86,0x25da150c84081a0,
      0x261d950c84085c0,0x261d950c84089c2,0x261d950c48089c4,0x261d950c8408de0],
    [
      0x20d519ca4046419,0x1950e1ca4042829,0x20d519ca4046831,0x20d519c64086838,0x261d950c8409039,
      0x1a1e550c8401446,0x1a25d50c8401486,0x1d90e24940420c2,0x1d90e24814420c4,0x261d950c84094c6,
      0x21195e48c0430e0,0x1a61d50c8400506,0x20d95e490041942,0x20d95e481041944,0x261d950c8409946,
      0x20d59e490041982,0x20d59e481041984,0x2619d50c8409986,0x20195e490c425c0,0x261d950c8409dc2,
      0x261d950c4809dc4],
    [
      0x1a61d50c8400006,0x1a61d50c8403409,0x1a61d4d08403411,0x1a61d4c08503418,0x225d950c8407419,
      0x1a61cd508404c21,0x1a61cd408504c28,0x225d950c8409029,0x1a61cc148504c30,0x225d94d08409031,
      0x225d94c08509038,0x261d950c840a039,0x15e0a50d8407842,0x15e0a50c5807844,0x261d950c840a446,
      0x261d950c840a860,0x15ca250d8407882,0x15ca250c5807884,0x2619d50c840a486,0x2619d50c840a8a0,
      0x1608650dd8084c0,0x261d950c840acc2,0x261d950c480acc4,0x261d950c840b0c6,0x1608650dd808ce0,
      0x18a1d50e4400102,0x18a1d50c6400104,0x261d950c840b506,0x1460a50dd807940,0x149e250d840a542,
      0x149e250c580a544,0x261d950c840b946,0x144a250dd807980,0x14a1e50d840a582,0x14a1e50c580a584,
      0x2619d50c840b986,0x245d950e080adc0,0x249d950e040b1c2,0x249d950c600b1c4],
    [
      0x1d60a50d8407839,0x261d950c840bcc6,0x1e61950c8407919,0xe195e490041929,0xe195ca50041931,
      0xe195c850241938],
    [
      0x215e590c8400019,0x219e550c8401429,0x219e54d08401431,0x219e54c08501438,0x225d950c840a439,
      0x21d51a48c043446,0x1521da4c8401c86,0x21d51a48c0440c2,0x21d51a480c440c4,0x261d950c840c0c6,
      0x21d51a48c0448e0,0x215e590c8401109,0x215e58d08401111,0x215e58c08501118,0x1e61950c8407d19,
      0x215e590c8402121,0x215e590084c2128,0x225d950c8409929,0x215e581084c2130,0x225d94d08409931,
      0x225d94c08509938,0x215e590c8402da0],
    [
      0x225d950c840a839,0x261d950c840c4c6,0x1e61950c8408119,0x1625d90c8402d86],
    [
      0x2148650dd808439,0x261d950c840c8c6,0x225d950c8408519,0x2195e490c42529,0x2195ca50c42531,
      0x2195c850e42538],
    [
      0x225d950c8407819,0x19d0e2494042029,0x19d0e0a54042031,0x19d0e0854242038,0x225d950c840ac39,
      0x1e151a48c044046,0x1e115a48c044086,0x21d51a48c044cc2,0x21d51a48c0458c4,0x261d950c840ccc6,
      0x19cc224950448e0,0x1a61d50c8403d09,0x1a61d4d08403d11,0x1a61d4c08503d18,0x225d950c8408919,
      0x1a61cd508405521,0xc951a0641c5528,0x225d950c8409d29,0xc95186241c5530,0x225d94d08409d31,
      0x225d94c08509d38],
    [
      0x1a61d50c8400806,0x1a61d50c8403809,0x1a61d4d08403811,0x1a61d4c08503818,0x225d950c8407c19,
      0x1a61cd508405021,0x1a61cd408505028,0x225d950c8409429,0x1a61cc148505030,0x225d94d08409431,
      0x225d94c08509438,0x225d950c840b039,0x225d950c840bc42,0x225d950c480bc44,0x225d950c840c046,
      0x225d950c840c460,0x2259d50c840bc82,0x2259d50c480bc84,0x2259d50c840c086,0x2259d50c840c4a0,
      0x225d950c840c8c0,0x225d950c840ccc2,0x225d950c480ccc4,0x261d950c840d0c6,0x261d950c840d4e0,
      0x18e1d6508403901,0x18e1d6408503908,0x211d964c8407d09,0x18e1d4248503910,0x211d94e48407d11,
      0x211d94c08647d18,0x261d950c840d919,0x1821ce548505120,0x20dd96508409521,0x20dd96408509528,
      0x211d964c840b129,0x20dd94248509530,0x211d94e4840b131,0x211d94c0864b138],
    [
      0x225d950c8408019,0x12195e48c043029,0x12195ca4c043031,0x12195c84c243038,0x2148650dd808c39,
      0x1e151a48c044846,0x1e115a48c044886,0x1d8c224950448c2,0x1d8c224914448c4,0x225d950c840d4c6,
      0x1948650e1c00ce0,0x1a61d50c8400d06,0x11cc22499443109,0x11cc20a59443111,0x11cc20859643118,
      0x225d950c8408d19],
    [
      0x160d19ca4046819,0x1610dd8a4046829,0x1520dc9a4046831,0x261d950c840dc38,0x261d950c840e039,
      0x1a1e4d508401846,0x1a25d4d08401886,0x15a0a4d1c4044c2,0x15a0a4d05c044c4,0x1d652098c049cc6,
      0x1a61d50c8401906,0x1618a50dc404542,0x1618a50c5c04544,0x1e552188c049d46,0x1609924dc404582,
      0x1609924c5c04584,0x1e515a08c049d86,0x1a4c21c950461c0,0x261d950c840e5c2,0x261d950c480e5c4],
    [
      0x1a61d50c8401006,0x1a5521c8c041c09,0x1a61d4d08404011,0x1a61d4c08504018,0x1e61950c8409019,
      0x1a5e0d508404021,0x1a5e0d408504028,0x1e5a114c8409029,0x1a61cc148505830,0x225d950c840e031,
      0x225d950084ce038,0x261d950c840e839,0x1618a50dc403c42,0x1618a50c5c03c44,0x1e552188c049846,
      0x261d950c840ec60,0x1609924dc403c82,0x1609924c5c03c84,0x15a1e50c8409886,0x2619d14c840ec90,
      0x1a4c21c95045cc0,0x15e0a50d8409cc2,0x15e0a50c5809cc4,0x261d950c840f0c6,0x18a1d50e4401102,
      0x18a1d50c6401104,0x1d166188c04a506,0x1458a50e1c03d40,0x149e124d8409942,0x149e124c5809944,
      0x1d166188c04b146,0x1449924e1c03d80,0x14a1e50d8409982,0x14a1e50c5809984,0x1d255a08c04b186,
      0x1460a50dd809dc0,0x149e250d840f1c2,0x149e250c580f1c4],
    [
      0x225d950c840ec39,0x225159c8c04ecc6,0x1a115e48c043119,0x1a25d50c8403186],
    [
      0x15d8e2490044039,0x15e11a48c044099,0x1961cd2484068a9,0x1961ce5084068b1,0x1961ce4085068b8,
      0x1e61950c840bd19,0x1658e1c90044129,0x1658e09d0044131,0x1658e08501c4138,0x166119c8c044189,
      0x1661189cc044191,0x16611884c1c4198,0x1a61cd5084069a1,0x1a61cd4085069a8,0x1a61cc1485069b0],
    [
      0x161d1a48c043419,0x1a15cd248406429,0x1a15ce508406431,0x1a15ce408506438,0x15d92248c049039,
      0x261d950c840f446,0x162519c8c043489,0x1625189cc043491,0x16251884c1c3498,0x1e25950c840c099,
      0x1a25cd5084064a1,0x1a25cd4085064a8,0x15e52188c0490a9,0x1a25cc1485064b0,0x15e52098c0490b1,
      0x15e52084c1890b8,0x166119c8c043509,0x1661189cc043511,0x16611884c1c3518,0x1e61950c840c119,
      0x1a61cd508406521,0x1a61cd408506528,0x165d2188c049129,0x1a61cc148506530,0x165d2098c049131,
      0x165d2084c189138,0x16491a1cc043581,0x16491a04c1c3588,0x1e51960c840c189,0x16491860c1c3590,
      0x1e5194e0840c191,0x1e5194c0860c198,0x1a41ce1485065a0,0x164921d8c0491a1,0x164921c4c1891a8,
      0x1649205cc1891b0],
    [
      0x125d5a08c04ec39,0x1e25950c840c499,0x126159c8c04eca9,0x1261589cc04ecb1,0x12615884c1cecb8,
      0x161d1a48c044919,0x162519c8c044989,0x1625189cc044991,0x16251884c1c4998],
    [
      0xa6151d8c04dc66,0x15a24dc81046099,0x161a4dc90046119,0x161e5188c046189,0x161d2498c046191,
      0x261d950c840f998],
    [
      0xe1da5508404c66,0x261d950c840fca6,0xe259d508404cc6,0xe258951c404ce2,0xe2589505c04ce4,
      0x25e1950c840fd26,0xe619d508404d46,0xe618951c404d62,0xe6189505c04d64,0x25d5a10c840fd86,
      0x25d5890e040fda2,0x25d5890c600fda4,0xe49a151c404dc2,0xe49a1505c04dc4,0xe4985521c04de0],
    [
      0xa2551d8c047866,0x261d950c84100a6,0x991661cc043cc6,0x9914e1e4043ce2,0x9914e1c2443ce4,
      0x1e61950c840fd19,0x191e60c0854ed58],
    [
      0xa6151d8c047066,0x1e25950c8410099,0x15e25084c18a8d8,0x1e61950c8410119,0x161e5084c18a958,
      0x1e51960c8410189,0x1e5194e08410191,0x261d950c8410598,0x160a51c4c18a9c8,0x160a505cc18a9d0],
    [
      0xa6151d8c048466,0x261d950c8410899,0x19d260c0854a8d8,0x225d950c8410526,0xe259d508405d46,
      0xe258951c405d62,0xe2589505c05d64],
    [
      0x1661d90c8407006,0x1661d188c04f409,0x1661d098c04f411,0x1661d084c18f418,0x261d950c8410c19,
      0x1661c90d8407022,0x1661c90c5807024,0x161da50c8407426,0x16609d0d8407042,0x16609d0c5807044,
      0x161e590c8407446,0x1660850dd807060,0x161e490d8407462,0x161e490c5807464,0x15da610c840a066,
      0x164a1d0d8407082,0x164a1d0c5807084,0x1625d90c8407486,0x164a050dd8070a0,0x1625c90d84074a2,
      0x1625c90c58074a4,0x15e5a10c840a0a6,0x1648610dd8070c0,0x16249d0d84074c2,0x16249d0c58074c4,
      0x15e6190c840a0c6,0x1624850dd8074e0,0x15e6090d840a0e2,0x15e6090c580a0e4,0x14a61d0d8407102,
      0x14a61d0c5807104,0x1661d90c8407506,0x14a6050dd807120,0x1661c90d8407522,0x1661c90c5807524,
      0x165da10c840a126,0x14a4610dd807140,0x16609d0d8407542,0x16609d0c5807544,0x165e190c840a146,
      0x1660850dd807560,0x165e090d840a162,0x165e090c580a164,0x1486610dd807180,0x164a1d0d8407582,
      0x164a1d0c5807584,0x1661d90c840a186,0x164a050dd8075a0,0x1661c90d840a1a2,0x1661c90c580a1a4,
      0x1648610dd8075c0,0x16609d0d840a1c2,0x16609d0c580a1c4,0x1660850dd80a1e0],
    [
      0x1a61d50c840fc01,0x19e25148c050002,0x19e251480c50004,0x1661d90c8407c06,0x1a61d50084cfc08,
      0x15e25188c04c009,0x1a61d41084cfc10,0x15e25098c04c011,0x15e25084c18c018,0x1d5a610c840a019,
      0x19e241490c50020,0x1661c90d8407c22,0x1661c90c5807c24,0x165da10c840b826,0x19e025490c50040,
      0x16609d0d8407c42,0x16609d0c5807c44,0x165e190c840b846,0x1660850dd807c60,0x165e090d840b862,
      0x165e090c580b864,0x261d950c8411066,0x1a421d490c50480,0x164a1d0d8408882,0x164a1d0c5808884,
      0x1661d90c840b086,0x164a050dd8088a0,0x1661c90d840b0a2,0x1661c90c580b0a4,0x261d950c84114a6,
      0x1648610dd8088c0,0x16609d0d840b0c2,0x16609d0c580b0c4,0x261d590c84114c6,0x1660850dd80b0e0,
      0x261d490d84114e2,0x261d490c58114e4,0x182255d084d0900,0x14a251d8c04cd01,0x14a251c4c18cd08,
      0x1d5a610c840e909,0x14a2505cc18cd10,0x1d5a60d0840e911,0x1d5a60c0850e918,0x261d950c8411919,
      0x261d950c8411d80],
    [
      0x1e55a10c840a819,0x1e595208c04a826,0x1e595208c04ec46,0x1e594e09004ec62,0x1e594e08104ec64,
      0x1a5e1148c051c66,0x1e55a10c840ec89,0x1e55a0d0840ec91,0x1e55a0c0850ec98,0x1a61d50c8411c99,
      0x1a15e50c8402d06,0x1a1d5248c042d09,0x1a1d50a4c042d11,0x1a1d5084c242d18,0x964610dd808d19,
      0x1a15c90e4402d22,0x1a15c90c6402d24,0x946521cc188d26],
    [
      0x261d950c8412066,0x2619d148c052099,0x1a61d490c50519,0x1a255d084d0526,0x1a165d084d0546,
      0x1a149d244d0562,0x1a149d064d0564,0x1961e490c50589,0x1961ca50c50591,0x1961c850e50598],
    [
      0x21a5d50c840fc19,0x21a5d50c8410026,0x21a55d0c8410046,0x21a5490dc410062,0x21a5490c5c10064,
      0x261d950c8412466,0x2191d64c840fc89,0x2191d4e4840fc91,0x219e550c8410898,0x261d950c8412899,
      0xda61d508405106,0x161e5084c18c518,0xda60951c405122,0xda609505c05124,0x96251d8c048926,
      0xda4a151c405142,0xda4a1505c05144,0x96125d8c048946,0xda485521c05160,0x9610dda4048962,
      0x9610dd82448964,0x160a51c4c18c588,0x160a505cc18c590,0x1e5194c08611d98],
    [
      0x225d950c8412000,0x225d950c8412401,0x2259d148c052802,0x2259d1480c52804,0x1661d90c840d006,
      0x225d950084d2408,0x165e1188c04d809,0x225d941084d2410,0x165e1098c04d811,0x165e1084c18d818,
      0x1e61950c8411019,0x2259c1490c52820,0x1661c90d840d022,0x1661c90c580d024,0x1e5a1148c051826,
      0x22581d490c52840,0x16609d0d840d042,0x16609d0c580d044,0x1e592148c051846,0x1660850dd80d060,
      0x1e590d4a0051862,0x1e590d482051864,0x261d950c8412c66,0x224195d084d2480,0x164a11d8c04d881,
      0x164a11c4c18d888,0x1e51960c8411089,0x164a105cc18d890,0x1e5194e08411091,0x1e5194c08611098,
      0x261d950c8413099,0x202595d084d2500,0x14a611d8c04d901,0x14a611c4c18d908,0x1d25960c8411109,
      0x14a6105cc18d910,0x1d2594e08411111,0x1d2594c08611118,0x25e1950c8413119,0x1486125cc18d980,
      0x1d0d96608411181,0x1d0d96408611188,0x25d1960c8413189,0x1d0d94248611190,0x25d194e08413191,
      0x25d194c08613198,0x261d950c8413599]]
  | 10 => #[
    [
      0x2a61d950c8400039,0x2a61d950c8400459,0x2a61d950c8400869,0x2a61d94d08400871,0x2a61d94c08500878,
      0x2a61d950c8400d86,0x2a61d950c84011e0,0x2a61d950c8401686,0x2a5e1950c8401706,0x2a61d950c8401b82,
      0x2a61d950c4801b84,0x2a61d950c8401fc0],
    [
      0x26a1d950c8400839,0x26a1d590c8400859,0x2a61d950c8402069,0x2a61d950c8402471,0x2a61d950084c2478,
      0x291961e48c042186,0x2a61d950c84029e0,0x251961e88c040a86,0x2515a1e88c040b06,0x291961e48c042782,
      0x291961e480c42784],
    [
      0x26a1d950c8400c39,0x26a1d590c8400c59,0x129961e48c042069,0x129961ca4c042071,0x129961c84c242078,
      0x2a61d950c8402d86,0x2a61d950c84031e0,0x2a61d950c8403619,0x2521d968c8400e29,0x2521d94e88400e31,
      0x2521d94c08680e38,0x2521d5a8c8400e49,0x2521d58e88400e51,0x2521d58c08680e58,0x109961ea4c042261,
      0x109961e84c242268,0x109961c68c242270],
    [
      0x26a1d950c8401039,0x26a1d590c8401059,0x26a1d950c8402869,0x26a1d94d08402871,0x129961c84c242878,
      0x26a1d950c8403186,0x2a61d950c84039e0,0x2a61d950c8403e19],
    [
      0x2a61d950c8404039,0x2a61d950c8404459,0x2a5e1914c8404469,0x2a61d950c8404871,0x2a61d950084c4878,
      0x2a61d950c8404d86,0x2a61d950c8405286,0x2a5e1914c8405306,0x2a61d950c8405782,0x2a61d950c4805784,
      0x2a61d950c8405bc0],
    [
      0x26a1d950c8404439,0x2a61d950c8405c59,0x2a61d950c8406069,0x2a61d950c8406471,0x2a61d950084c6478,
      0x29159e248c046186,0x29159e248c045e86,0x25159e288c044706,0x29159e248c046782,0x29159e2480c46784],
    [
      0x26a1d950c8404839,0x26a1d950c8406459,0x269e1914c8406469,0x2a61d950c8406871,0x2a61d950c8406c78,
      0x2a61d950c8407186,0x2a61d950c8407686,0x2a5e1914c8407706,0x2a61d950c8407b82,0x2a61d950c4807b84],
    [
      0x26a1d950c8404c39,0x12959e248c046059,0x1659229c8c046069,0x26a1d950c8407071,0x26a1d950084c7078,
      0x2a61d950c8407d86,0x2125d968c8400e19,0x211e5a94c8400e29,0x20de5a9508404e31,0x20de5a9408504e38,
      0x2a61d950c8408249,0x1491a1ea4c046251,0x1491a1e84c246258,0x1499229e4c046261,0x1499229c4c246268,
      0x2421d952884c7270],
    [
      0x2a61d950c8408439,0x2a61d950c8408859,0x2a61d950c8408c69,0x2a61d94d08408c71,0x2a61d950c8409078,
      0x1225d968c8407186,0x2a61d950c8409686,0x2a61d950c8409b06,0x2a61d950c8409f82,0x2a61d950c4809f84],
    [
      0x26a1d950c8409039,0x26a1d590c8409059,0x269e10d948409069,0x269e10d588409071,0x2a61d950c840a078,
      0x2a61d950c840a586,0x2a61d950c840aa86,0x2a5e10d94840ab06,0x2a61d950c840af82,0x2a61d950c480af84],
    [
      0x2125d968c8407039,0x2125d5a8c8407059,0x211e68d948407069,0x211e68d588407071,0x26a1d950c840a478,
      0x2a61d950c840b186,0x189161ea4c042219,0x1895229e4c046229,0x189522a5cc046231,0x2025d968c8507238,
      0x18952a1e4c046249,0x18952a25cc046251,0x2025d5a8c8507258,0x18952a61cc042261,0x201e68d948507268,
      0x201e68d588507270],
    [
      0x2a61d950c840b439,0x2a61d950c840b859,0x2a61d950c840bc69,0x2a61d94d0840bc71,0x2a61d94c0850bc78,
      0x2269d950c8401119,0x2a61d950c840c286,0x2a61d950c840c706],
    [
      0x26a1d950c840bc39,0x26a1d590c840bc59,0x2a61d950c840c869,0x151a8861cc245871,0x151a88624c1c5878,
      0x2269d950c8402919,0x2a61d950c840ce86,0x125e0c1a8854c706],
    [
      0x2a61d950c840d039,0x169e6190c84044c6,0x16a5e190c8404546,0x1d691a248c045186,0x212959e48c0499c2,
      0x212959e480c499c4,0x212959e48c04c5e0,0x2a61d950c840d646,0x1d169a248c041686,0x149e6190e84046c2,
      0x149e6190c68046c4,0x1d295a248c041706,0x14a5e190e8404742,0x14a5e190c6804744,0x1ce91a2494045382,
      0x1ce91a2481445384,0x202959e490c49bc0],
    [
      0x15e91a248c045039,0x169e6190c84050c6,0x16a5e190c8405146,0x2a61d950c840d986,0x2a61d950c840ddc2,
      0x2a61d950c480ddc4,0x1e8c12249944c9e0,0x2a25159c8c04da19,0x16691a1c8c045229,0x2a25159c8c04de31,
      0x2a25159c4c08de38,0x1cea61018854ca70],
    [
      0x122959e48c049839,0x169e6190c84054c6,0x16a5e190c8405546,0x26a1d950c840dd86,0x2a61d950c840e1c2,
      0x2a61d950c840e5c4,0x1e4c12289944bde0,0x2a61d950c840ea19,0x16691a1c8c047629,0x2a61d950c840ee31,
      0x2a61d950084cee38],
    [
      0x2a61d950c840f039,0x12a25d94c8408cc6,0x1669e190c8406546,0x212959e48c045586,0x212959e48c049dc2,
      0x212959e480c49dc4,0x2a61d950c840f646,0x2a61d950c840fa86,0x189ea10d64408ec2,0x189ea10d46408ec4,
      0x212959e48c041b06,0x14a9e190e4406742,0x14a9e190c6406744,0x20e959e490045782,0x20e959e481045784,
      0x202959e490c49fc0],
    [
      0x122959e48c049c39,0x12a25d94c8409cc6,0x16a5e190c8407946,0x22a5159c8c04ed86,0x10ca5d96a0409dc2,
      0x2a61d950c840fdc4,0x2269d950c840ee19,0x16691a1c8c047a29,0x108d59e628049e31,0x2a25159c8c04fe38],
    [
      0x2a61d950c8410039,0x12a25d94c840bcc6,0x212959e48c045986,0x2a61d950c8410646,0x2a61d950c8410a86,
      0x10a25d94e840bec2,0x10a25d94c680bec4,0x212959e48c041f06,0x20e959e490045b82,0x20e959e481045b84],
    [
      0x2a61d950c8410c39,0x1a5ea10d484088c6,0x1a69e10d48408946,0x192a561c8c04e186,0x2a61d950c84111c2,
      0x2a61d950c48111c4,0x2a61d950c8411646,0x2a61d950c8411a86,0x189ea10d64408ac2,0x189ea10d46408ac4,
      0x2a5e1950c8411b06,0x18a9e10d64408b42,0x18a9e10d46408b44,0x18ea561c9004e382,0x18ea561c8104e384,
      0x2861d950e48113c0],
    [
      0x11aa561c8c04e039,0x169e610d884094c6,0x16a5e10d88409546,0x2a61d950c8411d86,0x2a61d950c84121c2,
      0x2a61d950c48121c4,0x122a559c8c04e219,0x122a55d88c04e229,0x2a61d950c8412631,0x2a61d950c8412a38,
      0x1d2a60c18854b670],
    [
      0x26a1d950c8411039,0x169e610d88409cc6,0x16a5e10d88409d46,0x26a1d950c8412186,0x21d52a498c0511c2,
      0x2a61d950c8412dc4,0x1490d9e628049e19,0x1490da5e28049e29,0x24950e1da8052231,0x28950e1da4052e38],
    [
      0x2a61d950c8413039,0x1a5ea10c085490c6,0x1a69e10d48409146,0x192a561c8c04e586,0x196a4e1c90052dc2,
      0x196a4e1c81052dc4,0x2a61d950c8413646,0x2a61d950c8413a86,0x189ea10c245492c2,0x189ea10c065492c4,
      0x2a5e1950084d3b06,0x18a9e10d64409342,0x18a9e10d46409344,0x18ea561c9004e782,0x18ea561c8104e784,
      0x182a4e1c95052fc0],
    [
      0x11aa561c8c04e439,0x1a9e610c0854a8c6,0x1aa5e10d4840a946,0x2a61d950c8413d86,0x2a61d950c84141c2,
      0x2a61d950c48141c4,0x122a559c8c04e619,0x122a55d88c04e629,0x2269d950c8412a31,0x225e9950084d2a38,
      0x1d2a60c18854ba70],
    [
      0x15aa4e1c90052c39,0x12a25d94084cacc6,0x12a61d94c840ad46,0x26a1d950c8414186,0x1964a10e9c40adc2,
      0x2a61d950c84145c4,0x122a559c8c04fe19,0x122a55d88c04fe29,0x14a90e1da4052e31,0x14928e1c64192e38],
    [
      0x1d5a6290c8407439,0x2a61d950c84148c6,0x1d6a6190c8407519,0x1d6a6118c8407529,0x1d6a610d88409531,
      0x1daa610c0854a938,0x1e9260c18854c570,0x14a119e68c040a19,0x14a11a5e8c040a29,0x189d16a60c045e31,
      0x1c1a6290c8547638,0x14a51a1e8c040b09,0x18a915e60c045f11,0x1c2a6190c8547718,0x18a9165e0c045f21,
      0x1c2a6118c8547728,0x1c2a610d88549730],
    [
      0x1d58a10ea4409c39,0x2a61d950c8414cc6,0x1d6a6190c8407919,0x1d6a6118c8407929,0x1d6a610d88409d31,
      0x212a5d94084cad38,0x18a0d5e690046619,0x18a0d65e90046629,0x18a14ea5d0046a31,0x1c18a10ea4549e38,
      0x18a9161e4c042709,0x18a915e60c046711,0x202a5d94c8507b18,0x18a9165e0c046721,0x202a5d58c8507b28,
      0x1c2a610d88549f30],
    [
      0x11aa561c8c043839,0x12a1e4c188543986,0x10e1c2a499443989,0x122a5d94c8403a46,0x108c061daa543a70],
    [
      0x2a61d950c8415039,0x161ea590c84000c6,0x1629e590c8400146,0x162a5d90c8400186,0x2a61d950c84155c2,
      0x2a61d950c48155c4,0x2a61d950c84159e0,0x16a1e590c8400246,0x16a25d90c8400286,0x2a25d950c84156c2,
      0x2a25d950c48156c4,0x2a25d950c8415ae0,0x16a61d90c8400306,0x2a1e5950c8415742,0x2a1e5950c4815744,
      0x2a1e5950c8415b60,0x2a1da550c8415782,0x2a1da550c4815784,0x2a1da550c8415ba0,0x2a61d950c8415fc0],
    [
      0x26a1d950c8415019,0xea1519ca4054829,0xea15189e4054831,0xea15188641d4838,0x1a61e950c8400446,
      0x1a629d50c8400486,0x2a61d950c84160c2,0x2a61d950c48160c4,0x16248690dd8158e0,0x1a6a1d50c8400506,
      0x2a5e1950c8416142,0x2a5e1950c4816144,0x160a4690dd815960,0x2a5da150c8416182,0x2a5da150c4816184,
      0x16086690dd8159a0,0x2a61d950c84165c0,0x2a61d950c8416a06,0x18a1e950e4400642,0x18a1e950c6400644,
      0x18a29d50e4400682,0x18a29d50c6400684,0x2861d950e48162c0,0x18aa1d50e4400702,0x18aa1d50c6400704,
      0x285e1950e4816340,0x285da150e4816380],
    [
      0x26a1d950c8416039,0x2a61d950c8416cc6,0x1e2951a48c04f946,0x1e2915a48c04f986,0x1e2951a48c0519c2,
      0x1e2951a480c539c4,0x19e8c224950505e0,0x22a5d950c8415619,0xdda922494047629,0xdda920a54047631,
      0xdda920854247638],
    [
      0x215ea590c8400019,0x219ea550c8405c29,0x219ea54d08405c31,0x219ea54c08505c38,0x16a1e590c8401446,
      0x16a25d90c8401486,0x26a1d950c8416cc2,0x26a1d950c4816cc4,0x2a61d950c84170e0,0x16a61d90c8400d06,
      0x21d691a48c04f942,0x21d691a480c4f944,0x21d691a48c050960,0x21d529a48c04f982,0x21d529a480c4f984,
      0x21d529a48c0509a0,0x2a61d950c84175c0,0x215ea590c8404209,0x215ea58d08404211,0x215ea58c08504218,
      0x215ea590c8408621,0x215ea590084c8628,0x215ea581084c8630,0x215ea590c840b720],
    [
      0x21648690dd815839,0x26a1d950c84170c6,0x1e2951a48c050946,0x1e2915a48c050986,0x1da8c224950509c2,
      0x1da8c224914509c4,0x15a48690e1c011e0,0x22a5d950c8415a19,0x16a61d90c8401306],
    [
      0x26a1d950c8416439,0x26a1d950c84174c6,0x269e1950c8417546,0x269da150c8417586,0x2a61d950c84179c2,
      0x2a61d950c48179c4,0x2a61d950c8417de0,0x26a1d950c8415e19,0x1e90e249944aa29,0x1e90e0a5944aa31,
      0x1e90e085964aa38],
    [
      0x26a1d950c8415419,0x19e90e2494049429,0x19e90e0a54049431,0x19e90e0854249438,0x16a1e590c8401846,
      0x16a25d90c8401886,0x21e951a48c0518c2,0x21e951a48c0538c4,0x19e8c224950508e0,0x16a61d90c8401906,
      0x21d691a48c051942,0x21d691a48c053944,0x19ce822495050960,0x21d529a48c051982,0x21d529a48c053984,
      0x19cc2a24950509a0,0x26a1d950c84179c0,0x1a6a1d50c840ea09,0x1a6a1d4d0840ea11,0x1a6a1d4c0850ea18,
      0xca551a1e8052221,0xca551a0681d2228,0xca55186281d2230],
    [
      0x26a1d950c8415819,0x19d0c224a944c429,0x19d0c20a6944c431,0x19d0c2086964c438,0x16a1e590c8401c46,
      0x16a25d90c8401c86,0x1da8c224950504c2,0x1da8c224914504c4,0x19648690e1c010e0,0x16a61d90c8401d06,
      0x1d8e822495050542,0x1d8e822491450544,0x194a4690e1c01160,0x1d8c2a2495050582,0x1d8c2a2491450584,
      0x19486690e1c011a0,0x26a1d950c8417dc0,0x1a6a1d50c8403e06,0x11e8c2249944ce09,0x11e8c20a5944ce11,
      0x11e8c2085964ce18],
    [
      0x228d519ca4054819,0x1a950e1ca404b029,0x228d519ca4054c31,0x228d519c64094c38,0x1a61e950c8404446,
      0x1a629d50c8404486,0x1e990e24940498c2,0x1e990e24814498c4,0x229195e48c04cce0,0x1a6a1d50c8400906,
      0x228d95e490047542,0x228d95e481047544,0x228d59e490047582,0x228d59e481047584,0x228195e490c4a9c0,
      0x165a1e90c840d606,0x18a1e950e4404642,0x18a1e950c6404644,0x18a29d50e4404682,0x18a29d50c6404684,
      0x1c190e24a9449ac0,0x18aa1d50e4400b02,0x18aa1d50c6400b04,0x200d95e4a9047740,0x200d59e4a9047780],
    [
      0x1da2a550c8405c19,0x219ea514c8402029,0x219ea4d508406831,0x219ea4d408506838,0x1e9592248c045c46,
      0x1e951a248c045c86,0x1e990e24940484c2,0x1e990e24814484c4,0x229195e48c04c8e0,0x229195e48c042106,
      0x228d95e490046942,0x228d95e481046944,0x228d59e490046982,0x228d59e481046984,0x228195e490c4a1c0,
      0x1d22a558c8405e09,0x1d22a58d48408611,0x1d22a58c08548618,0x215ea4d908406a21,0x215ea4d808506a28,
      0x219ea415084ca230,0x219ea514c840cb10],
    [
      0x2169e590c8400819,0x21a9e550c8406029,0x21a9e54d08406431,0x21a9e54c08506438,0x1e5592288c044446,
      0x1e951a248c046086,0x225195e88c048cc2,0x225195e880c48cc4,0x225195e88c04bce0,0x225195e88c040906,
      0x224d95e890044942,0x224d95e881044944,0x224d59e890046582,0x224d59e881046584,0x224195e890c491c0,
      0x1d2a2594c8404609,0x2169e58d08404a11,0x2169e58c08504a18,0x2169e590c8408e21,0x2169e590084c8e28,
      0x2169e581084c9230,0x2169e590c840bea0],
    [
      0x19ce922494047419,0x1a168e5c90047029,0x19e90e0a54049c31,0x19e90e0854249c38,0x1e9592248c046446,
      0x1e951a248c046486,0x1e990e24940488c2,0x1e990e24814490c4,0x19608690de4058e0,0x229195e48c042506,
      0x1e4d922894046542,0x228d95e481046d44,0x1e4d1a2894046582,0x228d59e481046d84,0x1e410e28994491c0,
      0x1a56921c8c047609,0x1a6a1d4d0840ee11,0x1a6a1d4c0850ee18,0x18950e1e68049e21,0x18950e1c68249e28,
      0xca95186241d2e30],
    [
      0x1aa61d50c8400006,0x1aa61d50c840d009,0x1aa61d4d0840d011,0x1aa61d4c0850d018,0x1aa61cd508410c21,
      0x1aa61cd408510c28,0x1aa61cc148510c30,0x161e4a90d8415442,0x161e4a90c5815444,0x2a61d950c8418060,
      0x161ca690d8415482,0x161ca690c5815484,0x2a619d50c84180a0,0x16608690dd815cc0,0x1a8a1d50e4400102,
      0x1a8a1d50c6400104,0x16064a90dd815540,0x1604a690dd815580,0x18aa1d50e4400202,0x18aa1d50c6400204,
      0x14624a90dd815640,0x1460a690dd815680,0x18861d50ea400300],
    [
      0x21a5e950c8400419,0x21a5e950c8404429,0x21a5e94d08404431,0x21a5e94c08504438,0x21e951a48c04d446,
      0x195ea124c8408086,0x21e951a48c04f4c2,0x21e951a480c4f4c4,0x21e951a48c0504e0,0x219169e48c04d506,
      0x2a61d950c8418542,0x2a61d950c4818544,0x219169e48c04f582,0x219169e480c4f584,0x1a028de4950535c0,
      0x2169e590c8404609,0x2169e58d08404611,0x2169e58c08504618,0x21a5e950c8408a21,0x21a5e950084c8a28,
      0x21a5e941084c8a30,0x21a5e950c840baa0,0x219169e48c050780],
    [
      0x26a1d950c8418039,0x2a61d950c84188c6,0x2a61d950c8418d46,0x2a61d950c8419186,0x2a49d950e04189c2,
      0x2a49d950c60189c4,0x9624690dd815a19,0x1a269d50c840ba86,0x9526861cc197f06,0x1a0a9d50e440bb82,
      0x1a0a9d50c640bb84],
    [
      0x22a5d950c8416019,0x19e90e2494049829,0x19e90e0a54049831,0x19e90e0854249838,0x1e2951a48c04f446,
      0x1e2915a48c04f486,0x21e951a48c0514c2,0x21e951a48c0534c4,0x19608690de401ce0,0x21968de490051506,
      0x1d928e249404f542,0x21968de490053544,0x1d90ea249404f582,0x2194e9e490053584,0x21cd51a4a80535c0,
      0x1a1295e48c049a09,0x1a1295ca4c049a11,0x1a1295c84c249a18,0x1aa61cd508411221,0x1aa61cd408511228,
      0x1aa61cc148511230,0x1a8a1d50c6401f04],
    [
      0x1aa61d50c8400c06,0x19d692248c045009,0x19d6920a4c045011,0x19d692084c245018,0x1592a4a1cc04e021,
      0x1592a4a04c1ce028,0x1592a4860c1ce030,0x19d68e249004f842,0x19d68e248104f844,0x26a1d950c8418860,
      0x19d4ea249004f882,0x19d4ea248104f884,0x26a19d50c84188a0,0x16608690dd8174c0,0x1a8a1d50e4401902,
      0x1a8a1d50c6401904,0x19ce822495053940,0x19cc2a2495053980,0x14aa51a1cc04de01,0x14aa51a04c1cde08,
      0x14aa51860c1cde10,0x182a1ce548512a20,0x2a61d950c8419700],
    [
      0x22a5d950c8416819,0x19661e90c840d429,0x19661e8d0840d431,0x19661e8c0850d438,0x1a1169e48c04d446,
      0x1a1295e48c04d486,0x1a168de4900514c2,0x1a168de4810514c4,0x16608690dd817ce0,0x21d295a48c056906,
      0x1a0d69e49004d542,0x1a0d69e48104d544,0x1a0e95e49004d582,0x1a0e95e48104d584,0x1a028de4950515c0,
      0x1aa61d50c840d609,0x1aa61d4d0840d611,0x1aa61d4c0850d618,0x1aa61cd508411621,0x1aa61cd408511628,
      0x1aa61cc148511630,0x14926861cc197e60,0x1492a461cc197ea0,0x16a08650dd817ec0],
    [
      0x1aa61d50c8401406,0x19d16a248c041409,0x19d16a0a4c041411,0x19d16a084c241418,0x1aa61cd508411821,
      0x1aa61cd408511828,0x1aa61cc148511830,0x169e0a50d8416c42,0x169e0a50c5816c44,0x26a1d950c8418c60,
      0x19d4ea2490051882,0x19d4ea2481051884,0x26a19d50c84190a0,0x16a08650dd8178c0,0x1a8a1d50e4401502,
      0x1a8a1d50c6401504,0x16860a50dd816d40,0x19c0ea2495051980,0x14926a1d8c056e01,0x14926a1c4c196e08,
      0x14926a05cc196e10,0x145268a1cc197a20,0x259169e08c058e80],
    [
      0x15da8e249004f839,0x2a61d950c84198c6,0x15e291a48c04f919,0xea195e490046929,0xea195ca50046931,
      0xea195c850246938,0x2a61d950c8419e19,0x165a8e1c9004fa29,0x165a8e09d004fa31,0x165a8e08501cfa38,
      0x1662919c8c04fb09,0x16629189cc04fb11,0x166291884c1cfb18,0xca195ea50046b21,0xca195e850246b28,
      0xca195c690246b30],
    [
      0x2295e590c8401419,0x169d92248c045c29,0x169d920a4c045c31,0x169d92084c245c38,0x229d51a48c04d046,
      0x16921da4c8407c86,0x229d51a48c04f0c2,0x229d51a480c4f0c4,0x229d51a48c0500e0,0x2295e590c8405109,
      0x2295e58d08405111,0x2295e58c08505118,0x2295e590c8409521,0x2295e590084c9528,0x2295e581084c9530,
      0x2295e590c840c1a0,0x2115e5a8c8401609,0x2115e58e88401611,0x2115e58c08681618,0x149d922a4c045e21,
      0x149d92284c245e28,0x149d92068c245e30,0x20d5e5a908405301,0x20d5e5a808505308,0x20d5e58288505310,
      0x2015e5a9084c9720],
    [
      0x22a5d950c8418839,0x2a61d950c841a0c6,0x15e291a48c050919,0x16a25d90c840c186,0x2a61d950c841a619,
      0x2125d968c8418a29,0x2125d94e88418a31,0x2125d94c08698a38,0x1662919c8c050b09,0x16629189cc050b11,
      0x166291884c1d0b18],
    [
      0x22548690dd817439,0x2a61d950c841a8c6,0x2269d950c8417519,0x2a195e490c4a129,0x2a195ca50c4a131,
      0x2a195c850e4a138,0x2a61d950c841ae19,0x211486a4dd817629,0x2114868e5d817631,0x2114868c1da57638,
      0x2129d964c8417709,0x2129d94e48417711,0x2129d94c08657718,0xa195ea50c4a321,0xa195e850e4a328,
      0xa195c690e4a330],
    [
      0x22a5d950c8416c19,0x1a9d0e2494048429,0x1a9d0e0a54048431,0x1a9d0e0854248438,0x1ea151a48c04f046,
      0x1ea115a48c04f086,0x229d51a48c050cc2,0x229d51a48c0530c4,0x1a9cc224950500e0,0x1a6a1d50c840dd09,
      0x1a6a1d4d0840dd11,0x1a6a1d4c0850dd18,0x1a6a1cd508412121,0x1a6a1cd408512128,0x1a6a1cc148512130,
      0x2125d968c8416e09,0x2125d94e88416e11,0x2125d94c08696e18,0x189d0e2a54048621,0x189d0e2854248628,
      0x189d0e0694248630,0x18ea1d650840df01,0x18ea1d640850df08,0x18ea1d424850df10,0x182a1ce548512320],
    [
      0x1aa61d50c8402c06,0x1aa61d50c840d809,0x1aa61d4d0840d811,0x1aa61d4c0850d818,0x1aa61cd508411c21,
      0x1aa61cd408511c28,0x1aa61cc148511c30,0x22a5d950c8419842,0x22a5d950c4819844,0x22a5d950c841a060,
      0x22a59d50c8419882,0x22a59d50c4819884,0x22a59d50c841a0a0,0x22a5d950c841a8c0,0x1a8e1d650840d901,
      0x1a8e1d640850d908,0x1a8e1d424850d910,0x1a821ce548511d20,0x18ea1d650840da01,0x18ea1d640850da08,
      0x18ea1d424850da10,0x182a1ce548511e20,0x18c21d6a4850db00],
    [
      0x22a5d950c8417019,0x122995e48c04c829,0x122995ca4c04c831,0x122995c84c24c838,0x1e2951a48c050046,
      0x1e2915a48c050086,0x1da8c224950500c2,0x1da8c224914500c4,0x19648690e1c030e0,0x2291d964c8417109,
      0x2291d94e48417111,0x2291d94c08657118,0x120995ea4c04c921,0x120995e84c24c928,0x120995c68c24c930,
      0x1aa61d50c8403206,0x11e8c2249944ca09,0x11e8c20a5944ca11,0x11e8c2085964ca18,0x11c8c22a5944cb01,
      0x11c8c2285964cb08,0x11c8c2069964cb10],
    [
      0x1aa61d50c8403406,0x16a2519c8c04d809,0x16a25189cc04d811,0x16a251884c1cd818,0x1aa61cd508412421,
      0x1aa61cd408512428,0x1aa61cc148512430,0x22a5d950c8419c42,0x22a5d950c4819c44,0x22a5d950c841a460,
      0x22a59d50c8419c82,0x22a59d50c4819c84,0x22a59d50c841a4a0,0x22a5d950c841acc0,0x168a51a1cc04d901,
      0x168a51a04c1cd908,0x168a51860c1cd910,0x1a821ce548512520,0x21a69d50c8419e02,0x21a69d50c4819e04,
      0x21a69d50c841a620,0x21e69950c841ae40,0x21e5a950c841ae80],
    [
      0x2a61d950c841b039,0x1a1ea4c148506cc6,0x1a29e4d408506d46,0x1a2a5d4c08506d86,0x196a4e08501cfdc2,
      0x196a4e08411cfdc4,0x1aa1e4d508406e46,0x1aa25d4d08406e86,0x1a964e09d004fec2,0x1a964e09c104fec4,
      0x1aa61d50c8406f06,0x1aa54e1c9004ff42,0x1aa54e1c8104ff44,0x1aa4d5e09004ff82,0x1aa4d5e08104ff84,
      0x1aa4c21c950547c0],
    [
      0x16a0d19ca4054c19,0x16a10dd8a4054c29,0x16920dc9a4054c31,0x26a1d950c841b038,0x1a61e8d508404846,
      0x1a629d4d08404886,0x161a8a4d1c40ecc2,0x161a8a4d05c0ecc4,0x1a6a1d50c8404906,0x16298a50dc40ed42,
      0x16298a50c5c0ed44,0x16289924dc40ed82,0x16289924c5c0ed84,0x1a68c21c950541c0,0x1d2966188c058606,
      0x18a1e8d524404a42,0x18a1e8d506404a44,0x18a29d4d24404a82,0x18a29d4d06404a84,0x145a8a4d21c0eec0,
      0x18aa1d50e4404b02,0x18aa1d50c6404b04,0x14698a50e1c0ef40,0x14689924e1c0ef80],
    [
      0x1a28d5e490047819,0x1a294e5c90047829,0x1a168e49d0047831,0x15aa4e08501cfc38,0x1aa1e4d508407846,
      0x1aa25d4d08407886,0x19624a8d1c4078c2,0x169a0a4d05c0fcc4,0x1aa61d50c8407906,0x19660a90dc407942,
      0x16a18a50c5c0fd44,0x1964a128dc407982,0x16a09924c5c0fd84,0x152086a4d9c0fdc0,0x1a69521c8c047a09,
      0x1a569209cc047a11,0x162a51884c1cfe18,0x1a5528a1cc047a21,0x162924984c1cfe28,0x1612a4858c1cfe30],
    [
      0x1aa61d50c8404006,0x1aa5521c8c047c09,0x1aa61d4d0840f011,0x1aa61d4c0850f018,0x1aa5e0d50840f021,
      0x1aa5e0d40850f028,0x1aa61cc148513030,0x16a18a50dc40e842,0x16a18a50c5c0e844,0x2a61d950c841b460,
      0x16a09924dc40e882,0x16a09924c5c0e884,0x2a619d14c841b490,0x1aa4c21c95053cc0,0x1a8a1d50e4404102,
      0x1a8a1d50c6404104,0x16858a50e1c0e940,0x16849924e1c0e980,0x18aa1d50e4404202,0x18aa1d50c6404204,
      0x14698a50e1c0ea40,0x14689924e1c0ea80,0x18861d50ea404300],
    [
      0x26a1d950c841b439,0x2a61d950c841b8c6,0x1e9166188c059546,0x1e5295a08c058986,0x124a1968dc41b9c2,
      0x124a1968c5c1b9c4,0x1a2915e48c04ce19,0x1a269d50c840be86,0x1625d928c8410706,0x1a0a9d50e440bf82,
      0x1a0a9d50c640bf84],
    [
      0x1aa61d50c8404c06,0x1a69521c8c044c09,0x1a1295ca4c045411,0x1a1295c84c245418,0x1a11689e4c045421,
      0x1a11689c4c245428,0x1592a4860c1ce430,0x195e0a90e4405442,0x195e0a90c6405444,0x26a1d950c841b860,
      0x195ca128e4405482,0x195ca128c6405484,0x26a19d14c841b890,0x151886a4e1c0e4c0,0x1a8a1d50e4405502,
      0x1a8a1d50c6405504,0x16858a50e1c0e540,0x16849924e1c0e580,0x18a9521e4c045601,0x18a9521c4c245608,
      0x14a691860c1ce610,0x14a5285a0c1ce620,0x25952a1c8c05bb00],
    [
      0x1a151cea48414839,0x161e91a48c04d099,0x1a169cd2484148a9,0x1a169ce5084148b1,0x1a169ce4085148b8,
      0x1629d1a48c04d119,0x1a295cd248414929,0x1a295ce508414931,0x1a295ce408514938,0x162a519c8c04d189,
      0x162a5189cc04d191,0x162a51884c1cd198,0x1a2a5cd5084149a1,0x1a2a5cd4085149a8,0x1a2a5cc1485149b0,
      0x16a1d1a48c04d219,0x1aa15cd248414a29,0x1aa15ce508414a31,0x1aa15ce408514a38,0x16a2519c8c04d289,
      0x16a25189cc04d291,0x16a251884c1cd298,0x1aa25cd508414aa1,0x1aa25cd408514aa8,0x1aa25cc148514ab0,
      0x16a6119c8c04d309,0x16a61189cc04d311,0x16a611884c1cd318,0x1aa61cd508414b21,0x1aa61cd408514b28,
      0x1aa61cc148514b30,0x16a491a1cc04d381,0x16a491a04c1cd388,0x16a491860c1cd390,0x1aa41ce148514ba0],
    [
      0x15aa61cc08514466,0x169a24dc81054499,0x16a1a4dc90054519,0x16a1e5188c054589,0x16a1d2498c054591,
      0x1521ea484c194598,0x162a59cd08414626,0x162a5d90c8414646,0x16291ca4d8414662,0x16129ca4c5814664],
    [
      0xea1da5508411866,0x2a61d950c841bca6,0xea259d5084118c6,0xea258951c4118e2,0xea2589505c118e4,
      0x2a61d950c841c126,0x9929661cc04e146,0x99294e1e404e162,0x99294e1c244e164,0x2a6159d0c841c186,
      0x2a615890dc41c1a2,0x2a615890c5c1c1a4,0x990d6a1e404e1c2,0x990d6a1c244e1c4,0x990d421ea44e1e0,
      0x2a61d950c841c619,0x191e6a0c0855b658],
    [
      0xa26951d8c055466,0x2a61d950c841c8a6,0xa991661cc04e8c6,0xa9914e1e404e8e2,0xa9914e1c244e8e4,
      0x2269d950c841c119,0x15e2a5084c198958,0x2a61d950c841ce19,0x161ea5084c198e58,0x2129d964c841c309,
      0x2129d94e4841c311,0x2a61d950c841d318,0x14a2a51c4c198b48,0x14a2a505cc198b50],
    [
      0xaa6151d8c055c66,0x1ea25950c841d099,0x19e9260c085590d8,0x1ea61950c841d119,0x19d2a60c08559158,
      0x1ea51960c841d189,0x1ea5194e0841d191,0x2a61d950c841d598,0x19d0e628085591c8,0x19d0e602885591d0,
      0x2a61d950c841da26,0xe2a59d508413e46,0xe2a58951c413e62,0xe2a589505c13e64],
    [
      0xaa6151d8c057866,0x2a61d950c841dc99,0x1a5d2a0c085580d8,0x21ea5950c841d126,0xe2a59d508412946,
      0xe2a58951c412962,0xe2a589505c12964,0x2a61d950c841e226,0x926169d8c057a46,0x92614dda8057a62,
      0x92614dd82857a64,0x216a59d0c841d306,0x216a5890dc41d322,0x216a5890c5c1d324,0xcaa5a151c412b42,
      0xcaa5a1505c12b44,0xcaa585521c12b60],
    [
      0x2a61d950c841e419,0x1661da90c8415026,0x1661e990c8415046,0x1661e890d8415062,0x1661e890c5815064,
      0x16629d90c8415086,0x16629c90d84150a2,0x16629c90c58150a4,0x166289d0d84150c2,0x166289d0c58150c4,
      0x16628850dd8150e0,0x166a1d90c8415106,0x166a1c90d8415122,0x166a1c90c5815124,0x166a09d0d8415142,
      0x166a09d0c5815144,0x166a0850dd815160,0x1668a1d0d8415182,0x1668a1d0c5815184,0x1668a050dd8151a0,
      0x16688610dd8151c0,0x16a61d90c8415206,0x16a61c90d8415222,0x16a61c90c5815224,0x16a609d0d8415242,
      0x16a609d0c5815244,0x16a60850dd815260,0x16a4a1d0d8415282,0x16a4a1d0c5815284,0x16a4a050dd8152a0,
      0x16a48610dd8152c0,0x168a61d0d8415302,0x168a61d0c5815304,0x168a6050dd815320,0x168a4610dd815340,
      0x16886610dd815380],
    [
      0x1aa61d50c841bc01,0x1a9e25148c05cc02,0x1a9e251480c5cc04,0x1aa61d50084dbc08,0x1aa61d41084dbc10,
      0x1a9e241490c5cc20,0x1a9e025490c5cc40,0x1aa421d490c5d480,0x1a82255d084de100,0x182a255d084de200],
    [
      0x1aa61d50c841c001,0x1a1ea5148c05c002,0x1a1ea51480c5c004,0x1aa61d50084dc008,0x1aa61d41084dc010,
      0x1a1ea41490c5c020,0x1a9e025490c5d040,0x19e8225490c5d080,0x1a029d65084dd100,0x1821e965084dd200],
    [
      0x1aa61d50c841c401,0x1a9e25148c05c802,0x1a9e251480c5c804,0x1aa61d50084dc408,0x1aa61d41084dc410,
      0x1a9e241490c5c820,0x1a9e025490c5c840,0x1aa421d490c5d880,0x1a82255d084ddd00,0x181e2a5490c5ca00],
    [
      0x1e95a610c8418019,0x1e5969208c058c26,0x1e5952a08c058c46,0x1e5950e0a8058c62,0x1e5950e082858c64,
      0x16a61d90c8419486,0x16a61c90d84194a2,0x16a61c90c58194a4,0x16a609d0d84194c2,0x16a609d0c58194c4,
      0x16a60850dd8194e0,0x1e95a610c841b509,0x1e95a60d0841b511,0x1e95a60c0851b518,0x1a15ea50c840b606,
      0x1a1d69248c04c209,0x1a1d690a4c04c211,0x1a1d69084c24c218,0x1a15e890e440b622,0x1a15e890c640b624,
      0x1a15ca90e440b642,0x1a15ca90c640b644,0x1a15c850ea40b660],
    [
      0x2a61d950c841e866,0x2a61d950c841ec99,0x29a61d490c5d519,0x29a255d084dd926,0x29a165d084dd946,
      0x29a149d244dd962,0x29a149d064dd964,0x29961e490c5d589,0x29961ca50c5d591,0x29961c850e5d598,
      0x29e25950c841ee19,0x29e11964c841ee89,0x29e1194e4841ee91,0x29e1194c0865ee98,0x15aa1e490c5d709,
      0x15aa1ca50c5d711,0x15aa1c850e5d718,0x158a1ea50c5d781,0x158a1e850e5d788,0x158a1c690e5d790],
    [
      0x229a5d50c841bc19,0x229a5d50c841c826,0x229a55d0c841c846,0x229a5490dc41c862,0x229a5490c5c1c864,
      0x22991d64c841bc89,0x22991d4e4841bc91,0x2299e550c841e098,0xe9a61d508411d06,0x16a1e5084c19a518,
      0xe9a60951c411d22,0xe9a609505c11d24,0xe9a4a151c411d42,0xe9a4a1505c11d44,0xe9a485521c11d60,
      0x16a0a51c4c19a588,0x16a0a505cc19a590,0x211a9d64c841be09,0x211a9d4e4841be11,0x21daa550c841e218,
      0x2118dd6a4841be81,0x21d92568c841e288,0x21d9254e8841e290,0x14a2a51c4c19a708,0x14a2a505cc19a710,
      0x14a06529cc19a780],
    [
      0x229a5d50c841c419,0x229a5d50c841cc26,0x229a55d0c841cc46,0x229a5490dc41cc62,0x229a5490c5c1cc64,
      0x22991d64c841c489,0x22991d4e4841c491,0x2299e550c841dc98,0xe9a61d508412506,0x16a1e5084c19a118,
      0xe9a60951c412522,0xe9a609505c12524,0xe9a4a151c412542,0xe9a4a1505c12544,0xe9a485521c12560,
      0x16a0a51c4c19a188,0x16a0a505cc19a190,0x215a69d0c841ce06,0x215a6890dc41ce22,0x215a6890c5c1ce24,
      0x215a4a90dc41ce42,0x215a4a90c5c1ce44,0x215a4850e9c1ce60,0xc9a6a151c412702,0xc9a6a1505c12704,
      0xc9a685521c12720,0xc9a469521c12740],
    [
      0x22a5d950c841e800],
    [
      0x22a5d950c841ec00],
    [
      ]]
  | _ => #[]
-- The 23- and 24-edge tables agree up to order nine. Only the last
-- two graph levels and their incoming extension rows differ.
private def floor23 (n : ℕ) : ℕ :=
  (#[0,0,1,2,4,6,8,10,13,16,19,23] : Array ℕ)[n]?.getD 0

private def size23 (n : ℕ) : ℕ :=
  (#[1,1,1,1,1,1,3,7,15,40,182,282] : Array ℕ)[n]?.getD 0

set_option maxRecDepth 24000 in
private def graphs23 : ℕ → Array ℕ
  | 10 => #[
      0x323264633673,0x523264633673,0x723264633674,0xc23264633673,0xd23264633674,0x10c3264633673,0x1c03264633673,
      0x3043264633673,0x30c3264633674,0x3403264633673,0x3c03264633674,0x625264633673,0x725264633674,0x925264633673,
      0xa25264633673,0xb25264633674,0xe05264633673,0xe25264633674,0x10c5264633673,0x1c05264633673,0x3045264633673,
      0x30c5264633674,0x3805264633673,0x72c264633674,0xf0c264633674,0x10cc264633673,0x1c0c264633673,0x304c264633673,
      0x30cc264633674,0x10d0c64633673,0x1c10c64633673,0x73c064633674,0xd3c064633674,0x1c1c064633673,0x20dc064633673,
      0x213c064633673,0x323264933673,0x623264933673,0x723264933674,0xe03264933673,0x10c3264933673,0x1843264933673,
      0x1c03264933673,0x3043264933673,0x30c3264933674,0x3403264933673,0x3803264933673,0x3843264933674,0x626264933673,
      0x706264933673,0x726264933674,0xe06264933673,0x1846264933673,0x1c06264933673,0x20c6264933673,0x2846264933673,
      0x3046264933673,0x3806264933673,0x3846264933674,0x72e064933674,0xe0e064933673,0x1c0e064933673,0x304e064933673,
      0x6262c4933673,0x7062c4933673,0x7262c4933674,0x10c62c4933673,0x18462c4933673,0x30462c4933673,0x30c62c4933674,
      0x31062c4933673,0x38062c4933673,0x38462c4933674,0x7270c4933674,0x10c70c4933673,0x30470c4933673,0x30c70c4933674,
      0x38070c4933673,0x38470c4933674,0x10d0cc4933673,0x1850cc4933673,0x18d0cc4933674,0x2610cc4933673,0x18984c4933673,
      0x18d84c4933674,0x21384c4933673,0x23184c4933673,0x112e1c0933673,0x312e1c0933674,0x323265933674,0x723265933675,
      0x843265933673,0xc03265933673,0x1803265933673,0x1843265933674,0x18c3265933675,0x1c03265933674,0x3803265933674,
      0x3843265933675,0x3c03265933675,0x725265933675,0xc05265933673,0x18c5265933675,0x2205265933673,0x28c5265933675,
      0x3845265933675,0x27265933673,0x47265933673,0x407265933673,0x727265933676,0x807265933673,0x8c7265933675,
      0xc07265933674,0x1847265933675,0x18c7265933676,0x20c7265933675,0x28c7265933676,0x8c8465933673,0x10c8465933673,
      0x1888465933673,0x18c8465933674,0x1c08465933673,0x3408465933673,0xc08c65933673,0x1408c65933673,0x1808c65933673,
      0x18c8c65933675,0x3008c65933673,0x184c065933673,0x18cc065933674,0x1c0c065933673,0x18d8065933674,0x18d8465933675,
      0x2038465933673,0x2098465933673,0x2418465933673,0x38c65933673,0x58c65933673,0x418c65933673,0x818c65933673,
      0x18d8c65933676,0x1c18c65933675,0x2338c65933676,0x7062a5933674,0x7262a5933675,0xc062a5933673,0x38462a5933675,
      0x272a5933673,0x472a5933673,0x2072a5933673,0x7272a5933676,0x8072a5933673,0xc072a5933674,0x18c72a5933676,
      0x320c0a5933673,0x8c8d09933673,0x8c8d19933674,0xc08d19933673,0x130c98914b673,0x330c98914b674,0x3232641cb673,
      0x14c32641cb674,0x14c4c641cb674,0x3804c641cb673,0x4c4c981cb673,0x3304c981cb674,0x13330981cb674,0x3232659cb675,
      0xcc659cb673,0xcccc659cb677,0x14ccc659cb677,0x232cc659cb677,0x300cc659cb675,0x18180999cb673,0xcc01999cb674,
      0xcc03999cb675,0x13203999cb675,0x20403999cb673,0x21003999cb673,0xcccd999cb678,0x132cd999cb678,0x332cd999cb679]
  | 11 => #[
      0xe4323264633677,0x1a4323264633677,0x618323264633677,0x780323264633677,0xe08323264633677,0xe80323264633677,0xe4523264633677,
      0x164523264633677,0x1a4523264633677,0x1c4523264633677,0x618523264633677,0x780523264633677,0xa18523264633677,0xe08523264633677,
      0xf00523264633677,0x184723264633677,0x218723264633677,0x380723264633677,0x608723264633677,0x680723264633677,0x700723264633677,
      0x818723264633677,0xa08723264633677,0xb00723264633677,0xe00723264633677,0x1a4c23264633677,0x1e0c23264633677,0x618c23264633677,
      0x780c23264633677,0xa18c23264633677,0xe08c23264633677,0x380d23264633677,0x6190c3264633677,0x7810c3264633677,0xd810c3264633677,
      0x619c03264633677,0x781c03264633677,0x61b043264633677,0x783043264633677,0x6830c3264633677,0x783403264633677,0x81bc03264633677,
      0x827c03264633677,0xe4625264633677,0x164625264633677,0x1e0625264633677,0x618625264633677,0xe08625264633677,0xf00625264633677,
      0x124725264633677,0x144725264633677,0x1c0725264633677,0x380725264633677,0x608725264633677,0x700725264633677,0x818725264633677,
      0xa08725264633677,0xb00725264633677,0xe00725264633677,0x1c4925264633677,0x1a4a25264633677,0x1e0a25264633677,0x618a25264633677,
      0xc18a25264633677,0xe08a25264633677,0x1c0b25264633677,0x380b25264633677,0x540b25264633677,0x1c4e05264633677,0x618e05264633677,
      0xa18e05264633677,0xe08e05264633677,0x380e25264633677,0x608e25264633677,0x700e25264633677,0x818e25264633677,0xa08e25264633677,
      0xe00e25264633677,0x6190c5264633677,0xd410c5264633677,0x619c05264633677,0x61b045264633677,0x7030c5264633677,0x38072c264633677,
      0x46072c264633677,0x60872c264633677,0x81872c264633677,0xa0872c264633677,0xb0072c264633677,0xc0872c264633677,0xe0072c264633677,
      0x608f0c264633677,0x818f0c264633677,0xa08f0c264633677,0xe00f0c264633677,0x6190cc264633677,0x619c0c264633677,0xc61c0c264633677,
      0x61b04c264633677,0x38073c064633677,0x42473c064633677,0x81873c064633677,0xa0873c064633677,0xb0073c064633677,0xc0873c064633677,
      0x444d3c064633677,0x818d3c064633677,0xa08d3c064633677,0xc08d3c064633677,0xc40d3c064633677,0xc25c1c064633677,0xe4323264933677,
      0x618323264933677,0x708323264933677,0xe08323264933677,0xe80323264933677,0xf00323264933677,0xe4623264933677,0x618623264933677,
      0xa18623264933677,0xe08623264933677,0x1c0723264933677,0x608723264933677,0x700723264933677,0x618e03264933677,0x708e03264933677,
      0xe08e03264933677,0x709843264933677,0x711843264933677,0x709c03264933677,0x61b043264933677,0x70b043264933677,0x713043264933677,
      0x6830c3264933677,0x7030c3264933677,0x70b803264933677,0x827843264933677,0x847843264933677,0x887843264933677,0x8c3843264933677,
      0xe4626264933677,0xc18626264933677,0xe08626264933677,0xe4706264933677,0x708706264933677,0xc18706264933677,0xd08706264933677,
      0xe08706264933677,0xf00706264933677,0x1c0726264933677,0x700726264933677,0x708e06264933677,0x70a0c6264933677,0x713046264933677,
      0xe08e0e064933677,0xe46262c4933677,0x6186262c4933677,0x7086262c4933677,0xe086262c4933677,0xe206262c4933677,0xf006262c4933677,
      0xe47062c4933677,0x6187062c4933677,0xa187062c4933677,0xe087062c4933677,0x6087262c4933677,0x6207262c4933677,0x8187262c4933677,
      0x6190c62c4933677,0x6198462c4933677,0x7118462c4933677,0x61b0462c4933677,0x6230c62c4933677,0x7030c62c4933677,0x8c30c62c4933677,
      0x6087270c4933677,0x7007270c4933677,0x8187270c4933677,0x6190c70c4933677,0x7090c70c4933677,0x61b0470c4933677,0x7130470c4933677,
      0x8c30c70c4933677,0x8278470c4933677,0x3190d0cc4933677,0xcc10d0cc4933677,0x319850cc4933677,0x3198984c4933677,0xc618984c4933677,
      0x64323265933677,0x308323265933677,0x380323265933677,0x700323265933677,0x180723265933677,0x318843265933677,0x618843265933677,
      0x710843265933677,0x780843265933677,0xe80843265933677,0x318c03265933677,0x618c03265933677,0x708c03265933677,0x780c03265933677,
      0xe08c03265933677,0x319803265933677,0x519803265933677,0x509843265933677,0x511843265933677,0x581843265933677,0x701843265933677,
      0xc018c3265933677,0x703803265933677,0x807843265933677,0x813843265933677,0x883843265933677,0x80bc03265933677,0x180725265933677,
      0x440725265933677,0x318c05265933677,0x518c05265933677,0x618c05265933677,0x708c05265933677,0x51a205265933677,0x70a205265933677,
      0xe4027265933677,0x318027265933677,0x518027265933677,0xe4047265933677,0x318047265933677,0x710047265933677,0xb10047265933677,
      0xd10047265933677,0xe4407265933677,0x318407265933677,0x518407265933677,0xb08407265933677,0x100727265933677,0x318807265933677,
      0x518807265933677,0xa18807265933677,0xc18807265933677,0x8018c7265933677,0x3188c8465933677,0x3190c8465933677,0x319888465933677,
      0x3818c8465933677,0x6818c8465933677,0x318c08c65933677,0x319408c65933677,0x319808c65933677,0x6018c8c65933677,0x31984c065933677,
      0x3818cc065933677,0x4118d8465933677,0x4818d8465933677,0x318038c65933677,0x464038c65933677,0x318058c65933677,0x464058c65933677,
      0x318418c65933677,0x464418c65933677,0x318818c65933677,0x464818c65933677,0x1807262a5933677,0x708c062a5933677,0xe40272a5933677,
      0x3180272a5933677,0xe40472a5933677,0x7100472a5933677,0xe42072a5933677,0x1007272a5933677,0xa40c072a5933677,0x1188c8d19933677,
      0xd014c32641cb677,0x7014c4c641cb677,0x19800cc659cb677,0x29800cc659cb677,0x46400cc659cb677,0x60300cc659cb677,0x408cc03999cb677,
      0x420cc03999cb677,0x4213203999cb677]
  | n => graphs24 n

set_option maxRecDepth 24000 in
private def steps23 : ℕ → Array (List ℕ)
  | 9 => #[
    [
      0x261d950c8400019,0x261d950c8400429,0x261d94d08400431,0x261d94c08500438,0x261d950c8400839,0x261d590c8400449,0x261d58d08400451,
      0x261d58c08500458,0x261d590c8400859,0x261d950c8400c61,0x261d950084c0c68,0x261d950c8401069,0x261d941084c0c70,0x261d94d08401071,
      0x261d94c08501078,0x261d950c8401486,0x261d950c84018e0,0x25e1950c8401506,0x25e1950c8401960,0x261d950c8401d82,0x261d950c4801d84,
      0x261d950c8402186,0x261d950c84025a0,0x261d590c84025c0,0x261d950c84029e0],
    [
      0x225d950c8400419,0x21e5914c8400429,0x261d950c8402c31,0x261d950084c2c38,0x261d950c8403039,0x261d950c8403449,0x261d950c8403851,
      0x261d950084c3858,0x261d950c8403c59,0x25e1914c8403861,0x25e1914084c3868,0x25e1914c8403c69,0x261d950c8404070,0x261d950c8404471,
      0x261d950084c4478,0x261d950c8404886,0x261d950c8404ce0,0x25e1914c8404906,0x25e1914c8404d50,0x261d950c8405182,0x261d950c4805184,
      0x261d950c8405586,0x261d950c84059c0],
    [
      0x225d950c8400c19,0x1e61914c8403829,0x1e6190d48403831,0x225d94c08504038,0x261d950c8405c39,0x1e61194c8403849,0x1e6118d48403851,
      0x225d58c08504058,0x261d590c8405c59,0x21e50d948400c61,0x21e4c1948504068,0x25e10d948405c69,0x21e4c1588504070,0x25e10d588405c71,
      0x261d950c8406078,0x261d950c8406486,0x261d950c84068e0,0x25e10d948406506,0x25e10d948406918,0x261d950c8406d82,0x261d950c4806d84,
      0x261d950c8407186],
    [
      0x225d950c8401419,0x225d950c8404829,0x225d94d08404831,0x225d94c08504838,0x1d61924c8405439,0x225d590c8404849,0x225d58d08404851,
      0x225d58c08504858,0x1d611a4c8405459,0x225d950c8406461,0x225d950084c6468,0x211d94e48407069,0x225d941084c6470,0x211d964c8407071,
      0x211d964084c7078,0x261d950c8407486,0x261d950c84078e0,0x211d964c8401509,0x211d94e48401511,0x211d94c08641518,0x225d950c8402119,
      0x20dd96508404921,0x20dd96408504928,0x225d950c8405529,0x20dd94248504930,0x225d94d08405531,0x225d94c08505538,0x20dd5a508404941,
      0x20dd5a408504948,0x225d590c8405549,0x20dd58248504950,0x225d58d08405551,0x225d58c08505558,0x201d965084c6560,0x225d950c8407161,
      0x225d950084c7168,0x225d941084c7170],
    [
      0x225d950c8401819,0x225d950c8404c29,0x225d94d08404c31,0x225d94c08504c38,0x261d950c8407c39,0x225d590c8404c49,0x225d58d08404c51,
      0x225d58c08504c58,0x261d590c8407c59,0x225d950c8406861,0x225d950084c6868,0x261d950c8408069,0x225d941084c6870,0x261d94d08408071,
      0x261d94c08508078,0x225d950c8407886,0x261d950c84084e0,0x261d950c8408906,0x261d950c8408d09,0x261d94d08408d11,0x261d94c08508d18,
      0x225d950c8402919],
    [
      0x261d950c8409019,0x1651a1c8c044829,0x261d950c8409431,0x261d950084c9438,0x261d950c8409839,0x161e590c8400446,0x261d950c8409c70,
      0x261d950c840a086,0x261d950c840a4c2,0x261d950c480a4c4,0x15e6190c84030c6,0x261d950c840a8e0,0x25e1950c840a106,0x25e1950c840a542,
      0x25e1950c480a544,0x165e190c8403146,0x25e1950c840a960,0x261d950c840ad82,0x261d950c480ad84,0x261d950c840b186,0x261d950c840b5a0,
      0x261d950c840b9c0,0x261d950c840bdc2,0x261d950c480bdc4,0x1cc1224994481e0],
    [
      0x225d950c8409419,0x1651a1c8c045029,0x261d950c840c031,0x261d950c840c438,0x261d950c840c839,0x165e190c8403846,0x261d950c840cc70,
      0x225159c8c04a486,0x261d950c840d0c2,0x261d950c480d0c4,0x1225d94c8405cc6,0x261d950c840d4e0,0x261d950c840d906,0x261d950c840dd42,
      0x261d950c480dd44,0x165e190c8404546,0x261d950c840e182,0x261d950c480e184,0x225159c8c04bd86,0x261d950c840e5c0,0x261d950c840e9c2,
      0x261d950c480e9c4],
    [
      0x225d950c8409c19,0x1651a1c8c045829,0x225d950c840cc31,0x225d950084ccc38,0x261d950c840ec39,0x1261d94c8404c46,0x261d950c840f070,
      0x225159c8c04a886,0x225159c8c04d4c2,0x225159c80c4d4c4,0x1225d94c8407cc6,0x261d950c840f4e0,0x11e24c188546906,0x1a1165c8c048d09,
      0x261d950c840f982,0x261d950c480f984,0xde610188548186],
    [
      0x1e61950c840c019,0x1e61914c840c029,0x261d950c840fc31,0x261d950c8410038,0x261d950c8410439,0x1a1e50d48400c46,0x1a1e4c148509c70,
      0x261d950c8410886,0x261d950c8410cc2,0x261d950c4810cc4,0x15e610d88405cc6,0x25e1950c8410906,0x25e1950c8410d42,0x25e1950c4810d44,
      0x165e10d88405d46,0x261d950c8411182,0x261d950c4811184,0x261d950c8411586,0x261d950c8411988,0x261d950c8411dc0,0x261d950c84121c2,
      0x261d950c48121c4],
    [
      0x1e61950c840c419,0x1e61914c840c429,0x225d950c8410031,0x21e5950084d0038,0x261d950c8412439,0x1a1e4c148504046,0x19524860c1c5870,
      0x261d950c8412886,0x194e486101ce4c2,0x194e486011ce4c4,0x1225d94084c60c6,0x25e1950084d2906,0x18d6485d020e542,0x18d6485c120e544,
      0x1261d94c8406146,0x261d950c8412d82,0x261d950c4812d84,0x261d950c8413186,0x261d950c84135c0,0x261d950c84139c2,0x261d950c48139c4],
    [
      0x1e61950c840d819,0x1e61914c840d829,0x225d950c8410831,0x225d950c8412838,0x11a561c8c04bc39,0x1a5e10d48406446,0x16124858c1ca870,
      0x261d950c8413c86,0x261d950c84140c2,0x261d950c48140c4,0x261d950c84144c6,0x1d21a54c840d909,0x215da50c8410911,0x215da50c8412918,
      0x122559c8c04bd19,0x215d924c8410921,0x215d924c8412928,0x12255d88c04bd29,0x261d950c8414930,0x225d950c8411531,0x225d950c8413138,
      0x14926058c1ca950,0x14924618c1ca960,0x1d260c188547d70],
    [
      0x1e61950c840dc19,0x1e61914c840dc29,0x225d950c8410c31,0x158e486101ce438,0x20c99525c412039,0x1261d94c8406c46,0x1a5e0c14850f870,
      0x225d950c8414086,0x194a10e5c406cc2,0x261d950c8414cc4,0x261d950c84150c6,0x261d950c8415509,0x1cc99526040dd11,0x261d950c8415918,
      0x1e61950c840e919,0x1cc99166040dd21,0x261d914c8415928,0x1e61914c840e929,0x16124858c1ce530,0x225d950c8412131,0x225d950c8413938],
    [
      0x1e61950c840f019,0x1e61914c840f029,0x11960864c1c8c31,0x1196085cc248c38,0x11964860c1c2839,0x1261d94c8408446,0x10c1c8659608470,
      0x125e0c188548c86,0x261d950c8415c89,0x11e60c188548d06,0x25e1950c8415d09,0x24c1886151d5d81,0x1cc18865520f182,0x1cc18865160f184,
      0x121e4c188542986,0x24c1885d5215d88,0x261d950c8416189],
    [
      0x1a61d50c8400006,0x1a61d50c8409009,0x1a61d4d08409011,0x1a61d4c08509018,0x261d950c8416419,0x1a61cd50840fc21,0x1a61cd40850fc28,
      0xe1519ca4054429,0x1a61cc14850fc30,0xe15189e4054431,0xe15188641d4438,0x261d950c8416839,0x261d950c8416c42,0x261d950c4816c44,
      0x161e590c8400846,0x261d950c8417060,0x2619d50c8416c82,0x2619d50c4816c84,0x1625d90c8400886,0x2619d50c84170a0,0x261d950c84174c0,
      0x261d950c84178c2,0x261d950c48178c4,0x261d950c8417cc6,0x261d950c84180e0,0x25a1d50c8416d02,0x25a1d50c4816d04,0x1661d90c8400906,
      0x25a1d50c8417120,0x25e1950c8417540,0x25e1950c8417942,0x25e1950c4817944,0x25e1950c8417d46,0x25e1950c8418160,0x25da150c8417580,
      0x25da150c8417982,0x25da150c4817984,0x25da150c8417d86,0x25da150c84181a0,0x261d950c84185c0,0x261d950c84189c2,0x261d950c48189c4,
      0x261d950c8418de0],
    [
      0x1a61d50c8400406,0x196521c8c044809,0x1a61d4d08409411,0x1a61d4c08509418,0x20d519ca4054419,0x19e60d50840c021,0x19e60d40850c028,
      0x1950e1ca4047029,0x1a61cc148510030,0x20d519ca4055031,0x20d519c64095038,0x261d950c8419039,0x15a0a50dc40a442,0x15a0a50c5c0a444,
      0x1a1e550c8403c46,0x261d950c8419460,0x158a250dc40a482,0x158a250c5c0a484,0x1a25d50c8403c86,0x2619d50c84194a0,0x1588650e1c0b8c0,
      0x1d90e2494045cc2,0x1d90e2481445cc4,0x261d950c84198c6,0x21195e48c0480e0,0x18e55e09004d902,0x18e55e08104d904,0x1a61d50c8401106,
      0x261d950c8419d10,0x18e421c95052940,0x20d95e490044542,0x20d95e481044544,0x261d950c841a146,0x18c261c95052980,0x20d59e490044582,
      0x20d59e481044584,0x2619d50c841a186,0x20195e490c461c0,0x261d950c841a5c2,0x261d950c481a5c4],
    [
      0x261d950c841a801,0x261d950c841ac02,0x261d950c481ac04,0x1a61d50c8400806,0x261d950084da808,0x1a61d50c8409809,0x261d941084da810,
      0x1a61d4d08409811,0x1a61d4c08509818,0x225d950c8416819,0x261d950c841b020,0x1a61cd508410421,0x1a61cd408510428,0x225d950c8419029,
      0x1a61cc148510430,0x225d94d08419031,0x225d94c08519038,0x261d950c841b439,0x261d950c841b840,0x15e0a50d8417842,0x15e0a50c5817844,
      0x261d950c841bc46,0x261d950c841c060,0x2619d50c841b880,0x15ca250d8417882,0x15ca250c5817884,0x2619d50c841bc86,0x2619d50c841c0a0,
      0x1608650dd8184c0,0x261d950c841c4c2,0x261d950c481c4c4,0x261d950c841c8c6,0x1608650dd818ce0,0x245d950e081ad00,0x18a1d50e4400902,
      0x18a1d50c6400904,0x261d950c841cd06,0x1460a50dd817940,0x149e250d841bd42,0x149e250c581bd44,0x261d950c841d146,0x144a250dd817980,
      0x14a1e50d841bd82,0x14a1e50c581bd84,0x2619d50c841d186,0x245d950e081c5c0,0x249d950e041c9c2,0x249d950c601c9c4],
    [
      0x225d950c8416c19,0x1960a50dc40a429,0x1960a4d1c40a431,0x1960a4c1c50a438,0x1d60a50d8417839,0x261d950c841d446,0x261d950c841d886,
      0x255ca10d841d8c2,0x261d950c841dcc4,0x261d950c841e0c6,0x261d950c841e4e0,0x1a61d50c840a509,0x1a61d4d0840a511,0x1a61d4c0850a518,
      0x1e61950c8417919,0x1a61cd508410d21,0x1a61cd408510d28,0xe195e490044529,0x1a61cc148510d30,0xe195ca50044531,0xe195c850244538,
      0x255ca10d841e584,0x261d950c841e9a0],
    [
      0x1a61d50c8401406,0x1a61d50c840a009,0x1a61d4d0840a011,0x1a61d4c0850a018,0x215e590c8400819,0x1a61cd508410821,0x1a61cd408510828,
      0x219e550c8403c29,0x1a61cc148510830,0x219e54d08403c31,0x219e54c08503c38,0x225d950c841bc39,0x225d950c841d442,0x225d950c481d444,
      0x21d51a48c049846,0x261d950c841ec60,0x2259d50c841d882,0x2259d50c481d884,0x1521da4c8405486,0x261d950c841f0a0,0x261d950c841f4c0,
      0x21d51a48c04c8c2,0x21d51a480c4c8c4,0x261d950c841f8c6,0x21d51a48c04ece0,0x14a51a1cc04ad01,0x14a51a04c1cad08,0x215e590c8403109,
      0x14a51860c1cad10,0x215e58d08403111,0x215e58c08503118,0x1e61950c8417d19,0x1825ce148514920,0x215e590c8405d21,0x215e590084c5d28,
      0x225d950c841a129,0x215e581084c5d30,0x225d94d0841a131,0x225d94c0851a138,0x261d950c841fd80,0x215e590c8407da0],
    [
      0x225d950c8417019,0x225d950c8419429,0x225d94d08419431,0x225d94c08519438,0x225d950c841c039,0x225d950c841ec46,0x2259d50c841f086,
      0x261d950c84200c2,0x261d950c48200c4,0x261d950c84204c6,0x261d950c84208e0,0x1a61d50c8401906,0x1a61d50c840a909,0x1a61d4d0840a911,
      0x1a61d4c0850a918,0x1e61950c8418119,0x2259d50c841e982,0x2259d50c481e984,0x1625d90c8407d86],
    [
      0x225d950c8417419,0x1948650e1c0b829,0x194864d21c0b831,0x194864c21d0b838,0x2148650dd818439,0x225d950c841f446,0x2259d50c841f486,
      0x2148650dd81f4c2,0x2148650d9c1f4c4,0x261d950c8420cc6,0x1588650e1c024e0,0x1661d90c8402506,0x1a61d50c840b909,0x1a61d4d0840b911,
      0x1a61d4c0850b918,0x225d950c8418519,0x1a61cd508411d21,0x1a61cd408511d28,0x2195e490c46129,0x1a61cc148511d30,0x2195ca50c46131,
      0x2195c850e46138],
    [
      0x1a61d50c8401c06,0x1a61d50c840ac09,0x1a61d4d0840ac11,0x1a61d4c0850ac18,0x225d950c8417819,0x1a61cd508411021,0x1a61cd408511028,
      0x19d0e2494045c29,0x1a61cc148511030,0x19d0e0a54045c31,0x19d0e0854245c38,0x225d950c841c439,0x165ca10d841d842,0x225d950c481dc44,
      0x1e151a48c04c846,0x225d950c8420060,0x1649e10d841d882,0x2259d50c481dc84,0x1e115a48c04c886,0x2259d50c84200a0,0x1608650dd81f4c0,
      0x21d51a48c0504c2,0x21d51a48c0524c4,0x261d950c84210c6,0x19cc2249504ece0,0x261d950c8421501,0x261d950c8421904,0x1490e5c601a1508,
      0x1a61d50c840bd09,0x1490e45e01a1510,0x1a61d4d0840bd11,0x1a61d4c0850bd18,0x225d950c8418919,0x261d950c8421d20,0x1a61cd508412121,
      0xc951a0641d2128,0x225d950c841a529,0xc95186241d2130,0x225d94d0841a531,0x225d94c0851a538],
    [
      0x261d950c8422001,0x261d950c8422402,0x261d950c4822404,0x1a61d50c8402006,0x261d950084e2008,0x1a61d50c840b009,0x261d941084e2010,
      0x1a61d4d0840b011,0x1a61d4c0850b018,0x225d950c8417c19,0x261d950c8422820,0x1a61cd508411421,0x1a61cd408511428,0x225d950c8419829,
      0x1a61cc148511430,0x225d94d08419831,0x225d94c08519838,0x225d950c841c839,0x261d950c8422c40,0x225d950c841e042,0x225d950c481e044,
      0x225d950c841f846,0x225d950c8420460,0x2619d50c8422c80,0x2259d50c841e082,0x2259d50c481e084,0x2259d50c841f886,0x2259d50c84204a0,
      0x225d950c8420cc0,0x225d950c84210c2,0x225d950c48210c4,0x261d950c84230c6,0x261d950c84234e0,0x241d961084e2100,0x18e1d650840b101,
      0x18e1d640850b108,0x211d964c8417d09,0x18e1d424850b110,0x211d94e48417d11,0x211d94c08657d18,0x261d950c8423919,0x1821ce548511520,
      0x20dd96508419921,0x20dd96408519928,0x211d964c841c929,0x20dd94248519930,0x211d94e4841c931,0x211d94c0865c938],
    [
      0x1a61d50c8402406,0x1a61d50c840b409,0x1a61d4d0840b411,0x1a61d4c0850b418,0x225d950c8418019,0x1a61cd508411821,0x1a61cd408511828,
      0x12195e48c048029,0x1a61cc148511830,0x12195ca4c048031,0x12195c84c248038,0x2148650dd818c39,0x225d950c841e442,0x225d950c481e444,
      0x1e151a48c04ec46,0x225d950c8420860,0x2259d50c841e482,0x2259d50c481e484,0x1e115a48c04ec86,0x2259d50c84208a0,0x1948650e1c024c0,
      0x1d8c2249504ecc2,0x1d8c2249144ecc4,0x225d950c84234c6,0x1948650e1c028e0,0x18c865521c11901,0x2148650dd820902,0x2148650d9c20904,
      0x1a61d50c8402906,0x18c865421d11908,0x11cc22499448109,0x18c864161d11910,0x11cc20a59448111,0x11cc20859648118,0x225d950c8418d19],
    [
      0x1a61d50c8402c06,0x1a5521c8c045009,0x1965209cc045011,0x1a61d4c0850c418,0x160d19ca4055019,0x19524a1cc045021,0x1a5e0d40850c428,
      0x1610dd8a4055029,0x19e60c14850c430,0x1520dc9a4055031,0x261d950c8423c38,0x261d950c8424039,0x1a54e1c9004e042,0x1a54e1c8104e044,
      0x1a1e4d508404446,0x261d950c8424460,0x1a4d5e09004e082,0x1a4d5e08104e084,0x1a25d4d08404486,0x2619d14c8424490,0x1a4c21c95052cc0,
      0x15a0a4d1c40e8c2,0x15a0a4d05c0e8c4,0x1d652098c05a4c6,0x18e55ca1004e102,0x18e55ca0104e104,0x1a61d50c8404506,0x25a1d0d48424508,
      0x18e4209d5052d40,0x1618a50dc40e942,0x1618a50c5c0e944,0x1e552188c05a546,0x18c24a1d5052d80,0x1609924dc40e982,0x1609924c5c0e984,
      0x1e515a08c05a586,0x1a4c21c950539c0,0x261d950c84249c2,0x261d950c48249c4],
    [
      0x261d950c8424c01,0x261d950c8425002,0x261d950c4825004,0x1a61d50c8403006,0x261d950084e4c08,0x1a5521c8c045409,0x261d950c8425410,
      0x1a61d4d0840c811,0x1a61d4c0850c818,0x1e61950c8419019,0x2619d14c8425420,0x1a5e0d50840c821,0x1a5e0d40850c828,0x1e5a114c8419029,
      0x1a61cc148512430,0x225d950c8424031,0x225d950084e4038,0x261d950c8425839,0x261d950c8425c40,0x1618a50dc40bc42,0x1618a50c5c0bc44,
      0x1e552188c05a046,0x261d950c8426060,0x2619d14c8425c80,0x1609924dc40bc82,0x1609924c5c0bc84,0x15a1e50c841a086,0x2619d14c8426090,
      0x1a4c21c950530c0,0x15e0a50d841a4c2,0x15e0a50c581a4c4,0x261d950c84264c6,0x245d950e0825100,0x18a1d50e4403102,0x18a1d50c6403104,
      0x1d166188c05bd06,0x1458a50e1c0bd40,0x149e124d841a142,0x149e124c581a144,0x1d166188c05c946,0x1449924e1c0bd80,0x14a1e50d841a182,
      0x14a1e50c581a184,0x1d255a08c05c986,0x1460a50dd81a5c0,0x149e250d84265c2,0x149e250c58265c4],
    [
      0x1e61950c8419419,0x1e5a114c8419c29,0x225d950c8424431,0x225d950084e4438,0x225d950c8426039,0x1e552188c059c46,0x1e515a08c059486,
      0x225159c8c0644c2,0x225159c80c644c4,0x225159c8c0660c6,0x1a61d50c8404d06,0x1a515e08c044d09,0x1a61d4d0840d511,0x1a61d4c0850d518,
      0x1a115e48c048119,0x1a4d5e09004d582,0x1a4d5e08104d584,0x1a25d50c8408186,0x261d950c8426990],
    [
      0x1e61950c841d419,0x1618e5c90049429,0x1618e49d0049431,0x1618e48501c9438,0x15d8e249004c839,0x261d950c8426c46,0x162519c8c049489,
      0x1625189cc049491,0x16251884c1c9498,0x15e11a48c04c899,0x1a25cd5084140a1,0x1a25cd4085140a8,0x1961cd2484150a9,0x1a25cc1485140b0,
      0x1961ce5084150b1,0x1961ce4085150b8,0x1d21964c841d509,0x1d2194e4841d511,0x1d2194c0865d518,0x1e61950c841e119,0x1498e61d0049521,
      0x1498e60501c9528,0x1658e1c9004c929,0x1498e46101c9530,0x1658e09d004c931,0x1658e08501cc938,0x14a51a1cc049581,0x14a51a04c1c9588,
      0x166119c8c04c989,0x14a51860c1c9590,0x1661189cc04c991,0x16611884c1cc998,0x1825ce1485141a0,0x1a61cd5084151a1,0x1a61cd4085151a8,
      0x1a61cc1485151b0],
    [
      0x1a61d50c8407406,0x166119c8c049009,0x1661189cc049011,0x16611884c1c9018,0x161d1a48c049819,0x1a61cd508413c21,0x1a61cd408513c28,
      0x1a15cd248414429,0x1a61cc148513c30,0x1a15ce508414431,0x1a15ce408514438,0x15d92248c059039,0x1e61950c8426c42,0x1e61950c4826c44,
      0x261d950c8427046,0x261d950c8427460,0x16491a1cc049081,0x16491a04c1c9088,0x162519c8c049889,0x16491860c1c9090,0x1625189cc049891,
      0x16251884c1c9898,0x1e25950c841f899,0x1a41ce148513ca0,0x1a25cd5084144a1,0x1a25cd4085144a8,0x15e52188c0590a9,0x1a25cc1485144b0,
      0x15e52098c0590b1,0x15e52084c1990b8,0x14a51a1cc049101,0x14a51a04c1c9108,0x166119c8c049909,0x14a51860c1c9110,0x1661189cc049911,
      0x16611884c1c9918,0x1e61950c841f919,0x1825ce148513d20,0x1a61cd508414521,0x1a61cd408514528,0x165d2188c059129,0x1a61cc148514530,
      0x165d2098c059131,0x165d2084c199138,0x14851a60c1c9180,0x16491a1cc049981,0x16491a04c1c9988,0x1e51960c841f989,0x16491860c1c9990,
      0x1e5194e0841f991,0x1e5194c0861f998,0x1a41ce1485145a0,0x164921d8c0591a1,0x164921c4c1991a8,0x1649205cc1991b0],
    [
      0x1e61950c841ec19,0x165d2188c059c29,0x165d2098c059c31,0x165d2084c199c38,0x125d5a08c066039,0x225d950c8427446,0x1e51960c841ec89,
      0x1e5194e0841ec91,0x1e5194c0861ec98,0x1e25950c8420499,0x164921d8c059ca1,0x164921c4c199ca8,0x126159c8c0660a9,0x1649205cc199cb0,
      0x1261589cc0660b1,0x12615884c1e60b8,0x1a61d50c8407906,0x166119c8c049d09,0x1661189cc049d11,0x16611884c1c9d18,0x161d1a48c04ed19,
      0x16491a1cc049d81,0x16491a04c1c9d88,0x162519c8c04ed89,0x16491860c1c9d90,0x1625189cc04ed91,0x16251884c1ced98],
    [
      0x165a0dc90055819,0x16619cd08414c26,0x1661d90c8414c46,0x1651ca0d8414c62,0x1525ca0c5814c64,0xa6151d8c063c66,0x165e1188c055889,
      0x165d2098c055891,0x261d950c8427898,0x15a24dc81053899,0x15e611880c55909,0x15e520980c55911,0x25e1950c4827918,0x161a4dc90053919,
      0x15c9025a0c55981,0x25d1860d4827988,0x161e5188c053989,0x25d058e14827990,0x161d2498c053991,0x261d950c8427d98],
    [
      0x261d950c8428019,0x15da610c841a826,0xe619d50840fc46,0x161e5084c1a7458,0xe618951c40fc62,0xe6189505c0fc64,0xe1da5508410466,
      0x15e2590c841a886,0x15e2490d841a8a2,0x15e2490c581a8a4,0x261d950c84284a6,0xe49a151c40fcc2,0xe49a1505c0fcc4,0xe259d5084104c6,
      0xe4985521c0fce0,0xe258951c4104e2,0xe2589505c104e4,0x161e590c841a906,0x161e490d841a922,0x161e490c581a924,0x25e1950c8428526,
      0xca5a151c40fd42,0xca5a1505c0fd44,0xe619d508410546,0xca585521c0fd60,0xe618951c410562,0xe6189505c10564,0x160a5d0d841a982,
      0x160a5d0c581a984,0x25d5a10c8428586,0x160a450dd81a9a0,0x25d5890e04285a2,0x25d5890c60285a4,0xc85a5521c0fdc0,0xe49a151c4105c2,
      0xe49a1505c105c4,0xe4985521c105e0],
    [
      0x1d5a610c841a819,0x1d965208c05ac26,0xe619d508410846,0x15e25084c19ec58,0xe618951c410862,0xe6189505c10864,0xa2551d8c057866,
      0x1d965208c065086,0x1d964e0900650a2,0x1d964e0810650a4,0x261d950c84288a6,0xe49a151c4110c2,0xe49a1505c110c4,0x991661cc04bcc6,
      0xe4985521c110e0,0x9914e1e404bce2,0x9914e1c244bce4,0x1d5a610c8424d09,0x1d5a60d08424d11,0x1d5a60c08525518,0x1e61950c8428519,
      0x14a611c4c1a0148,0x14a6105cc1a0150,0x191e60c08566158,0x261d950c8428dc0],
    [
      0x15da5208c05ac19,0x261d950c8429026,0xe619d508413c46,0x161e5084c197058,0xe618951c413c62,0xe6189505c13c64,0xa6151d8c056466,
      0x15e25188c05ac89,0x15e25098c05ac91,0x15e25084c19b898,0x1e25950c8428899,0x160a51c4c1970c8,0x160a505cc1970d0,0x15e25084c19c0d8,
      0x161e5188c05ad09,0x161e5098c05ad11,0x161e5084c19b918,0x1e61950c8428919,0x14a251c4c197148,0x14a2505cc197150,0x161e5084c19c158,
      0x160a51d8c05ad81,0x160a51c4c19b988,0x1e51960c8428989,0x160a505cc19b990,0x1e5194e08428991,0x261d950c8429598,0x1486521cc1971c0,
      0x160a51c4c19c1c8,0x160a505cc19c1d0],
    [
      0x19d660c08525419,0x1d625084c19b826,0xe619d508414846,0x161a5084c1df058,0xe618951c414862,0xe6189505c14864,0xa6151d8c058466,
      0x19ce61408525489,0x19ce60148525491,0x1d9260c0855b098,0x261d950c8429899,0x160a5184c1df0c8,0x160a5058c1df0d0,0x19d260c0855c0d8,
      0x1d625084c1a5d06,0x1d624c8501a5d22,0x1d624c8411a5d24,0x225d950c8429526,0x14925cc18621d42,0x14925cc05a21d44,0xe259d508413146,
      0x149244c1da21d60,0xe258951c413162,0xe2589505c13164],
    [
      0x1a61d50c8428001,0x1a61d148c069002,0x1a61d1480c69004,0x1661d90c8416406,0x1a61d50084e8008,0x1661d188c067009,0x1a61d41084e8010,
      0x1661d098c067011,0x1661d084c1a7018,0x261d950c8429c19,0x1a61c1490c69020,0x1661c90d8416422,0x1661c90c5816424,0x161da50c8416826,
      0x1a601d490c69040,0x16609d0d8416442,0x16609d0c5816444,0x161e590c8416846,0x1660850dd816460,0x161e490d8416862,0x161e490c5816864,
      0x15da610c841b466,0x1a421d490c69080,0x164a1d0d8416482,0x164a1d0c5816484,0x1625d90c8416886,0x164a050dd8164a0,0x1625c90d84168a2,
      0x1625c90c58168a4,0x15e5a10c841b4a6,0x1648610dd8164c0,0x16249d0d84168c2,0x16249d0c58168c4,0x15e6190c841b4c6,0x1624850dd8168e0,
      0x15e6090d841b4e2,0x15e6090c581b4e4,0x18261d490c69100,0x14a61d0d8416502,0x14a61d0c5816504,0x1661d90c8416906,0x14a6050dd816520,
      0x1661c90d8416922,0x1661c90c5816924,0x165da10c841b526,0x14a4610dd816540,0x16609d0d8416942,0x16609d0c5816944,0x165e190c841b546,
      0x1660850dd816960,0x165e090d841b562,0x165e090c581b564,0x1486610dd816580,0x164a1d0d8416982,0x164a1d0c5816984,0x1661d90c841b586,
      0x164a050dd8169a0,0x1661c90d841b5a2,0x1661c90c581b5a4,0x1648610dd8169c0,0x16609d0d841b5c2,0x16609d0c581b5c4,0x1660850dd81b5e0],
    [
      0x261d950c842a000,0x1a61d50c8428401,0x19e25148c068802,0x19e251480c68804,0x1661d90c8417c06,0x1a61d50084e8408,0x15e25188c05f809,
      0x1a61d41084e8410,0x15e25098c05f811,0x15e25084c19f818,0x1d5a610c841b419,0x19e241490c68820,0x1661c90d8417c22,0x1661c90c5817c24,
      0x165da10c841d026,0x19e025490c68840,0x16609d0d8417c42,0x16609d0c5817c44,0x165e190c841d046,0x1660850dd817c60,0x165e090d841d062,
      0x165e090c581d064,0x261d950c842a466,0x1a421d490c69480,0x164a1d0d8418882,0x164a1d0c5818884,0x1661d90c841c886,0x164a050dd8188a0,
      0x1661c90d841c8a2,0x1661c90c581c8a4,0x261d950c842a8a6,0x1648610dd8188c0,0x16609d0d841c8c2,0x16609d0c581c8c4,0x261d590c842a8c6,
      0x1660850dd81c8e0,0x261d490d842a8e2,0x261d490c582a8e4,0x182255d084e9900,0x14a251d8c061101,0x14a251c4c1a1108,0x1d5a610c8425909,
      0x14a2505cc1a1110,0x1d5a60d08425911,0x1d5a60c08525918,0x261d950c842ad19,0x261d950c842b180],
    [
      0x1661d90c841fc06,0x165e1188c05fc09,0x165e1098c05fc11,0x165e1084c19fc18,0x1e55a10c841c019,0x1661c90d841fc22,0x1661c90c581fc24,
      0x1e595208c05c026,0x16609d0d8421842,0x16609d0c5821844,0x1e595208c066046,0x1660850dd821860,0x1e594e090066062,0x1e594e081066064,
      0x1a5e1148c06b066,0x164a11d8c061881,0x164a11c4c1a1888,0x1e55a10c8426089,0x164a105cc1a1890,0x1e55a0d08426091,0x1e55a0c08526098,
      0x1a61d50c842b099,0x261d950c842b4c0,0x1a61d50c8428d01,0x1a5e1148c068d02,0x1a5e11480c68d04,0x1a15e50c8407d06,0x1a61d50084e8d08,
      0x1a1d5248c047d09,0x1a61d41084e8d10,0x1a1d50a4c047d11,0x1a1d5084c247d18,0x964610dd818d19,0x1a5e01490c68d20,0x1a15c90e4407d22,
      0x1a15c90c6407d24,0x946521cc198d26],
    [
      0x1e61950c842a019,0x1e5a1148c06a026,0x1e592148c06a046,0x1e590d4a006a062,0x1e590d48206a064,0x261d950c842b866,0x1e51960c842a089,
      0x1e5194e0842a091,0x1e5194c0862a098,0x2619d148c06b899,0x1661d90c8422906,0x165e1188c062909,0x165e1098c062911,0x165e1084c1a2918,
      0x1a61d490c69519,0x1661c90d8422922,0x1661c90c5822924,0x1a255d084e9526,0x16609d0d8422942,0x16609d0c5822944,0x1a165d084e9546,
      0x1660850dd822960,0x1a149d244e9562,0x1a149d064e9564,0x164a11d8c062981,0x164a11c4c1a2988,0x1961e490c69589,0x164a105cc1a2990,
      0x1961ca50c69591,0x1961c850e69598],
    [
      0x1661d90c8422006,0x165e1188c062409,0x165e1098c062411,0x165e1084c1a2c18,0x21a5d50c8428419,0x1661c90d8422022,0x1661c90c5822024,
      0x21a5d50c8428826,0x16609d0d8422042,0x16609d0c5822044,0x21a55d0c8428846,0x1660850dd822060,0x21a5490dc428862,0x21a5490c5c28864,
      0x261d950c842bc66,0x164a11d8c062481,0x164a11c4c1a2c88,0x2191d64c8428489,0x164a105cc1a2c90,0x2191d4e48428491,0x219e550c8429898,
      0x261d950c842c099,0x261d950c842c502,0x261d950c482c504,0xda61d508411506,0x261d950c842c908,0x261d94d0842c910,0x161e5084c1a0518,
      0x261d850d482c520,0xda60951c411522,0xda609505c11524,0x96251d8c058926,0x261c590d482c540,0xda4a151c411542,0xda4a1505c11544,
      0x96125d8c058946,0xda485521c11560,0x9610dda4058962,0x9610dd82458964,0x260d95d0842c980,0x160a51c4c1a0588,0x160a505cc1a0590,
      0x1e5194c0862b198],
    [
      0x225d950c842b800,0x225d950c842bc01,0x2259d148c06c002,0x2259d1480c6c004,0x1661d90c8423006,0x225d950084ebc08,0x165e1188c063809,
      0x225d941084ebc10,0x165e1098c063811,0x165e1084c1a3818,0x1e61950c842a419,0x2259c1490c6c020,0x1661c90d8423022,0x1661c90c5823024,
      0x1e5a1148c06ac26,0x22581d490c6c040,0x16609d0d8423042,0x16609d0c5823044,0x1e592148c06ac46,0x1660850dd823060,0x1e590d4a006ac62,
      0x1e590d48206ac64,0x261d950c842cc66,0x224195d084ebc80,0x164a11d8c063881,0x164a11c4c1a3888,0x1e51960c842a489,0x164a105cc1a3890,
      0x1e5194e0842a491,0x1e5194c0862a498,0x261d950c842d099,0x202595d084ebd00,0x14a611d8c063901,0x14a611c4c1a3908,0x1d25960c842a509,
      0x14a6105cc1a3910,0x1d2594e0842a511,0x1d2594c0862a518,0x25e1950c842d119,0x1486125cc1a3980,0x1d0d9660842a581,0x1d0d9640862a588,
      0x25d1960c842d189,0x1d0d9424862a590,0x25d194e0842d191,0x25d194c0862d198,0x261d950c842d599]]
  | 10 => #[
    [
      0x54c3b2a190800039,0x54c3ab2190800059,0x54c3b2a190800469,0x54c3b29a10800471,0x54c3b29810a00478,0x54c3b2a190800986,0x54c3b2a190800de0,
      0x544bb2a190800a86,0x544bb2a190800ee0,0x543cb2a190800b06,0x543cb2a190800f60,0x54c3b2a190801382,0x54c3b2a189001384,0x54c3b2a1908017a0,
      0x54c3ab21908017c0],
    [
      0x54c3b2a190801839,0x54c3b2a190801c59,0x54c3b2a190802069,0x54c3b2a190802471,0x54c3b2a010982478,0x54c3b2a190802986,0x54c3b2a190802de0,
      0x54c3b2a190803286,0x54bc32a190803306,0x54c3b2a190803782,0x54c3b2a189003784,0x54c3b2a190803bc0],
    [
      0x4d43b2a190800019,0x4d43b2a190801829,0x4d43b29a10801831,0x4d43b29810a01838,0x4d43ab2190801c49,0x4d43ab1a10801c51,0x4d43ab1810a01c58,
      0x54c3b2a190803c61,0x54c3b2a010983c68,0x54c3b28210983c70,0x54c3b2a190804086,0x54c3b2a1908044e0,0x54bc32a190804106,0x54bc32a190804560,
      0x54c3b2a190804982,0x54c3b2a189004984,0x54c3b2a190804da0,0x54c3b2a1908051c0,0x54c3b2a190805606,0x54c3b2a190805a82,0x54c3b2a189005a84,
      0x54c3b2a190805ec0,0x54bc32a190805b02,0x54bc32a189005b04,0x54bc32a190805f40,0x54c3b2a190806380],
    [
      0x4d43b2a190803c39,0x4d43ab2190803c59,0x54c3b2a190806469,0x54c3b29a10806471,0x54c3b2a190806878,0x54c3b2a190806d86,0x54c3b2a1908071e0,
      0x54c3b2a190807686,0x54bc32a190807706,0x54c3b2a190807b82,0x54c3b2a189007b84],
    [
      0x4d43b2a190800419,0x4d43b2a190802029,0x4d43b29a10802431,0x4d43b29810a02438,0x4d43ab2190802049,0x4d43ab1a10802451,0x4d43ab1810a02458,
      0x4d43b2a190806461,0x4d43b2a010986468,0x4d43b28210986870,0x4a32c3d118082086,0x54c3b2a190807ce0,0x4a2b43d118082106,0x54bc32a190807d60,
      0x4a32c3d118086582,0x4a32c3d101886584,0x5232c3c918087da0,0x5232bc4918087dc0,0x4a32c3d118080606,0x49b2c3d120082682,0x49b2c3d102082684,
      0x49ab43d120082702,0x49ab43d102082704,0x4832c3d121886b80],
    [
      0x4d43b2a190804039,0x4d43ab2190804059,0x24b2c3d118082069,0x24b2c39518082071,0x24b2c39098502078,0x54c3b2a190808186,0x54c3b2a1908085e0,
      0x454bb2a190800a19,0x4d43b2a190803229,0x4d43b29a10803231,0x4d43b29810a03238,0x4d43ab2190803249,0x4d43ab1a10803251,0x4d43ab1810a03258,
      0x4d43b2a190807661,0x4d43b2a010987668,0x4d43b28210987670,0x54c3b2a190808b60],
    [
      0x4d43b2a190804439,0x4d43ab2190804459,0x4d43b2a190807c69,0x4d43b29a10807c71,0x4d43b29810a07c78,0x54c3b2a190808d86,0x54c3b2a1908091e0,
      0x454bb2a190800e19,0x4d3c32a190808b06],
    [
      0x4d43b2a190804839,0x4d43ab2190804859,0x24b2c3d118086469,0x24b2c39518086471,0x24b2c39098506478,0x54c3b2a190809586,0x54c3b2a1908099e0,
      0x4d43b2a190801219,0x4d43b2a190803629,0x4d43b29a10803631,0x4d43b29810a03638,0x4d43ab2190803649,0x4d43ab1a10803651,0x4d43ab1810a03658,
      0x4d43b2a190807a61,0x4d43b2a010987a68,0x4d43b28210987a70],
    [
      0x4d43b2a190800819,0x4d43b2a190802829,0x4d43b29a10802831,0x4d43b29810a02838,0x4d43ab2190802849,0x4d43ab1a10802851,0x4d43ab1810a02858,
      0x4d43b2a190806c61,0x4d43b2a010986c68,0x4d43b28210986c70,0x4d43b2a190808086,0x4d43b2a190808ce0,0x4d3c32a190808106,0x4d3c32a190808d60,
      0x4d43b2a190809582,0x4d43b2a189009584,0x54c3b2a190809da0,0x54c3ab2190809dc0,0x4a43b2d190800a09,0x4a43b29d10800a11,0x4a43b29810d00a18,
      0x49c3b2d210802a21,0x49c3b2d010a02a28,0x49c3b28510a02a30,0x49c3ab5210802a41,0x49c3ab5010a02a48,0x49c3ab0510a02a50,0x4843b2d210986e60],
    [
      0x4d43b2a190804c39,0x4d43ab2190805059,0x2532c3c918087c69,0x2532c39498087c71,0x2532c39098487c78,0x4d43b2a190809d86,0x54c3b2a19080a1e0,
      0x4d43b2a190801619,0x4d43ab2190803a49,0x4d43ab1a10803a51,0x4d43ab1810a03a58],
    [
      0x4d43b2a190800c19,0x4d43b2a190802c29,0x4d43b29a10802c31,0x4d43b29810a02c38,0x4d43ab2190802c49,0x4d43ab1a10802c51,0x4d43ab1810a02c58,
      0x4d43b2a190807061,0x4d43b2a010987068,0x4d43b28210987070,0x4d43b2a190808486,0x4d43b2a1908090e0,0x4d3c32a190808506,0x4d3c32a190809160,
      0x4d43b2a190809982,0x4d43b2a189009984,0x4d43b2a19080a1a0,0x4d43ab219080a1c0,0x54c3b2a19080a606,0x54c3b2a19080aa09,0x54c3b29a1080aa11,
      0x54c3b29810a0aa18],
    [
      0x54c3b2a19080ac39,0x54c3b2a19080b059,0x54bc32299080b069,0x53cc321a9080b071,0x54c3b2a19080b478,0x54c3b2a19080b986,0x544bb29a1080ba86,
      0x543cb1aa1080bb06,0x54c3b2a19080bf82,0x54c3b2a18900bf84,0x54c3b2a19080c3c0],
    [
      0x454bb2a190801819,0x453cb22990801829,0x4d43b2a19080ac31,0x4d43b2a01098ac38,0x54c3b2a19080c449,0x54c3b2a19080c851,0x54c3b2a01098c858,
      0x54bc32299080c861,0x54bc32281098c868,0x54c3b2a19080cc70,0x2bc4b25190803086,0x54c3b2a19080d0e0,0x2bcc352190803106,0x54bc32299080d150,
      0x54c3b2a19080d582,0x54c3b2a18900d584,0x54c3b2a19080d9c0,0x54c3b2a19080de06,0x54c3b2a19080e282,0x54c3b2a18900e284,0x54c3b2a19080e6c0,
      0x54bc32299080e302,0x54bc32298900e304,0x54bc32299080e740,0x54c3b2a19080eb80],
    [
      0x4d43b2a19080c439,0x4c53ab219080c459,0x4c3d2a319080c469,0x54c3b2a19080ec71,0x54c3b2a01098ec78,0x4b2a54391808c586,0x4ab245391808c686,
      0x4aa343d11808c706,0x532a4c391808ef82,0x532a4c390188ef84],
    [
      0x4d43b2a19080c839,0x4c53ab1a1080c859,0x54c3b2a19080f069,0x544bab1a1080f071,0x54c3b2a19080f478,0x54c3b2a19080f986,0x544bab1a1080fa86,
      0x54c3b2a19080ff06,0x54c3b2a190810382,0x54c3b2a189010384],
    [
      0x454bb2a190801c19,0x453cb22990802029,0x4d43b2a19080b031,0x4d43b2a01098b038,0x44d3ab219080c449,0x44d3ab1a1080c851,0x44d3ab1810a0c858,
      0x4d3c32299080f061,0x4d3c32281098f068,0x54c3b2a190810470,0x4232bd491808c486,0x54c3b2a1908108e0,0x42a34bd118082106,0x54c3b2a190810d50,
      0x4aa343d11808f182,0x4aa343d10188f184,0x522b3c49180909c0,0x422b3cd118081e06,0x41b2bd492008ca82,0x41b2bd490208ca84,0x522b3c4918090ea0,
      0x4a2b3c511808b302,0x4a2b3c510188b304,0x522b3c4918090780],
    [
      0x4d43b2a19080cc39,0x4d43b2a190810459,0x4d3c322990810469,0x54c3b2a190811071,0x54c3b2a010991078,0x54c3b2a190811586,0x54c3b2a190811a86,
      0x54bc322990811b06,0x54c3b2a190811f82,0x54c3b2a189011f84],
    [
      0x454bb2a190802419,0x453cb22990802429,0x3d4c321a9080b031,0x4d43b2a01098b438,0x4d43b2a19080ec49,0x454bab1a1080f051,0x4d43b2a01098f458,
      0x453ca9b21080f061,0x4d3c32281098f468,0x4d43b2a190811070,0x2cbc32519080fc86,0x54c3b2a1908120e0,0x2cc3b5219080fd06,0x54bc322990812150,
      0x54c3b2a190812582,0x54c3b2a189012584,0x54c3b2a1908129c0,0x54c3b2a190812e06,0x54c3b2a190813282,0x54c3b2a189013284,0x54bc322990813302,
      0x54bc322989013304,0x54c3b2a190813780],
    [
      0x3ac4b25190803039,0x2432bd491808c459,0x2c324d3918082069,0x4abc32519080fc71,0x4abc32501098fc78,0x54c3b2a190813986,0x454bb2a190802a19,
      0x3d44b22990803229,0x454bb29a1080ba31,0x454bb29810a0ba38,0x2cb245391808c649,0x454bab1a1080fa51,0x454bab1810a0fa58,0x4d3c32299080fe61,
      0x4d3c32281098fe68,0x4d43b2a190811a70,0x54c3b2a190813f50],
    [
      0x4d43b2a19080d039,0x4d43b2a190810859,0x4d3c322990810c69,0x4d43b2a190812071,0x4d43b2a010992078,0x54c3b2a190814186,0x454bb2a190802e19,
      0x4d3c322990813f06],
    [
      0x4d43b2a19080d439,0x2ca343d11808f059,0x2cb245391808f069,0x4d43b2a190812471,0x4d43b2a010992478,0x54c3b2a190814586,0x454bb2a190803619,
      0x453cb22990803629,0x4d43b2a19080be31,0x4d43b2a01098be38,0x352a4c391808ee49,0x4d43b2a190810251,0x4d43b2a010990258,0x4d3c322990810261,
      0x4d3c322810990268,0x4d43b2a190811e70],
    [
      0x454bb2a190803019,0x453cb22990803029,0x4d43b2a19080b831,0x4d43b2a01098b838,0x34aa54391808c449,0x4d43b2a19080f851,0x4d43b2a01098f858,
      0x4d3c32299080f861,0x4d3c32281098f868,0x4d43b2a190811470,0x4d43b2a190813886,0x4d43b2a1908140e0,0x4d3c322990813906,0x4d3c322990814150,
      0x4d43b2a190814582,0x4d43b2a189014584,0x54c3b2a1908149c0,0x423cb52990804209,0x41cbb2a510803211,0x41cbb2a010d03218,0x41bcb22d10803221,
      0x41bcb22810d03228,0x4843b2a51098ba30,0x312a543c9808c641,0x312a54389848c648,0x4843b2a51098fa50,0x483c322d1098fa60],
    [
      0x4d43b2a19080d839,0x252b3c4918090859,0x2532bcc118090869,0x4d43b2a190812871,0x4d43b2a010992878,0x4d43b2a190814986,0x454bb2a190803a19,
      0x453cb22990803a29,0x4d43b2a19080c231,0x4d43b2a01098c238],
    [
      0x44d3b2a190803c19,0x3cd432299080c829,0x3cd4321a9080c831,0x44d3b29810a0cc38,0x3d4c23299080f049,0x3d4c231a9080f051,0x44d3ab1810a10458,
      0x453ca1b290806461,0x453c983290a11068,0x453c982b10a11070,0x2bcc32519080f886,0x54c3b2a190814ce0,0x33cc2d2190807506,0x54c3b2a190815118,
      0x54c3b2a190815582,0x54c3b2a189015584,0x54c3b2a190815a06,0x54c3b2a190815e82,0x54c3b2a189015e84,0x54c3b2a1908162c0,0x54c3b2a190816702,
      0x54c3b2a189016704,0x54c3b2a190816b80],
    [
      0x454bb2a190806819,0x3d4c32299080f429,0x3d4c321a9080f431,0x3cd4321810a90438,0x3d4c23299080f449,0x3d4c231a9080f451,0x3cd4231810a90458,
      0x453ca1b290806861,0x3cc5183210a90468,0x3cc5182310a90470,0x33c4985210a91886,0x322d10c3984838e0,0x33cc521810a91906,0x3252c39098483918,
      0x54c3b2a190816d82,0x54c3b2a189016d84,0x54c3b2a190817206,0x54c3b2a190817682,0x54c3b2a189017684,0x54bc21b290817702,0x54bc21b289017704,
      0x54c3b2a190817b80],
    [
      0x3acc32519080f839,0x3acc23519080f859,0x3b44a1ad10807469,0x3b44a1d290807471,0x3b44985210a91878,0x54c3b2a190817d86,0x454bb2a190806e19,
      0x3d4c32299080fa29,0x3d4c321a9080fa31,0x454bb29810a11638,0x3d4c23299080fa49,0x3d4c231a9080fa51,0x454bab1810a11658,0x3d44a1b290807661,
      0x3d44983210a91a68,0x3d44982310a91a70,0x4253b29810c88b18],
    [
      0x4d43b2a190814c39,0x4d43ab2190814c59,0x4d3c21b290815069,0x4d3c21ab10815071,0x232d10c398483878,0x54c3b2a190818186,0x454bb2a190807219,
      0x243d183290c88b06,0x54c3b2a190818718],
    [
      0x4d43b2a190815439,0x4d43ab2190815459,0x4d3c21b290815469,0x4d3c21ab10815471,0x4d43b2a190816c78,0x54c3b2a190818986,0x454bb2a190807a19,
      0x3d4c322990810229,0x3d4c321a90810231,0x454bb29810a11e38,0x3d4c232990810249,0x3d4c231a90810251,0x454bab1810a11e58,0x453ca1b290807a61,
      0x453c983290a11e68,0x453c982b10a11e70],
    [
      0x454bb2a190807419,0x3d4c32299080fc29,0x3d4c321a9080fc31,0x454bb29810a11838,0x3d4c23299080fc49,0x3d4c231a9080fc51,0x454bab1810a11858,
      0x453ca1b290807461,0x453c983290a11868,0x453c982b10a11870,0x4d43b2a190817c86,0x4d43b2a1908180e0,0x4d3c21b290817d06,0x4d3c21b290818118,
      0x4d43b2a190818982,0x4d43b2a189018984,0x3122c3cd18082209,0x3122c3d498082211,0x404bb2a190d07618,0x312a4d4398082221,0x384c322990d0fe28,
      0x384c321a90d0fe30,0x312a54c398082241,0x384c232990d0fe48,0x384c231a90d0fe50,0x403ca1b290d07660],
    [
      0x44a3b2d190813839,0x44a3ab5190813859,0x44a3b29d10817c69,0x44a3b2d190817c71,0x44a3b2d010997c78,0x44d3b2a190808119,0x44d3b2a190813929,
      0x44d3b29a10813931,0x44d3b29810a13938,0x44d3ab2190813949,0x44d3ab1a10813951,0x44d3ab1810a13958,0x44d3b2a190817d61,0x44d3b2a010997d68,
      0x44d3b28210997d70,0x454bb2a190808219,0x454bb2a190813a29,0x454bb29a10813a31,0x454bb29810a13a38,0x454bab2190813a49,0x454bab1a10813a51,
      0x454bab1810a13a58,0x454bb2a190817e61,0x454bb2a010997e68,0x454bb28210997e70,0x4523b2c990808309,0x4523b29c90808311,0x4523b29810c88318,
      0x451bb2ca10813b21,0x451bb2c810a13b28,0x451bb28490a13b30,0x451bab4a10813b41,0x451bab4810a13b48,0x451bab0490a13b50,0x4503b2ca10997f60],
    [
      0x44a3b2d190814039,0x44a3ab5190814059,0x44a3b29d10818069,0x44a3b2d190818071,0x44a3b2d010998078,0x44d3b2a190808d19,0x44d3b2a190814129,
      0x44d3b29a10814131,0x44d3b29810a14138,0x44d3ab2190814149,0x44d3ab1a10814151,0x44d3ab1810a14158,0x44d3b2a190818161,0x44d3b2a010998168,
      0x44d3b28210998170,0x454bb2a190808619,0x4523b2c990808709,0x4523b29c90808711,0x4523b29810c88718],
    [
      0x44d3b2a190804419,0x44d3b2a19080d029,0x44d3b29a1080d031,0x44d3b29810a0d038,0x44d3ab2190810849,0x44d3ab1a10810851,0x44d3ab1810a10858,
      0x44d3b2a190814c61,0x44d3b2a010994c68,0x44d3b28210994c70,0x244bb2d190814086,0x54c3b2a190818ce0,0x33d42ca190808906,0x54c3b2a190819109,
      0x54c3b29a10819111,0x54c3b29810a19118,0x54c3b2a190819606,0x54c3b2a190819a82,0x54c3b2a189019a84,0x54c3b2a190819ec0,0x54c3b2a19081a302,
      0x54c3b2a18901a304],
    [
      0x44d3b2a190807c19,0x3cd4322990810c29,0x44d3b29a10812031,0x44d3b29810a12038,0x3cd4232990810c49,0x44d3ab1a10812051,0x44d3ab1810a12058,
      0x3cd421b290815061,0x3cd421b010a95068,0x2a3510cc18383870,0x244bb29d10818086,0x322c90d41838a8e0,0x33d44a2990813d06,0x3252c3c918082d09,
      0x54c3b2a19081a511,0x54c3b2a01099a518,0x54c3b2a19081aa06,0x54c3b2a19081ae82,0x54c3b2a18901ae84,0x54c3b2a19081b302,0x54c3b2a18901b304,
      0x54c3b2a19081b710],
    [
      0x4d43b2a190818c39,0x4d43ab2190818c59,0x232c90d41838a869,0x232c90c51838a871,0x232c90c39850a878,0x44d3b2a190809119,0x454bb2a190809219,
      0x243c985310a8a706,0x54c3b2a19081bb09,0x54c3b29a1081bb11,0x54c3b29810a1bb18],
    [
      0x3b542ca190808839,0x3b544aa190808859,0x3b544a2990813c69,0x3b544a1a90813c71,0x3b544a1810a93c78,0x454bb2a19080a519,0x3cd432a190808a19,
      0x3cd4322990813e29,0x3cd4321a90813e31,0x3cd4321810a93e38,0x3cd4232990813e49,0x3cd4231a90813e51,0x3cd4231810a93e58,0x3a45183290c88a61,
      0x3a45183490a88a68,0x3a45184b10a88a70,0x423c985310a8a6e0],
    [
      0x4d43b2a190819039,0x4d43ab2190819059,0x2352c3c918082c69,0x4d43b29a1081a471,0x4d43b29810a1a478,0x454bb2a19080a919,0x454bb28210998670,
      0x2453b2c990808686,0x4d43b2a19081bae0],
    [
      0x54c3b2a19081bc39,0x2c3d4b21908018c6,0x2c53cb2190801946,0x54c3b2a19081c186,0x54c3b2a19081c5c2,0x54c3b2a18901c5c4,0x3d1824493289a9e0,
      0x2d43cb2190801a46,0x544bb2a19081c286,0x544bb2a19081c6c2,0x544bb2a18901c6c4,0x39d024493289aae0,0x543cb2a19081c306,0x543cb2a19081c742,
      0x543cb2a18901c744,0x398524493289ab60,0x54c3b2a19081cb82,0x54c3b2a18901cb84,0x54c3b2a19081cfa0,0x54c3b2a19081d3c0],
    [
      0x54c3b2a19081d439,0x2d3cc3219080c8c6,0x2d4bc3219080c946,0x54c3b2a19081d986,0x3b21d414a8095dc2,0x3b21d41482895dc4,0x3d1824493289b1e0,
      0x2d43cb2190802646,0x54c3b2a19081de86,0x39b25414a80932c2,0x39b25414828932c4,0x54bc32a19081df06,0x39a35414a8093342,0x39a3541482893344,
      0x54c3b2a19081e382,0x54c3b2a18901e384,0x3821d414b28977c0],
    [
      0x4d43b2a19081bc19,0x2d4a343918093829,0x4d43b2a19081d431,0x4d43b2a01099d438,0x2d43cb2190801c46,0x54c3b2a19081e470,0x4252b3c91808dc86,
      0x4252b3c9180958c2,0x4252b3c9018958c4,0x4252b3c9180994e0,0x422d33c91808dd06,0x422d33c918095942,0x422d33c901895944,0x422d33c918099560,
      0x54c3b2a19081e982,0x54c3b2a18901e984,0x2c90b521c381cda0,0x54c3b2a19081edc0,0x4252b3c918085606,0x2943cb21d0801e42,0x2943cb218d001e44,
      0x41d2b3c92008de82,0x41d2b3c90208de84,0x4052b3c921895ac0,0x41ad33c92008df02,0x41ad33c90208df04,0x402d33c921895b40,0x50c3b2a1c901eb80],
    [
      0x4d43b2a19081e439,0x2544bb299080d0c6,0x254c3b299080d146,0x54c3b2a19081f186,0x54c3b2a19081f5c2,0x54c3b2a18901f5c4,0x3d1824493289b5e0,
      0x2c3cd30210995286,0x2c4bd30210995306,0x54c3b2a19081fb82,0x54c3b2a18901fb84],
    [
      0x2452b3c91808dc39,0x2d3cc3219080dcc6,0x22bcc35190803146,0x44d22b391809c186,0x4c522b391809ddc2,0x4c522b390189ddc4,0x43a83549218951e0,
      0x454bb2a19081c219,0x23ad344918083229,0x4d43b2a19081de31,0x4d43b2a01099de38,0x42bcd30210995270,0x42bcd32190819360],
    [
      0x2452b3c918095839,0x2544bb299080e0c6,0x2d4bc3219080d546,0x44d22b391809d986,0x54c3b2a19081fdc2,0x54c3b2a1908201c4,0x3c201d49328921e0,
      0x454bb2a19081c619,0x24ad33c11808fe29,0x1bb25414a8093231,0x1bb25410a8493238],
    [
      0x2452b3c918099439,0x2544bb299080e4c6,0x254c3b299080d946,0x44d22b391809f186,0x54c3b2a1908205c2,0x54c3b2a1890205c4,0x3d1824493289a5e0,
      0x1bd024493289aa19,0x2c4bd32190819306],
    [
      0x4d43b2a19081e839,0x2d3cc3219080e0c6,0x2d4bc3219080e146,0x54c3b2a190820986,0x54c3b2a190820dc2,0x54c3b2a1908211c4,0x43982d4932090de0,
      0x4d43b2a19081ca19,0x2c51b4b92008ba29,0x4d43b2a19081e231,0x4d43b2a01099e238,0x4d43b2a19081fa70],
    [
      0x4d43b2a19081c019,0x2c5234b918082829,0x4d43b2a19081d831,0x4d43b2a01099d838,0x2d43cb2190802846,0x4d43b2a19081f070,0x4c522b391809c086,
      0x4c522b391809d8c2,0x4c522b390189d8c4,0x4c522b391809f0e0,0x4c252b391809c106,0x4c252b391809d942,0x4c252b390189d944,0x4c252b391809f160,
      0x4d43b2a190820982,0x4d43b2a189020984,0x54c3b2a1908215a0,0x54c3b2a1908219c0,0x4a43b2d19081c209,0x4c522b39180a0a11,0x4c522b3898120a18,
      0x4a43b2d19081da21,0x4a43b2d01099da28,0x544a2b39180a1a30,0x544a2b39180a1650,0x4a43b2d19081f260],
    [
      0x4a90b521c381cc39,0x2d3cc3219080e4c6,0x2d4bc3219080e546,0x4d43b2a190821586,0x2b10c521bc80e5c2,0x2b10c521cb80e5c4,0x2b10cd21c3802de0,
      0x4d43b2a19081ce19,0x2d43cb2190802e46],
    [
      0x4d43b2a19081ec39,0x2d3cc3219080e8c6,0x2d4bc3219080e946,0x4d43b2a190821986,0x54c3b2a190821dc2,0x54c3b2a189021dc4,0x3c18254932887de0,
      0x4d43b2a19081d219,0x2cd2343918091a29,0x3a1d414b2897631,0x3a1d410b2c97638],
    [
      0x4d43b2a19081c419,0x3451acb92008f829,0x33a1d414a8095c31,0x33a1d410a8495c38,0x2d43cb2190803446,0x4d43b2a19081f470,0x44d22b391809dc86,
      0x4d43b2a19081fcc2,0x4d43b2a1890200c4,0x4d43b2a1908204e0,0x44a52b391809dd06,0x4d3c32a19081fd42,0x4d3c32a189020144,0x4d3c32a190820560,
      0x4d43b2a190820d82,0x4d43b2a189021184,0x3290c521bc80e5a0,0x4d43b2a190821dc0,0x54c3b2a190822209,0x54c3b2a190822611,0x54c3b2a0109a2618,
      0x54c3b2a190822a21,0x54c3b2a0109a2a28,0x54c3b2a190822e30],
    [
      0x54c3b2a190823039,0x343d4a1a908064c6,0x3453ca9a1080f146,0x44d22b391809fd86,0x4329d493a00925c2,0x4329d493820925c4,0x3543ca9a1080f246,
      0x454a2b391809fe86,0x42b1d493a00926c2,0x42b1d493820926c4,0x54c3b2a190823706,0x3a1b549428095742,0x3a1b549402895744,0x54c3b2a190823b82,
      0x54c3b2a189023b84,0x43285493a1896fc0],
    [
      0x54c3b2a190823c39,0x343d498290a110c6,0x2cd3c3201098f546,0x44d22b3898120186,0x54c3b2a1908241c2,0x54c3b2a1890241c4,0x2d4bc3219080f646,
      0x454a2b39180a0286,0x544bb2a0109a42c2,0x544bb2a0091a42c4,0x54c3b2a190824706,0x54c3b2a190824b42,0x54c3b2a189024b44,0x54c3b2a190824f82,
      0x54c3b2a189024f84,0x54c3b2a1908253c0],
    [
      0x454bb2a19081d419,0x2d4a343918094429,0x4d43b2a190823031,0x4d43b2a190823c38,0x34c3d29a1080c846,0x54c3b2a190825470,0x4252b3c91808e086,
      0x4252b3c918095cc2,0x4252b3c901895cc4,0x4252b3c9180998e0,0x2bcc35219081dd06,0x2c13521cb8822942,0x2c13521c8b822944,0x2c493521b881e182,
      0x2c4935218b81e184,0x54c3b2a1908259c0,0x4252b3c918085a06,0x3143d29a4880ca42,0x3143d29a0c80ca44,0x41d2b3c92008e282,0x41d2b3c90208e284,
      0x4052b3c921895ec0,0x294c3521b881df02,0x294c35218b81df04,0x2893521cc3822b40,0x28c93521c381e380],
    [
      0x4d43b2a190825439,0x2544bb2990814cc6,0x254c3b2990812146,0x44d22b39180a0586,0x54c3b2a190825dc2,0x54c3b2a189025dc4,0x23c4d18310a92286,
      0x23cc518310a94f06,0x533c498290a25f82,0x533c498289225f84],
    [
      0x2452b3c918095c39,0x2544bb2990815cc6,0x2d4bc32190812546,0x2339451ac8815d86,0x2b414d1a388125c2,0x44d22b39018a41c4,0x23b1d414a8095e19,
      0x2cd2343918092629,0x2c31d493a0092631,0x454bb2a0109a4238],
    [
      0x2452b3c918099839,0x2544bb29908160c6,0x254c3b2990812946,0x44d22b391809f586,0x44d22b39180a5dc2,0x44d22b39018a5dc4,0x1bd024493289b219,
      0x344bd29a1081a706],
    [
      0x3acc35219081dc39,0x234bc2d1908074c6,0x2d4bc32190812d46,0x454a2b39180a2186,0x54c3b2a1908261c2,0x54c3b2a1890261c4,0x3d4c32a19081de19,
      0x2452b3c918083629,0x4d43b2a190823631,0x4d43b2a190824638,0x3a4c518310a94e70,0x434bd29a1081a6e0],
    [
      0x4293521cb8822839,0x2544bb29908154c6,0x254c3b2990813146,0x454a2b39180a2986,0x2313ca9d408101c2,0x4b1ad394200a49c4,0x239b5414a8093219,
      0x24d2b3c118090229,0x239b549428095631,0x4d43b2a190824a38],
    [
      0x42c93521b881e039,0x2544bb29908164c6,0x2d4bc32190813146,0x454a2b39180a2586,0x2b494521b88131c2,0x54c3b2a1908265c4,0x454bb2a19081e219,
      0x2cd234391808be29,0x4d43b2a190823a31,0x4d43b2a190824e38,0x353c498290a25e70],
    [
      0x4d43b2a190825839,0x2544bb29908168c6,0x2d4bc32190813546,0x454a2b39180a2d86,0x149a2b3c500a41c2,0x3b185494228a41c4,0x2381d414b2897619,
      0x2cd2343918091e29,0x34285493a1896e31,0x4d43b2a190825238],
    [
      0x339a5414a8093019,0x2cd2343918090029,0x3429d493a0092431,0x4d43b2a190824038,0x2d4bc32190810046,0x4d43b2a190825c70,0x31b94522c8813086,
      0x32c14d1a388124c2,0x4c522b39180a40c4,0x4c522b39180a5ce0,0x4d43b2a190826106,0x3213ca9d40810142,0x349ad394020a4944,0x32c94521b8813182,
      0x4d43b2a189026584,0x491a2b3c500a41c0,0x4c522b39180a6209,0x34aa541398093211,0x4c522b3898126618,0x3121acbc50090221,0x31c93d2840a24a28,
      0x4993b2a540824230],
    [
      0x44d3b2a19081e419,0x2cd2343918094829,0x44d3b2a190825431,0x44d3b2a0109a5438,0x2cd3c32190810c46,0x322cd10c18389870,0x4252b3c91808e486,
      0x4252b3c9180960c2,0x4252b3c9018960c4,0x4252b3c918099ce0,0x34c3d28210995106,0x3254ac3918088509,0x2c493521b881f982,0x2c4935218b81f984,
      0x4252b3c918085e06,0x2953c321c8810e42,0x2953c3218c810e44,0x41d2b3c92008e682,0x41d2b3c90208e684,0x4052b3c9218962c0,0x3143d28248995302,
      0x3143d2820c995304,0x28c93521c381fb80],
    [
      0x232cd10c18389839,0x2544bb2990818cc6,0x1d3cc20310a9a586,0x1bd4c20310a9a686,0x243cd18310a87306,0x34c22d391809bb09,0x54c3b2a190826b82,
      0x54c3b2a189026b84],
    [
      0x2452b3c918099c39,0x2544bb2990819cc6,0x1d3cc20310a9b586,0x1bd024493289b619,0x253c498310a98706,0x34482d3921898709],
    [
      0x42c93521b881f839,0x2544bb299081a0c6,0x1d3cc20310a9ad86,0x454bb2a19081fa19,0x2cd234391808c229,0x3d34498290a25e31,0x3d34498210aa5e38,
      0x4d43b2a190826a70],
    [
      0x54c3b2a190826c39,0x2c3cd21b10803cc6,0x2c4bd21b10803d46,0x54c3b2a190827186,0x54c3b2a1908275c2,0x54c3b2a1890275c4,0x2cc3d21b10803e46,
      0x544bb2a190827286,0x544bb2a1908276c2,0x544bb2a1890276c4,0x543cb2a190827306,0x543cb2a190827742,0x543cb2a189027744,0x54c3b2a190827b82,
      0x54c3b2a189027b84,0x54c3b2a190827f88,0x54c3b2a1908283c0],
    [
      0x54c3b2a190828439,0x343cd18290a104c6,0x344bd18290a10546,0x54c3b2a190828986,0x3b21d10c284969c2,0x3b21d10c02c969c4,0x3543ca1a90806a46,
      0x54c3b2a190828e86,0x41b2d10ba04936c2,0x41b2d10b824936c4,0x54bc32a190828f06,0x41ab510ba0493742,0x41ab510b82493744,0x54c3b2a190829382,
      0x54c3b2a189029384,0x4032d10ba1c97bc0],
    [
      0x3d4c32a190823019,0x3d4c322990823029,0x4d43b2a190826c31,0x4d43b2a190828438,0x34c3d21a90803c46,0x34c3d18290a1e470,0x324d2c39180a0c86,
      0x1c4932a5388274c2,0x1c4932a50b8274c4,0x3254ac39180a0d06,0x1c14b2a538827542,0x1c14b2a50b827544,0x54c3b2a190829582,0x54c3b2a189029584,
      0x54c3b2a190829988,0x1c90b2a5438281c0,0x54c3b2a190829e06,0x3143d21ac8803e42,0x3143d21a8c803e44,0x31cd2c39200a0e82,0x31cd2c39020a0e84,
      0x18c932a5438276c0,0x31d4ac39200a0f02,0x31d4ac39020a0f04,0x1894b2a543827740,0x50c3b2a1c9029780],
    [
      0x234d2c39180a0c39,0x2d3cc21b108158c6,0x22bc4d1b1080f946,0x54c3b2a19082a186,0x1321ac3d480a29c2,0x1321ac3d048a29c4,0x244d2b391809fe19,
      0x244d2bb11809fe29,0x454bb2a190827231,0x4d43b2a190828e38,0x3a44d18310a8d270],
    [
      0x41c932a538827439,0x2d3cc21b108164c6,0x2d4bc21b10815546,0x54c3b2a19082a586,0x2b49421d388155c2,0x54c3b2a19082a9c4,0x1c32d493a0092619,
      0x1c32d14ba0092629,0x454bb2a190827631,0x1c32d10ba0493638],
    [
      0x4d43b2a190829439,0x2d3cc21b10815cc6,0x2d4bc21b10815d46,0x54c3b2a19082ad86,0x14aa1c3b500a75c2,0x13182c3d248a2dc4,0x3d4c32a190823a19,
      0x3d4c322990823a29,0x4d43b2a190827a31,0x4d43b2a190829238,0x3543c98290a1f670],
    [
      0x3d4c32a190823419,0x3d4c322990823429,0x4d43b2a190827031,0x4d43b2a190828838,0x3543ca1a90806c46,0x3543c98290a1f070,0x4d43b2a19082a086,
      0x4d43b2a19082a4c2,0x4d43b2a18902a4c4,0x4d3c32a19082a106,0x4d3c32a19082a542,0x4d3c32a18902a544,0x4d43b2a19082ad82,0x4d43b2a18902ad84,
      0x54c3b2a19082b188,0x54c3b2a19082b5c0,0x3a4c352990823609,0x4ac3b52190827211,0x4ac3b52190828a18,0x4ac3b25190827221,0x4ac3b25190828a28,
      0x54c3b2a19082ba30,0x31c3cd0290a1f250,0x31c3c85290a1f260],
    [
      0x4d43b2a190829839,0x2d3cc21b108160c6,0x2d4bc21b10816146,0x4d43b2a19082b186,0x13182c3cd209f9c2,0x13182c3ca509f9c4,0x4d43b2a190827e31,
      0x3543ca1a90807246,0x2398510c32c9b670],
    [
      0x4990b2a543828039,0x2d3cc21b108168c6,0x2d4bc21b10816946,0x4d43b2a19082b586,0x2b10c21d3c8169c2,0x2b10c21d4b8169c4,0x432d493a1896e19,
      0x432d14ba1896e29,0x4d43b2a190828231,0x432d10ba1c97a38],
    [
      0x33a1d49428095419,0x33a1d14c28095429,0x4d43b2a190827431,0x33a1d10c28496838,0x3543ca1a90807846,0x3543c98290a1f870,0x3121ac3d480a2886,
      0x32c9421d388154c2,0x4d43b2a18902a8c4,0x311a2c3d480a2906,0x3294c21d38815542,0x4d3c32a18902a944,0x492a1c3b500a7582,0x31182c3d4a0a2d84,
      0x31182c3cd209f988,0x3290c21d3c8169c0,0x3121ac3cd0087a09,0x34c3d21a90822a11,0x48aa1c3b5012aa18,0x34c3d1a290822a21,0x48aa1bc35012aa28,
      0x34c3d18290a22e30],
    [
      0x3d4c32a190823c19,0x3d4c322990823c29,0x454bb2a190828431,0x453cb2a0109a8438,0x34c3d18290a0cc46,0x34aa510c18394870,0x324d2c3898121086,
      0x2c315184b8a22cc2,0x2c3151848ba22cc4,0x3254ac39180a1106,0x2c13518238ca2d42,0x2c1351820bca2d44,0x54c3b2a19082bd82,0x54c3b2a18902bd84,
      0x54c3b2a19082c1c0,0x54c3b2a19082c606,0x3143d182c8a0ce42,0x3143d1828ca0ce44,0x31cd2c38a0121282,0x31cd2c3882121284,0x28b15184c3a22ec0,
      0x31d4ac39200a1302,0x31d4ac39020a1304,0x2893518243ca2f40,0x50c3b2a1c902bf80],
    [
      0x234d2c3898121039,0x2544bb28109970c6,0x1b3cc52010a91946,0x54c3b2a19082c986,0x54c3b2a19082cdc2,0x54c3b2a18902cdc4,0x244d2b3898120219,
      0x244d2bb098120229,0x454bb2a190828a31,0x3d44b2a0109a8e38,0x3a44d18290b10a70],
    [
      0x4d43b2a19082bc39,0x353cc21810a974c6,0x354bc21a90817546,0x54c3b2a19082d186,0x4b932a5409acdc2,0x54c3b2a19082d5c4,0x3d4c32a190824e19,
      0x3d4c322990824e29,0x454bb2a190829231,0x453cb2a0109a9238,0x34aa510c18392a70],
    [
      0x3d4c32a190824419,0x3d4c322990824429,0x454bb2a190828c31,0x453cb2a0109a8c38,0x3543c98290a11446,0x34aa510c1838d870,0x4d43b2a19082c886,
      0x34a9d10c203a58c2,0x34a9d10c023a58c4,0x4d3c32a0109ac906,0x349ad10ba0425942,0x349ad10b82425944,0x4d43b2a19082d182,0x4d43b2a18902d184,
      0x3498510c2a3ac1c0,0x3a4c352990824609,0x42cbb52190828e11,0x42bcb520109a8e18,0x42cbb25190828e21,0x42bcb250109a8e28,0x54c3b2a19082da30,
      0x312a548c1838da50,0x312a50cc1838da60],
    [
      0x4d43b2a19082c039,0x2544bb28109978c6,0x254c3b2990817946,0x4b18510c2a3ac186,0x3b18510caa4251c2,0x3b18510ca2c251c4,0x3d4c32a190825219,
      0x3d4c322990825229,0x3402d10ba1c97a31,0x3428510ca1b97a38],
    [
      0x3d4c32a190824819,0x3d4c322990824829,0x341ad10ba0493431,0x3429d10ca0393438,0x3543c98290a11c46,0x34aa510c1838c070,0x4d43b2a19082cc86,
      0x32c1498538a11cc2,0x34a9d10c023a50c4,0x4d3c32a0109acd06,0x3294498238d11d42,0x349ad10b82425144,0x483932a5409acd82,0x4d43b2a18902d584,
      0x3398510caa4251c0,0x54c3b2a19082de09,0x39c932a540824a11,0x3994b2a040d24a18,0x39c9322d40824a21,0x3994b22840d24a28,0x34aa510c18393630],
    [
      0x2534ac39180a2039,0x54c3b2a19082e0c6,0x2544ab39180a2119,0x2544abb1180a2129,0x44d3b2a19082a131,0x44d3b2a19082c938,0x3d24c18310a99570,
      0x2454ab39180a2219,0x2454abb1180a2229,0x454bb2a19082a231,0x454bb2a19082ca38,0x3a54c18310a99670,0x243cad31180a2309,0x452bb4a19082a311,
      0x452bb4a19082cb18,0x452bb2499082a321,0x452bb2499082cb28,0x54c3b2a19082e730,0x3a1cc50310a99750,0x3a1cc05310a99760],
    [
      0x2534ac39180a2839,0x54c3b2a19082e8c6,0x2544ab39180a2919,0x2544abb1180a2929,0x44d3b2a19082a531,0x2b49d10c203a5938,0x3d24c18310a9a170,
      0x3d4c32a190826219,0x3d4c322990826229,0x2131ac3d480a2a31,0x454bb2a19082ce38,0x3d2434a990826309,0x2141ab3d480a2b11,0x452bb4a19082cf18,
      0x2141abb5480a2b21,0x452bb2499082cf28,0x2c4a510b183a5b30],
    [
      0x3ad4c32190812c19,0x3ad4c23190812c29,0x3ad4c21b10815831,0x4254bb2810997038,0x354bc21a90817c46,0x41d4bb2a1081a870,0x4d43b2a19082e086,
      0x4d43b2a19082e8c2,0x4d43b2a18902e8c4,0x422cbd3190812d09,0x3aa4c51b10815911,0x4234bd2810997118,0x3aa4c1d310815921,0x4234bad010997128,
      0x2c4a510b1839ed30,0x41b4bd2a1081a950,0x41b4bad21081a960,0x314a2c3d18080609,0x31422bd498081e11,0x4054bb2990a12e18,0x31422d3c98081e21,
      0x4054bab190a12e28,0x3854c21b10a95a30,0x31522c3c98081f01,0x402cbd3190a12f08,0x3824c51b10a95b10,0x3824c1d310a95b20],
    [
      0x24b52c39180a1c39,0x42ca510b1839ecc6,0x24c52b39180a1d19,0x24c52bb1180a1d29,0x454bb2a19082b931,0x454bb2a19082d938,0x3c24d18310a84570,
      0x2c53c98310a11646,0x4d43b2a19082e686,0x42ca510b183a5ac2,0x42ca510b01ba5ac4],
    [
      0x4498b2a53902a839,0x54c3b2a19082ecc6,0x2b49d394020a4919,0x2b49d13c020a4929,0x44d3b2a18902a931,0x2b49d10c023a5138,0x2cb1d394200a4a19,
      0x2cb1d13c200a4a29,0x454bb2a19082aa31,0x2cb1d10c203a5238,0x2c3ca531180adf09,0x2cc25393180a4b11,0x54c3b2a19082f318,0x2cc2513b180a4b21,
      0x54c3b2299082f328,0x2cc2510b183a5330],
    [
      0x4254bb2990813019,0x4254bab190813029,0x3ad4c21b10816431,0x4254bb2810997438,0x254c3b2990818846,0x41d4bb2a1081ac70,0x454bb2a19082e886,
      0x3529421cb88188c2,0x4d43b2a19082ecc4,0x32543ca990826109,0x42193b2d48813111,0x32d3c48190a2cd18,0x42193ab548813121,0x32d3c04990a2cd28,
      0x42013b2d48997530,0x3149ac3d20082609,0x314a2bd41808b211,0x4054bb2990a13218,0x314a2d3c1808b221,0x4054bab190a13228,0x3854c21b10a96630,
      0x31522c3c98082701,0x30543ca990a26308,0x40193b2d48a13310,0x40193ab548a13320],
    [
      0x234d2c3918087839,0x23543ca9908260c6,0x24c52b39180a6119,0x24c52bb1180a6129,0x2311ac3cd0087931,0x454bb2a19082dd38,0x2454bb2990807a46,
      0x31bd04c12a0a6a70,0x23d434a990826286,0x24193b2d48807ac2,0x42bca531180adec4],
    [
      0x2cb51c38a012a839,0x2b53c48190a2ccc6,0x24c52b3898126519,0x131cbad040a24929,0x2c8a1c3b5012a931,0x139cb2a040d24938,0x1c54bb2810a11e46,
      0x2c53b4a19082ce86,0x1c013b2d48a11ec2,0x4d43b2a19082f2c4],
    [
      0x234d2c391808a039,0x24c3d18310a89186,0x1a5384c13289b989,0x244d3b2990809246,0x1d20390cb2c1ba70,0x43d4a1b10a98706],
    [
      0x234c2d391809b819,0x234c2bd11809b829,0x24b2c10d1839b831,0x24b2c10b9851b838,0x254c3b299081b846,0x2518390cb2c1b870,0x24d3c18310a9b886,
      0x21d384c13289b889,0x24bd418310a9b906,0x21bd04c13289b909,0x2190832d4c39b981,0x2310a984d3c1b982,0x2310a984bd41b984,0x2190832bcc51b988,
      0x23cc53299081ba06,0x2398510cb2c1ba30,0x21328cc1d381ba42,0x21328cc1bd01ba44,0x21180d3b4c29ba50,0x21180bd34c29ba60],
    [
      0x54c3b2a19082f419,0x1cc2a339500ae029,0x1cc2a313d00ae031,0x1cc2a310d03ae038,0x2cc3d32190800046,0x2cc53b2190800086,0x54c3b2a19082f8c2,
      0x54c3b2a18902f8c4,0x54c3b2a19082fce0,0x2cd43b2190800106,0x54bc32a19082f942,0x54bc32a18902f944,0x54bc32a19082fd60,0x54bb42a19082f982,
      0x54bb42a18902f984,0x54bb42a19082fda0,0x54c3b2a1908301c0,0x2d4c3b2190800206,0x53cc32a19082fa42,0x53cc32a18902fa44,0x53cc32a19082fe60,
      0x53cb42a19082fa82,0x53cb42a18902fa84,0x53cb42a19082fea0,0x544bb2a1908302c0,0x53b4c2a19082fb02,0x53b4c2a18902fb04,0x53b4c2a19082ff20,
      0x543cb2a190830340,0x543b4aa190830380],
    [
      0x354c3aa190800006,0x354c3aa19081bc09,0x354c3a9a1081bc11,0x354c3a9810a1bc18,0x354c39aa10826c21,0x354c39a810a26c28,0x354c398290a26c30,
      0x2bcc1521b082f842,0x2bcc15218b02f844,0x54c3b2a190830460,0x2bc94521b082f882,0x2bc945218b02f884,0x54c33aa1908304a0,0x2c490d21bb0300c0,
      0x2b94c521b082f902,0x2b94c5218b02f904,0x54b43aa190830520,0x2c148d21bb030140,0x2c10cd21bb030180,0x314c3aa1d0800202,0x314c3aa18d000204,
      0x28cc1521bb02fa40,0x28c94521bb02fa80,0x2894c521bb02fb00],
    [
      0x3acc1521b082f839,0x54c3b2a1908308c6,0x54bc32a190830946,0x54c3b2a190830d86,0x52c394a1b0830dc2,0x54c3b2a1908311c4,0x54c3b2a1908315e0,
      0x3d4c32a19082fa19,0x1c532bc920092e29,0x1c532b94a0092e31,0x1c532b90a0492e38,0x52c394a1b0831784,0x54c3b2a190831ba0],
    [
      0x4d43b2a190830439,0x54c3b2a190831cc6,0x54bc32a190831d46,0x54c3b2a190832186,0x54c3b2a1908325c2,0x54c3b2a1890325c4,0x54c3b2a1908329e0,
      0x3d4c32a19082fe19,0x2d44bb2190804686,0x2d4c3b2190804706,0x54c3b2a190832f82,0x54c3b2a189032f84],
    [
      0x42c90d21bb030039,0x54c3b2a1908330c6,0x54c3b2a190833546,0x54c33aa190833586,0x52c10ca1bb0335c2,0x52c10ca1b38335c4,0x2b490d21c3804de0,
      0x454bb2a190830219,0x4532bc921897229,0x4532b94a1897231,0x4532b90a1c97238,0x2d4c3b2190804f06],
    [
      0x4d43b2a19082f819,0x33d21c4928095829,0x33d21c14a8095831,0x33d21c10a8495838,0x2d43cb2190805846,0x2d44bb2190805886,0x43d2a349180a9cc2,
      0x43d2a349180ac4c4,0x32c10d21bc805ce0,0x2d4c3b2190804906,0x54c3b2a190833942,0x54c3b2a190833d44,0x54c3b2a190834160,0x54c33aa190833982,
      0x54c33aa190833d84,0x54c33aa1908341a0,0x54c3b2a1908345c0,0x354c3aa19081c609,0x354c3a9a1081c611,0x354c3a9810a1c618,0x354c39aa10827621,
      0x354c39a810a27628,0x354c398290a27630,0x2d143ca18b031704,0x4d343aa190832f20],
    [
      0x354c3aa190800806,0x354c3aa19081c009,0x354c3a9a1081c011,0x354c3a9810a1c018,0x354c39aa10827021,0x354c39a810a27028,0x354c398290a27030,
      0x4d43b2a190830842,0x4d43b2a189030844,0x4d43b2a190831c60,0x4d433aa190830882,0x4d433aa189030884,0x4d433aa190831ca0,0x4d43b2a1908330c0,
      0x4d343aa190830d02,0x4d343aa189030d04,0x4d343aa190832120,0x4d3c32a190833540,0x4d3b42a190833580,0x294d2343980a0a01,0x294d2340983a0a08,
      0x294d230c183a0a10,0x305439ca90a2ba20,0x54c3b2a190834b00],
    [
      0x4d43b2a19082fc19,0x24532bc91809a829,0x24532b949809a831,0x24532b909849a838,0x2d43cb2190805c46,0x2d44bb2190805c86,0x2b410d21bc805cc2,
      0x2b410d21cb805cc4,0x32c90d21c3800ce0,0x2d4c3b2190805106,0x4d3c32a190834142,0x4d3c32a189034144,0x4ab10d21c3831960,0x4d3b42a190834182,
      0x4d3b42a189034184,0x4ab09521c38319a0,0x2b490d21c38051c0,0x354c3aa190800e06,0x23d184493289aa09,0x23d18414b289aa11,0x23d18410b2c9aa18,
      0x4d343aa190831b02,0x4d343aa189031b04],
    [
      0x4d43b2a190830019,0x32c90d21c381ec29,0x32c90d1a4381ec31,0x32c90d1843a1ec38,0x2d43cb2190806046,0x2d44bb2190806086,0x4d43b2a1908344c2,
      0x4d43b2a1890344c4,0x32c90d21c38050e0,0x2d4c3b2190806106,0x4d3c32a190834542,0x4d3c32a189034544,0x32948d21c3805160,0x4d3b42a190834582,
      0x4d3b42a189034584,0x3290cd21c38051a0,0x54c3b2a190834dc0,0x2d4c3b2190801606,0x354c3aa19081d209,0x354c3a9a1081d211,0x354c3a9810a1d218,
      0x354c39aa10828221,0x354c39a810a28228,0x354c398290a28230],
    [
      0x354c3aa190801006,0x354c3aa19081c809,0x354c3a9a1081c811,0x354c3a9810a1c818,0x354c39aa10827821,0x354c39a810a27828,0x354c398290a27830,
      0x2d4394a1b0830c42,0x4d43b2a189031044,0x4d43b2a190832460,0x2d413ca1b0830c82,0x4d433aa189031084,0x4d433aa1908324a0,0x2d410ca1bb0334c0,
      0x2d143ca1b0830d02,0x4d343aa189031104,0x4d343aa190832520,0x2d140ca1bb033540,0x2d10c4a1bb033580,0x54c3b2a190835201,0x54c3b2a190835604,
      0x54c3b2a0109b5208,0x54c3b282109b5210,0x54c3b2a190835a20],
    [
      0x354c3aa190801406,0x354c3aa19081cc09,0x354c3a9a1081cc11,0x354c3a9810a1cc18,0x354c39aa10827c21,0x354c39a810a27c28,0x354c398290a27c30,
      0x4d43b2a190831442,0x4d43b2a189031444,0x4d43b2a190832860,0x4d433aa190831482,0x4d433aa189031484,0x4d433aa1908328a0,0x32c90d21c3804cc0,
      0x4d343aa190831502,0x4d343aa189031504,0x4d343aa190832920,0x32948d21c3804d40,0x3290cd21c3804d80,0x31c90d2a43829a01,0x54c3b2a190835e02,
      0x54c3b2a189035e04,0x31c90d2843a29a08,0x31c90d02c3a29a10],
    [
      0x354c3aa190801806,0x352ca43918093809,0x354c3a9a1081d411,0x354c3a9810a1d418,0x353cc1aa10823021,0x353cc1a810a23028,0x354c398290a28430,
      0x2c349521b881c442,0x2c3495218b81c444,0x54c3b2a190836060,0x2c314d21b881c482,0x2c314d218b81c484,0x54c33aa1908360a0,0x2cb10d21c381d0c0,
      0x2c153249b8822102,0x2c1532498b822104,0x54c3b2a190836510,0x351c84392a0ac940,0x35184c392a0ac980,0x314c3aa1d0801a02,0x314c3aa18d001a04,
      0x28b49521c381c640,0x28b14d21c381c680,0x28953249c3822300],
    [
      0x4d43b2a190836039,0x54c3b2a1908368c6,0x54c3b2a190836d46,0x54c3b2a190837186,0x54c3b2a1908375c2,0x54c3b2a1890375c4,0x34252bc91809aa19,
      0x3544baa190810a86,0x354c3aa190807f06,0x451ab3c920092b82,0x451ab3c902092b84],
    [
      0x354c3aa190802806,0x342d24b918082809,0x354c3a9a1081d811,0x354c3a9810a1d818,0x353cc1aa10823421,0x353cc1a810a23428,0x354c398290a28830,
      0x342d1cb92009d842,0x342d1cb90209d844,0x4d43b2a190836860,0x3429d4b92009d882,0x3429d4b90209d884,0x4d433aa1908368a0,0x2cb10d21c38218c0,
      0x349d2bc1200a3502,0x349d2bc1020a3504,0x4bad2431180b6910,0x341d04b92a0a8940,0x341854b92a0a8980,0x31cc3ad21081da01,0x31cc3ad010a1da08,
      0x2954a30c183a1a10,0x304c39d290a28a20,0x4b2d2439180b6b00],
    [
      0x4d43b2a190836439,0x3cad2431180b68c6,0x54c3b2a190837946,0x54c33aa190837986,0x54c3b2a190837dc2,0x54c3b2a189037dc4,0x34aa1c3950098229,
      0x3543caa190810e46,0x3544baa190810e86,0x3d321c49280962c2,0x3d321c49028962c4,0x45232bc91809b6e0],
    [
      0x354c3aa190803006,0x33a2d44918083009,0x354c3a9a1081dc11,0x354c3a9810a1dc18,0x2c24d1339809fc21,0x2c24d1309839fc28,0x354c398290a28c30,
      0x323c1529c880e042,0x323c15298c80e044,0x4d43b2a190836c60,0x2d3144a1b881fc82,0x2d3144a18b81fc84,0x4d433aa1908370a0,0x2d310ca1c3821cc0,
      0x339ad4492009dd02,0x339ad4490209dd04,0x4d43b2a190837910,0x2a0b14d1c3821140,0x3381d4492a0a8d80,0x312d243c9808e201,0x312d24389848e208,
      0x2954a30c183a1210,0x28a4d134183a1e20,0x4b22d3c1180b6e80],
    [
      0x354c3aa190803406,0x342d1cb92008b809,0x354c3a9a1081e011,0x354c3a9810a1e018,0x353cc1aa10823821,0x353cc1a810a23828,0x354c398290a29030,
      0x32c49521b880d442,0x2d3414a18b820044,0x4d43b2a190837460,0x32c14d21b880d482,0x2d3144a18b820084,0x4d433aa1908374a0,0x32c10d21bc80e8c0,
      0x32143ad1c8803502,0x349d2bc1020a4504,0x4d43b2a190837d10,0x2a0c14d1b3820140,0x2a0944d1b3820180,0x31943ad24881e201,0x4a13b2d1c0837e04,
      0x31943ad048a1e208,0x31c49502b8a2be10,0x301439d2c8a29220],
    [
      0x54c3b2a190838039,0x54c3b2a1908384c6,0x54c3b2a190838946,0x54c33aa190838986,0x5493b2a1c08385c2,0x5493b2a18c0385c4,0x454bb29810a36638,
      0x12d4a343980a0e46,0x12d24b43980a0e86,0x1b44952a388296c2,0x1b44952a0b8296c4,0x1b490d2a43827ee0,0x1b4c3d2a10829f06,0x129ca343d00a0f42,
      0x129ca343850a0f44,0x129a4b43d00a0f82,0x129a4b43850a0f84,0x1b0c952a438297c0],
    [
      0x54c3b2a190838c39,0x54c3b2a1908390c6,0x34a2d3c1180b8946,0x34a52bc1180b8986,0x5493b2a1c08391c2,0x54c3b2a1908395c4,0x12bcc521b082fa19,
      0x12c53249b8822229,0x12c5321cb8822231,0x12c5321838ca2238,0x54c3b2a190839ac4,0x2cc10d21bb032ae0,0x54c3b2a190839f44,0x54c33aa190839f84,
      0x5493b2a1c0839bc0],
    [
      0x54c3b2a19083a039,0x54c3b2a19083a4c6,0x54c3b2a19083a946,0x54c33aa19083a986,0x5493b2a1c083a5c2,0x5493b2a18c03a5c4,0x354c3aa190830619,
      0x1b3d404a90a2da46,0x1b3c504a90a2da86,0x54c3b2a19083aec2,0x54c3b2a18903aec4,0x12a548c398334f06,0x1b15404ab8a2db42,0x1b15404a8ba2db44,
      0x1b14504ab8a2db82,0x1b14504a8ba2db84,0x548bb2a1c103afc0],
    [
      0x4d43b2a190838001,0x4d43b2a190838c02,0x4d43b2a189038c04,0x4d43b2a0109b8008,0x4d43b282109b8010,0x4d43b2a19083a020,0x54c3b2a19083b040,
      0x54c33aa19083b080,0x4d0bb2a1c1038d00,0x48d3b2a1c1038e00],
    [
      0x4d43b2a19083b039,0x54c3b2a19083b4c6,0x54c3b2a19083b946,0x34a52bc1180ba986,0x5493b2a1c083b5c2,0x5493b2a18c03b5c4,0x12c48d21bb030219,
      0x1b5484392a0aca29,0x1b548413aa0aca31,0x1b548410aa3aca38,0x54c3b2a19083be86,0x54c3b2a19083c306,0x5493b2a1c083bf82,0x5493b2a18c03bf84],
    [
      0x354c3aa190804006,0x34252bc91808dc09,0x34252b949808dc11,0x34252b909848dc18,0x2b24d143980a0c21,0x2b24d140983a0c28,0x2b24d10c183a0c30,
      0x32bc1521c8805842,0x32bc15218c805844,0x4ab38d21c1039c60,0x2d3944a1b0833882,0x2d3944a18b033884,0x4abb45219083bca0,0x2cc10d21bb0344c0,
      0x35143aa1c8805902,0x35143aa18c805904,0x339d04492a0ac540,0x2d0944a1bb034580,0x2954a343980a0e01,0x2954a340983a0e08,0x2954a30c183a0e10,
      0x31bd404a90a2da20,0x4d433aa19083be80,0x4d0bb2a1c1039f00],
    [
      0x454bb2a190830419,0x454bb2a190836029,0x454bb29a10836031,0x454bb29810a36038,0x2cb38d21c1039c46,0x2cbc35219083bc86,0x2cbc0d21b10398c2,
      0x2cbc0d21930398c4,0x2d410ca1bb035ce0,0x3ca2d341180bc106,0x2cc38d21b1039d42,0x2cc38d2193039d44,0x2c943521b883bd82,0x2c9435218b83bd84,
      0x2c940d21bb0399c0,0x354c3aa190804606,0x34252bc918099609,0x34252b9498099611,0x34252b9098499618,0x2cc13521b8832e82,0x2cc135218b832e84,
      0x35143aa1c8804702,0x35143aa18c804704,0x2c893521c3832f80],
    [
      0x354c3aa190804806,0x354c3aa19081e809,0x354c3a9a1081e811,0x354c3a9810a1e818,0x354c39aa10829421,0x354c39a810a29428,0x354c398290a29430,
      0x32c49521b8804842,0x2d3c14a18b033c44,0x4abc0d21b1039860,0x32c14d21b8804882,0x2d3944a18b033c84,0x4ab8c521b10398a0,0x32c10d21bc8060c0,
      0x35143aa1c8804902,0x35143aa18c806104,0x2d0c14a1bb033d40,0x2d0944a1bb033d80,0x31c4952a38829601,0x4d43b2a189039a04,0x31c4952838a29608,
      0x31c49502b8a29610,0x4d43b2a19083ae20,0x4d0bb2a1c1039b00],
    [
      0x4d43b2a190838401,0x4d43b2a190839002,0x4d43b2a189039004,0x4d43b2a0109b8408,0x4d43b282109b8410,0x4d43b2a19083a420,0x4d43b2a19083b440,
      0x4d433aa19083b480,0x4d0bb2a1c1039500,0x54c3b2a19083c600],
    [
      0x354c3aa190805406,0x34252bc918085409,0x34252b9498085411,0x34252b9098485418,0x354c39aa10829c21,0x354c39a810a29c28,0x354c398290a29c30,
      0x342d1bc9200a9c42,0x342d1bc9020a9c44,0x4ba2d341180bc060,0x3429d3c9200a9c82,0x3429d3c9020a9c84,0x4ba52b41180bc0a0,0x2d410ca1bb034cc0,
      0x35143aa1c8805502,0x35143aa18c805504,0x34051bc92a0a9d40,0x3401d3c92a0a9d80,0x31cc3d2a10829e01,0x31cc3d2810a29e08,0x31cc3d0290a29e10,
      0x292548c398334e20,0x4d43b2a19083c240,0x4d433aa19083c280],
    [
      0x4d43b2a190838801,0x4b22d3c1180b8802,0x4b22d3c1018b8804,0x4d43b2a0109b8808,0x4d43b282109b8810,0x4d43b2a19083a820,0x4d43b2a19083b840,
      0x4b22d3c1180ba880,0x4b02d3c1218b8900,0x4b22d3c1180bba00],
    [
      0x3ab41521c8805839,0x54c3b2a19083c8c6,0x3ad44b2190805919,0x2bcb24511808b129,0x2bcb24151808b131,0x2bcb24109850b138,0x3d4c32a190830a19,
      0x3a341529c880e229,0x3a34151ac880e231,0x3a34151848a8e238,0x3a544b299080e309,0x3a544b1a9080e311,0x3a544b1810a8e318,0x42d3cb2190816721,
      0x42d3cb2010996728,0x42d3cb0210996730,0x42d3cb219081a3a0],
    [
      0x3d2c14a1b0833839,0x54c3b2a19083ccc6,0x42d4bb2190804919,0x244ab3d11808f129,0x244ab3951808f131,0x244ab3909850f138,0x454bb2a190830e19,
      0x352c14a1b881fe29,0x352c149a3881fe31,0x352c149838a1fe38,0x42d4bb219080d709,0x42d4bb1a1080d711,0x42d4bb1810a0d718,0x42d4bb2190815721,
      0x42d4bb2010995728,0x42d4bb0210995730],
    [
      0x3d2c14a1b0833c39,0x54c3b2a19083d0c6,0x3d4c32a190833d19,0x1cc32bd120091129,0x1cc32b9520091131,0x1cc32b90a0511138,0x454bb2a190831219,
      0x352c14a1b8820229,0x352c149a38820231,0x352c149838a20238,0x354c3aa190820309,0x354c3a9a10820311,0x354c3a9810a20318,0x354c39aa1082ab21,
      0x354c39a810a2ab28,0x354c398290a2ab30],
    [
      0x454bb2a190830819,0x2c351cb92009d829,0x2c351c93a009d831,0x2c351c90a039d838,0x4d43b2a19083c846,0x4d43b2a19083cc86,0x4d2b9421b083ccc2,
      0x4d43b2a19083d0c4,0x54c3b2a19083d4e0,0x2c4d23391809d909,0x2c4d23139809d911,0x2c4d23109839d918,0x354c39aa1082a521,0x354c39a810a2a528,
      0x354c398290a2a530,0x54ab9421b083d584,0x54c3b2a19083d9a0,0x424bb2d190830a09,0x424bb29d10830a11,0x424bb29810d30a18,0x29351cc3a009da21,
      0x29351cc0a039da28,0x29351c8c2039da30,0x294d23439809db01,0x294d23409839db08,0x294d230c1839db10,0x304c39d290a2a720],
    [
      0x42c90d21bb031439,0x4d43b2a19083d4c6,0x3d4c32a190834119,0x1d432bc920092129,0x1d432b94a0092131,0x1d432b90a0492138,0x454bb2a190831619,
      0x1bc2054932892309,0x1bc20514b2892311,0x1bc20510b2c92318],
    [
      0x44ab1521b8832c39,0x4d43b2a19083d8c6,0x44d33aa190832d19,0x1d432bc920092929,0x1d432b94a0092931,0x1d432b90a0492938,0x454bb2a190831a19,
      0x2c53cb219081a246],
    [
      0x34ab8d21c1039c39,0x54c3b2a19083dcc6,0x3cd432a190831d19,0x44d3b2a190836d29,0x44d3b29a10836d31,0x44d3b29810a36d38,0x3d2c4b2190805e19,
      0x2ca43b5190814286,0x3d244b299080e709,0x3d244b1a9080e711,0x3d244b1810a8e718],
    [
      0x3cab45219083bc39,0x54c3b2a19083e0c6,0x44d33aa190832119,0x44d33aa190837129,0x44d33a9a10837131,0x44d33a9810a37138,0x452bcb2190805219,
      0x2c53cb2190819646,0x452bcb219080db09,0x452bcb1a1080db11,0x452bcb1810a0db18],
    [
      0x42c90d21bb034439,0x54c3b2a19083e4c6,0x44d3b2a190833519,0x32d10ca1c3821d29,0x32d10c9a43821d31,0x32d10c9843a21d38,0x452bcb2190806219,
      0x2d3b244918090629,0x2d3b241498090631,0x2d3b241098490638,0x452bcb219080eb09,0x452bcb1a1080eb11,0x452bcb1810a0eb18,0x452bcb2190816b21,
      0x452bcb2010996b28,0x452bcb0210996b30],
    [
      0x354c3aa190808006,0x2c4d23391809c009,0x2c4d23139809c011,0x2c4d23109839c018,0x354c39aa1082a021,0x354c39a810a2a028,0x354c398290a2a030,
      0x454bb2a19083c842,0x454bb2a18903c844,0x4d43b2a19083dc60,0x454b3aa19083cc82,0x454b3aa18903cc84,0x4d43b2a19083e0a0,0x4d43b2a19083e4c0,
      0x2c9523439809c901,0x2c9523409839c908,0x2c95230c1839c910,0x348539c290a2e520,0x54c3b2a19083e980,0x294d23439809c201,0x294d23409839c208,
      0x294d230c1839c210,0x304c39d290a2a220,0x2895234c1839cb00],
    [
      0x44d33aa19083bc39,0x4d43b2a19083e8c6,0x3d4c32a190834919,0x24b2d3c1180b6d29,0x24b2d394180b6d31,0x24b2d39098436d38,0x452bcb2190804e19,
      0x2d3b244918090a29,0x2d3b241498090a31,0x2d3b241098490a38,0x128d234c1839ce46],
    [
      0x3acc0d21b1039839,0x54c3b2a19083ecc6,0x44d3b2a190834119,0x2d44bb2190819986,0x454bb2a190832619,0x454bb2a190837629,0x454bb29a10837631,
      0x454bb29810a37638,0x354c3aa190820709,0x354c3a9a10820711,0x354c3a9810a20718],
    [
      0x454bb2a190831c19,0x454bb2a190836829,0x454bb29a10836831,0x454bb29810a36838,0x454bb2a19083dc46,0x454b3aa19083e086,0x4d43b2a19083ecc2,
      0x4d43b2a18903ecc4,0x54c3b2a19083f0e0,0x354c3aa190808d06,0x2c4d23391809f109,0x2c4d23139809f111,0x2c4d23109839f118,0x44d33aa19083d982,
      0x44d33aa18903d984,0x424bb2d190831e09,0x424bb29d10831e11,0x424bb29810d31e18,0x41cbb2d210836a21,0x41cbb2d010a36a28,0x41cbb28510a36a30,
      0x294d23439809f301,0x294d23409839f308,0x294d230c1839f310],
    [
      0x42d10ca1bb035c39,0x4d43b2a19083f0c6,0x32c90d21c3831919,0x2d44bb2190819d86,0x454bb2a190832a19,0x354c3aa190809306,0x23d184493289a709,
      0x23d18414b289a711,0x23d18410b2c9a718],
    [
      0x454bb2a190833019,0x34a90d21c3821829,0x34a90d1a43821831,0x34a90d1843a21838,0x454bb2a19083e446,0x454b3aa19083e486,0x45290ca1bb03e4c2,
      0x45290ca1b383e4c4,0x2cb10d21c3809ce0,0x2cd43b2190809d06,0x34d43aa190821909,0x34d43a9a10821911,0x34d43a9810a21918,0x34d439aa1082b521,
      0x34d439a810a2b528,0x34d4398290a2b530,0x424bb2d190833209,0x424bb29d10833211,0x424bb29810d33218,0x31a90d4a43821a21,0x31a90d4843a21a28,
      0x31a90d04c3a21a30,0x31d43aca10821b01,0x31d43ac810a21b08,0x31d43a8490a21b10,0x305439ca90a2b720],
    [
      0x354c3aa190809406,0x354c3aa190820809,0x354c3a9a10820811,0x354c3a9810a20818,0x354c39aa1082ac21,0x354c39a810a2ac28,0x354c398290a2ac30,
      0x2d4b9421b083cc42,0x454bb2a18903d044,0x454bb2a19083ec60,0x2d493c21b083cc82,0x454b3aa18903d084,0x454b3aa19083eca0,0x2d410ca1bb03e4c0,
      0x2c121d3b480b5101,0x54c3b2a19083f504,0x2c121d38c8335108,0x2c121d0bc8335110,0x54c3b2a19083f920,0x31cc3ad210820a01,0x31cc3ad010a20a08,
      0x31cc3a8510a20a10,0x304c39d290a2ae20,0x28921d43c8335300],
    [
      0x431c952a38829439,0x42921d3b480b50c6,0x454bb2a190835119,0x131c3ad24881e129,0x131c3aa54881e131,0x431c952a3882bd38,0x353a1c10a8496238,
      0x12cd23439809e246,0x12ca53439809e286,0x453aa349180a96c2,0x453aa349180abec4,0x34290d21bc8162e0],
    [
      0x44d3b2a189039839,0x4d43b2a19083f4c6,0x454bb2a190835519,0x14a3b2d1c0837d29,0x14a3b29d40837d31,0x14a3b29840d37d38,0x12d43ca18b031619,
      0x353a1c4928094e29,0x353a1c14a8094e31,0x353a1c10a8494e38,0x453aa349180a9ac2,0x34290d21bc819ee0],
    [
      0x44d3b2a19083ac39,0x4d43b2a19083f8c6,0x454bb2a190835919,0x130439d2c8a29129,0x130439ad48a29131,0x130439aa48d29138,0x34d43aa190832e19,
      0x3d42a349180a5a46,0x3d422b49180a5a86,0x118aa34c503a82c2,0x453aa349180ac2c4],
    [
      0x44d3b2a190838439,0x54c3b2a19083fcc6,0x54c3b2a190840119,0x44a3b2d190838529,0x44a3b29d10838531,0x4523b29810cbc538,0x2cbd241098336a38,
      0x12cd23439809ca46,0x12ca53439809ca86,0x12c21d3b480b52c2,0x12c21d3b048b52c4,0x1b490d2a4382b2e0,0x4523b29810cb4b18,0x2c95243898336b28,
      0x2c95240b98336b30],
    [
      0x44d3b2a190839039,0x54c3b2a1908404c6,0x54c3b2a190840919,0x44a3b2d190839129,0x44a3b29d10839131,0x44a3b29810d39138,0x34d43aa190830e19,
      0x1b4d2bc1200a3629,0x1b4d2b94200a3631,0x1b4d2b90a0423638,0x454bb2a18903f6c4,0x2c490d21bb03f2e0,0x34a43ad190830f09,0x34a43a9d10830f11,
      0x34a43a9810d30f18,0x1b152bcc200a3721,0x1b152bc8a0423728,0x1b152b8ca0423730],
    [
      0x44d3b2a19083a439,0x54c3b2a190840cc6,0x54c3b2a190841119,0x44a3b2d19083a529,0x44a3b29d1083a531,0x44a3b29810d3a538,0x34d43aa190832219,
      0x34d39c290a2e646,0x34bd1c290a2e686,0x454bb2a19083fac2,0x454bb2a18903fac4,0x34a43ad190832309,0x34a43a9d10832311,0x34a43a9810d32318],
    [
      0x44d3b2a19083b439,0x54c3b2a1908414c6,0x54c3b2a190841919,0x44a3b2d19083b529,0x44a3b29d1083b531,0x44a3b29810d3b538,0x3cd432a190833619,
      0x1b4504b92a0a8a29,0x1b450493aa0a8a31,0x1b450490aa3a8a38,0x454b3aa19083ea86,0x3ca432d190833709,0x3ca4329d10833711,0x3ca4329810d33718,
      0x1b1504c3aa0a8b21,0x1b1504c0aa3a8b28,0x1b15048c2a3a8b30],
    [
      0x4d43b2a19083fc01,0x4d43b2a190840402,0x4d43b2a189040404,0x4d43b2a0109bfc08,0x4d43b282109bfc10,0x4d43b2a190840c20,0x4d43b2a190841440,
      0x4d433aa190841480,0x4d03b2c2109bfd00,0x4853b2c2109bfe00],
    [
      0x354c3aa190809c06,0x354c3aa190821409,0x354c3a9a10821411,0x354c3a9810a21418,0x354c39aa1082b021,0x354c39a810a2b028,0x354c398290a2b030,
      0x454bb2a19083d442,0x454bb2a18903d444,0x454bb2a19083f060,0x454b3aa19083d482,0x454b3aa18903d484,0x454b3aa19083f0a0,0x32c90d21c3809cc0,
      0x351c3aca10821501,0x351c3ac810a21508,0x351c3a8490a21510,0x350439ca90a2b120,0x31c90d2a4382b201,0x42c90d21bb03f202,0x42c90d21b383f204,
      0x31c90d2843a2b208,0x31c90d02c3a2b210,0x31810d4ac3a2b300],
    [
      0x4d43b2a190840001,0x4d43b2a190840802,0x4d43b2a189040804,0x4d43b2a0109c0008,0x4d43b282109c0010,0x4d43b2a190841020,0x4d43b2a190841840,
      0x4d433aa190841880,0x4d03b2c2109c0100,0x4b453aa190841a00],
    [
      0x2cc1a339500aec19,0x2cc21bb1500aec29,0x2ca41b93500aec31,0x2a4c1b90d032ec38,0x34c3d02a1098b446,0x34c53a821098b486,0x34ad1c0ba01264c2,
      0x34ad1c0b821264c4,0x34d43aa01098b506,0x34d29c38a0126542,0x34d29c3882126544,0x34d1abc0a0126582,0x34d1abc082126584,0x34d18438aa12d5c0,
      0x354c3aa19080b606,0x354a9c39200a6642,0x354a9c39020a6644,0x3549abc1200a6682,0x3549abc1020a6684,0x354984392a0ad6c0,0x351cab94200a6702,
      0x351cab94020a6704,0x351c8413aa0ad740,0x35184943aa0ad780],
    [
      0x354c3aa19080ac06,0x354aa43918094409,0x352ca41398094411,0x354c3a9810a23c18,0x352a494398094421,0x354bc1a810a23c28,0x353cc18290a23c30,
      0x2c5314a1b8822442,0x2c5314a18b822444,0x54c3b2a190841c60,0x2c513249b8822482,0x2c5132498b822484,0x54c33a2990841c90,0x354984392a0ad0c0,
      0x2c15321cb8822502,0x2c15321c8b822504,0x54b43a1a90841d08,0x351c8413aa0ad140,0x35184943aa0ad180,0x314c3aa1d080ae02,0x314c3aa18d00ae04,
      0x28d314a1c3822640,0x28d13249c3822680,0x2895321cc3822700],
    [
      0x4d43b2a190841c39,0x3cad2413180b7cc6,0x3cd2a431180b7d46,0x3cd22b41180b7586,0x54c3b2a1908421c2,0x54c3b2a1890421c4,0x34522bc91809ae19,
      0x3544ba9a10812286,0x354c3aa190812306,0x2cc13251b8825f82,0x2cc132518b825f84],
    [
      0x354c3aa19080bc06,0x34d2a4391808bc09,0x34ad24139808bc11,0x354c3a9810a24c18,0x34aa51439808bc21,0x354bc1a810a24c28,0x353cc18290a24c30,
      0x32cc1521b880bc42,0x34d29c39020a4c44,0x4d43b2a190842060,0x32c94251b880bc82,0x34d1abc1020a4c84,0x4d433a2990842090,0x33d184c12a0a4cc0,
      0x3294c21d3880bd02,0x349d2b94020a4d04,0x4d343a1a90842108,0x339d04942a0a4d40,0x3398514c2a0a4d80,0x312a1cc3d008be01,0x4ac39521b0842204,
      0x31cb952840a24e08,0x31bc9502c0a24e10,0x31b94852c0a24e20],
    [
      0x54c3b2a190842439,0x54c3b2a1908428c6,0x3ca2d431180b9146,0x3ca52b41180b9186,0x2c93c521b08429c2,0x2c93c5218b0429c4,0x354c3a1810ac1e38,
      0x12d4a3439809fe46,0x12d24c339809fe86,0x1b4b952a40823ac2,0x1b4b952a0c023ac4,0x12a54c3b180b3b06,0x129ca343d009ff42,0x129ca3438509ff44,
      0x129a4c33d009ff82,0x129a4c338509ff84,0x1b0b952a4c023bc0],
    [
      0x54c3b2a190842c39,0x44d2a3b1180c28c6,0x3ca2d431180b8546,0x3ca52b41180b8586,0x3c9ad431200c29c2,0x54c3b2a1908431c4,0x12c34d21b881c619,
      0x12c4b251b881c629,0x12c5321cb8822631,0x12c5321838ca2638,0x2cbc15218b0376c4,0x2c93c2518b036f44,0x2c943d218b036f84,0x2c8c1521bb0377c0],
    [
      0x54c3b2a190843439,0x34ad238c181430c6,0x3ca2d431180bb546,0x3ca52b0c18139586,0x3c9d2b0c201431c2,0x3c9d2b0c021431c4,0x354bc22990836229,
      0x12d4a30c183a1e46,0x1b3cc50290a28e86,0x1b449502b8a292c2,0x1b4495028ba292c4,0x12a54c0b98334706,0x129ca30c503a1f42,0x129ca30c053a1f44,
      0x1b14c502b8a28f82,0x1b14c5028ba28f84,0x1b0c9502c3a293c0],
    [
      0x4d43b2a190842401,0x4d43b2a190842c02,0x4d43b2a189042c04,0x4d43b2a0109c2408,0x4d43b2a190843410,0x4d433a2990843420,0x54c3b2a190843840,
      0x54c33a2990843880,0x4d0bb2a1c1042d00,0x48d3b2a1c1042e00],
    [
      0x4d43b2a190843839,0x2cb38d21c10430c6,0x3d22cc31180bc546,0x3ca52b41180ba586,0x2cc38d21b10431c2,0x2cc38d21930431c4,0x12cb0d21c381d219,
      0x3549bc12a0aca29,0x1b548413aa0ad231,0x1b548410aa3ad238,0x34d22bc1180b7286,0x34a2d439180bbf06,0x349a2bc1500b7382,0x349a2bc1050b7384],
    [
      0x3d4c32a190836019,0x3d4b422990836429,0x454bb2a190841c31,0x454bb2a0109c1c38,0x3cd2a431180b7846,0x3cd22b41180b6c86,0x2cb94251b0837cc2,
      0x2cb942518b037cc4,0x3ca2d0b418139d06,0x2c93c251b0837942,0x2c93c2518b037944,0x3c9a2b41500b6d82,0x3c9a2b41050b6d84,0x2c894251bb037dc0,
      0x354c3aa19080d206,0x34d22bc118094209,0x34252b9498099a11,0x34252b9098499a18,0x2cc13251b881f682,0x2cc132518b81f684,0x54c3b2a190843e90,
      0x35143aa1c880d302,0x35143aa18c80d304,0x2c893251c381f780],
    [
      0x4d43b2a190842801,0x4c52a3b1180c2802,0x4c52a3b1018c2804,0x4d43b2a0109c2808,0x4b2d238c18143010,0x4b2a50bc18143020,0x4ab38d21c1043040,
      0x4ab0ba51c1043080,0x4d0bb2a1c1043100,0x48d2a3b418143200],
    [
      0x454bb2a190843c39,0x44d2a3b1180c3cc6,0x35422bc91809b519,0x3544baa19081b586,0x3452a4b91809b629,0x3453ca299081b646],
    [
      0x2c3b1cd12009d439,0x2c3ca3511809d499,0x342cb9a51082e8a9,0x342cb9d21082e8b1,0x342cb9d010a2e8b8,0x3cd432a19083c919,0x2c531cb92009d529,
      0x2c531c93a009d531,0x2c531c90a039d538,0x2c54a3391809d589,0x2c54a3139809d591,0x2c54a3109839d598,0x3454b9aa1082e9a1,0x3454b9a810a2e9a8,
      0x3454b98290a2e9b0,0x3d4c32a19083ca19,0x2d431cb92009d629,0x2d431c93a009d631,0x2d431c90a039d638,0x2d44a3391809d689,0x2d44a3139809d691,
      0x2d44a3109839d698,0x3544b9aa1082eaa1,0x3544b9a810a2eaa8,0x3544b98290a2eab0,0x3d2432c99083cb09,0x3d24329c9083cb11,0x3d24329810cbcb18,
      0x2d131cc3a009d721,0x2d131cc0a039d728,0x2d131c8c2039d730,0x2d14a3439809d781,0x2d14a3409839d788,0x2d14a30c1839d790,0x3504b9c290a2eba0],
    [
      0x2cc3a3511809bc19,0x34c2b9a51082e029,0x34c2b9d21082e031,0x34c2b9d010a2e038,0x54c3b2a190844046,0x2cc523391809bc89,0x2cc523139809bc91,
      0x2cc523109839bc98,0x34c539aa1082e0a1,0x34c539a810a2e0a8,0x34c5398290a2e0b0,0x2cd423391809bd09,0x2cd423139809bd11,0x2cd423109839bd18,
      0x34d439aa1082e121,0x34d439a810a2e128,0x34d4398290a2e130,0x2cd123439809bd81,0x2cd123409839bd88,0x2cd1230c1839bd90,0x34d039c290a2e1a0,
      0x2d4c23391809be09,0x2d4c23139809be11,0x2d4c23109839be18,0x354c39aa1082e221,0x354c39a810a2e228,0x354c398290a2e230,0x2d4923439809be81,
      0x2d4923409839be88,0x2d49230c1839be90,0x354839c290a2e2a0,0x2d14a3439809bf01,0x2d14a3409839bf08,0x2d14a30c1839bf10,0x3504b9c290a2e320,
      0x2d10a34c1839bf80],
    [
      0x2d3b2449180b6439,0x3cc532a19083dc99,0x2d3ca431180b64a9,0x2d3ca413180b64b1,0x2d3ca410983364b8,0x3cd432a19083dd19,0x2d4ba431180b6529,
      0x2d4ba413180b6531,0x2d4ba41098336538,0x3cd232c19083dd89,0x3cd2329c1083dd91,0x3cd2329810c3dd98,0x2d49243b180b65a1,0x2d492438983365a8,
      0x2d49240b983365b0,0x2d43a3491809e619,0x2d44a3391809e689,0x2d44a3139809e691,0x2d44a3109839e698,0x2d4c23391809e709,0x2d4c23139809e711,
      0x2d4c23109839e718,0x2d4923439809e781,0x2d4923409839e788,0x2d49230c1839e790],
    [
      0x2b4d43980922d466,0x2cb451b88212d499,0x132d4c180ba25119,0x1329c8d043a25189,0x13298c8543a25191,0x22d3cc109832f198,0x12b4d1c0823a5226,
      0x12b49d0c023a5246,0x12b0984c523a5262,0x252cb9418b02f264],
    [
      0x2cd341b9200af019,0x2d4c339a1082f026,0x2d4c3b219082f046,0x2d4a3941b082f062,0x2d24b9418b02f064,0x2cd3c231180af089,0x2cd3a413180af091,
      0x2a53cc109832f098,0x2cbd4231018af109,0x2cbd2413018af111,0x2a3d4c1081b2f118,0x2cb92053418af181,0x2a394850c1b2f188,0x2a39048d41b2f190,
      0x2bcc5320109af206,0x2bca5140309af222,0x2ba4d1400b1af224,0x2bca1504309af242,0x2ba495040b1af244,0x2ba010cc531af260],
    [
      0x1cc3b52a10826c66,0x2bb54c21908380a6,0x1cc533aa10826cc6,0x1cc5312a38826ce2,0x1cc5312a0b826ce4,0x2bd34c2190838126,0x1cd433aa10826d46,
      0x1cd4312a38826d62,0x1cd4312a0b826d64,0x2bd44b2190838186,0x2bd44921b08381a2,0x2bd449218b0381a4,0x1cd1342a38826dc2,0x1cd1342a0b826dc4,
      0x1cd130aa43826de0,0x2d3b4c2190838226,0x1d4c33aa10826e46,0x1d4c312a38826e62,0x1d4c312a0b826e64,0x2d3c4b2190838286,0x2d3c4921b08382a2,
      0x2d3c49218b0382a4,0x1d49342a38826ec2,0x1d49342a0b826ec4,0x1d4930aa43826ee0,0x2d43cb2190838306,0x2d43c921b0838322,0x2d43c9218b038324,
      0x1d14b42a38826f42,0x1d14b42a0b826f44,0x1d14b0aa43826f60,0x2d414ba1b0838382,0x2d414ba18b038384,0x2d4148a1bb0383a0,0x1d10b4aa43826fc0],
    [
      0x3ab54c2190838019,0x2d3b4c2190838826,0x1d4c33aa10827046,0x2bc54a109833dc58,0x1d4c312a38827062,0x1d4c312a0b827064,0x2d3c4b2190838886,
      0x2d3c4921b08388a2,0x2d3c49218b0388a4,0x1d49342a388270c2,0x1d49342a0b8270c4,0x1d4930aa438270e0,0x2d43cb2190838506,0x2d43c921b0838522,
      0x2d43c9218b038524,0x1d14b42a38827942,0x1d14b42a0b827944,0x1d14b0aa43827960,0x2d414ba1b0838582,0x2d414ba18b038584,0x2d4148a1bb0385a0,
      0x1d10b4aa438279c0,0x3ab54c2190842609,0x3ab54c1a10842611,0x3ab54c1810a43618,0x294d42389833ee48,0x294d420b9833ee50,0x54c3b2a190844740],
    [
      0x3d2b4c2190838819,0x3d32ca41180b8c26,0x1d4c33aa1082a046,0x2bc54a1098331c58,0x1d4c312a3882a062,0x1d4c312a0b82a064,0x3d32ca41180c2c86,
      0x3d32c9c1200c2ca2,0x3d32c9c1020c2ca4,0x1d49342a3882acc2,0x1d49342a0b82acc4,0x1d4930aa4382ace0,0x2bc54a31180b9109,0x2bc54a13180b9111,
      0x2bc54a109833b518,0x2c154a3898332548,0x2c154a0b98332550,0x54c3b2a1908449c0,0x3a2b4c5190838a09,0x3a2b4c1d10838a11,0x2c3d4a109833ba18,
      0x29454a3898331e48,0x29454a0b98331e50,0x29454a3b180b9301,0x29454a389833b708,0x29454a0b9833b710,0x28954a4398332740],
    [
      0x14b52a43980b2c66,0x4d43b2a1908448a6,0x14b22d439809f4c6,0x14b229c3d009f4e2,0x14b229c38509f4e4,0x3d4c32a190844519,0x3cab541810a43d58,
      0x11d0b4aa43827e19,0x128d4a4398332a26],
    [
      0x154c2a3b180af466,0x2bb54a41180b8c99,0x2c3cd210983304d8,0x2bd34a41180b8d19,0x2c4bd21098330558,0x2bd44a31180b8d89,0x2bd44a13180b8d91,
      0x2bcc52109833b198,0x2c495238983305c8,0x2c49520b983305d0,0x2d3b4a41180b8e19,0x2cc3d21098330658,0x2d3c4a31180b8e89,0x2d3c4a13180b8e91,
      0x2cbc52109833b298,0x2cc15238983306c8,0x2cc1520b983306d0,0x2d43ca31180b8f09,0x2d43ca13180b8f11,0x2cc3d2109833b318,0x2c94523898330748,
      0x2c94520b98330750,0x2d414a3b180b8f81,0x2cc152389833b388,0x2cc1520b9833b390,0x2c90d243983307c0],
    [
      0x2d3b4a41180b9419,0x3acc52109833b026,0x1d4c33aa1082e446,0x2d43ca1098332058,0x1d4c312a3882e462,0x1d4c312a0b82e464,0x2d3c4a31180b9489,
      0x2d3c4a13180b9491,0x3b524c1810aba898,0x2d414a38983320c8,0x2d414a0b983320d0,0x2d43ca31180b9509,0x2d43ca13180b9511,0x3b254c1810aba918,
      0x2d144a3898332148,0x2d144a0b98332150,0x2d414a3b180b9581,0x3b21cc5010aba988,0x3b21cc0510aba990,0x2d10ca43983321c0,0x3acc521098343a06,
      0x3acc5190a0343a22,0x3acc519082343a24,0x294a539830c3fa42,0x294a53980b43fa44,0x294a50983b43fa60],
    [
      0x353acc1810a43419,0x3d2c4a109833b826,0x1c54b3aa1082b846,0x2d434a10983be058,0x1c54b12a3882b862,0x1c54b12a0b82b864,0x3539cc2810a43489,
      0x3539cc0290a43491,0x3d324c1810aba098,0x2d414a30983be0c8,0x2d414a0b183be0d0,0x2bc2531810cbc506,0x2bc2511830cbc522,0x2bc251180b4bc524,
      0x2c12539830cb5942,0x2c1253980b4b5944,0x2c1250983b4b5960,0x3a2c4d109833ba06,0x3a2c4990d033ba22,0x3a2c49908533ba24,0x1954b42a3882ba42,
      0x1954b42a0b82ba44,0x1954b0aa4382ba60,0x2942539830cbc702,0x294253980b4bc704,0x294250983b4bc720,0x289254183b4b5b40],
    [
      0x2d4c3b219082f406,0x2d4c3a31180c4009,0x2d4c3a13180c4011,0x2d4c3a1098344018,0x2d4c3921b082f422,0x2d4c39218b02f424,0x2d4c13a1b082f442,
      0x2d4c13a18b02f444,0x2d4c10a1bb02f460,0x2d4943a1b082f482,0x2d4943a18b02f484,0x2d4940a1bb02f4a0,0x2d490c21bb02f4c0,0x2d14c3a1b082f502,
      0x2d14c3a18b02f504,0x2d14c0a1bb02f520,0x2d148c21bb02f540,0x2d10cc21bb02f580,0x2954c3a1b082f602,0x2954c3a18b02f604,0x2954c0a1bb02f620,
      0x29548c21bb02f640,0x2950cc21bb02f680,0x290d4c21bb02f700],
    [
      0x54c3b2a190844c66,0x54c3b2a1908450a6,0x54c3ab21908450c6,0x54c3a921b08450e2,0x54c3a9218b0450e4,0x54c3b2a190845519,0x352bcc219083b219,
      0x2cd3b4219083aa26,0x2cd3c3219083aa46,0x2cd3c121b083aa62,0x2cd3c1218b03aa64,0x2cd43b219083a686,0x2cd43921b083a6a2,0x2cd439218b03a6a4,
      0x2cd413a1b083a6c2,0x2cd413a18b03a6c4,0x2cd410a1bb03a6e0,0x3523cc2990843b09,0x3523cc1a90843b11,0x3523cc1810ac3b18],
    [
      0x4d43b2a190844c00],
    [
      0x4d43b2a190845000],
    [
      0x4d43b2a190845400],
    [
      0x2d4c3b2190834806,0x2d3c4a31180be809,0x2d3c4a13180be811,0x2d3c4a109833e818,0x2d4c3921b0834822,0x2d4c39218b034824,0x2d4c13a1b0834842,
      0x2d4c13a18b034844,0x2d4c10a1bb034860,0x2d4943a1b0835482,0x2d4943a18b035484,0x2d4940a1bb0354a0,0x2d490c21bb0354c0,0x2d144a3b180bf501,
      0x2d144a389833f508,0x2d144a0b9833f510,0x54c3b2a190845980,0x354c3aa190844601,0x353c4a29180c4a02,0x353c4a29018c4a04,0x354c3aa0109c4608,
      0x354c3a82109c4610,0x353c4829218c4a20,0x353c04a9218c4a40],
    [
      0x354bc229180c5866,0x354c3aa190845899,0x152c8c21bb035d19,0x1528ca4398335d26,0x12d48c21bb035e19,0x12d0ca4398335e26,0x3542bca190818f06,
      0x3543aa4918098f09,0x3543aa1498098f11,0x3543aa1098498f18,0x3542b921c8818f22,0x3542b9218c818f24],
    [
      0x3d4c32a190844c19,0x3d4b4229180c5426,0x3d4b2429180c5446,0x3d4b21a9400c5462,0x3d4b21a9040c5464,0x3d4a32c190844c89,0x3d4a329c10844c91,
      0x3d4a329810c44c98,0x2d4c3b2190840d06,0x2d4bc231180c1109,0x2d4bc213180c1111,0x2d4bc21098341118,0x2d4c3921b0840d22,0x2d4c39218b040d24,
      0x2d4c13a1b0840d42,0x2d4c13a18b040d44,0x2d4c10a1bb040d60,0x2d49423b180c1181,0x2d49423898341188,0x2d49420b98341190,0x3a4d32c190844e09,
      0x3a4d329c10844e11,0x3a4d329810c44e18,0x3a49b2d410844e81,0x3a49b2d010c44e88,0x3a49b28510c44e90,0x294d423b180c1301,0x294d423898341308,
      0x294d420b98341310,0x2948c25398341380],
    [
      0x2d4c3b219083fc06,0x2d4bc231180c0809,0x2d4bc213180c0811,0x2d4bc21098341818,0x2d4c3921b083fc22,0x2d4c39218b03fc24,0x2d4c13a1b083fc42,
      0x2d4c13a18b03fc44,0x2d4c10a1bb03fc60,0x2d49423b180c0881,0x2d49423898341888,0x2d49420b98341890,0x54c3b2a190845d02,0x54c3b2a189045d04,
      0x54c3b2a190846108,0x54c3b29a10846110,0x54c3b0a1a9045d20,0x54c38b21a9045d40,0x54c1b2ba10846180,0x294d423b180c0a01,0x294d423898341a08,
      0x294d420b98341a10,0x2948c25398341a80,0x51c4b2ba10846300],
    [
      0x2d4c3b2190840006,0x2d4bc231180c0409,0x2d4bc213180c0411,0x2d4bc21098341418,0x2d4c3921b0840022,0x2d4c39218b040024,0x2d4c13a1b0840042,
      0x2d4c13a18b040044,0x2d4c10a1bb040060,0x2d49423b180c0481,0x2d49423898341488,0x2d49420b98341490,0x44d33a29180c5d02,0x44d33a29018c5d04,
      0x54c3b2a190846508,0x54c3b29a10846510,0x44d33829218c5d20,0x44d303a9218c5d40,0x54c1b2ba10846580,0x294c53a1b0840202,0x294c53a18b040204,
      0x294c50a1bb040220,0x294c0d21bb040240,0x40534ba9218c5f00],
    [
      0x4d43b2a190845c66,0x4c533a29180c5c99,0x131cd2c3a00a7926,0x131cad43a00a7946,0x131caa43d00a7962,0x152c21bb048b5964,0x4352ca10983c4998,
      0x11b54c2a38827a19,0x4534a9218b844a64,0x11b2cc5238827a89,0x11b2cc2538827a91,0x12d2439830cb5a98],
    [
      0x4d43b2a190846066,0x4d43b2a190846499,0x14ac523b180b2526,0x14ac253b180b2546,0x14ac21bb500b2562,0x14ac21bb050b2564,0x43523a9810cc4598,
      0x12cc523898332626,0x12cc253898332646,0x12cc21b8d0332662,0x12cc21b885332664,0x45323a9c90844691],
    [],
    [],
    []]
  | n => steps24 n

-- Certificates share the adjacency encoding and extension checker.
private structure CensusSpec where
  lastParent : ℕ
  finalEdges : ℕ
  maskBits : ℕ
  targetBits : ℕ → ℕ
  floor : ℕ → ℕ
  size : ℕ → ℕ
  graph : ℕ → ℕ → ℕ
  row : ℕ → ℕ → List ℕ
  hasEmpty : 0 < size 0
  emptyMass : graph 0 0 % 32 = 0

private def census18 : CensusSpec :=
  ⟨9,18,9,fun _ => 8,censusFloor,censusSize,censusAt,censusRow,by decide,by decide⟩

private def census24 : CensusSpec :=
  ⟨10,24,10,fun _ => 8,floor24,size24,(fun n k => (graphs24 n)[k]?.getD 0),
    (fun n k => (steps24 n)[k]?.getD []),by decide,by decide⟩

private def census23 : CensusSpec :=
  ⟨10,23,10,(fun n => if n = 10 then 9 else 8),floor23,size23,
    (fun n k => (graphs23 n)[k]?.getD 0),(fun n k => (steps23 n)[k]?.getD []),by decide,by decide⟩

private def triangleOffset (j : ℕ) := j * (j-1) / 2
private def bitAdj (c i j : ℕ) : Bool :=
  decide (i ≠ j) && c.testBit (triangleOffset (max i j) + min i j)
private def newAdj (c s n i j : ℕ) : Bool :=
  if i < n then (if j < n then bitAdj c i j else s.testBit i)
  else if j < n then s.testBit j else false

private def maskDegree : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, s => maskDegree n s + (s.testBit n).toNat

private def maskIndependent (n c s : ℕ) : Bool :=
  (List.range n).all fun i => !s.testBit i ||
    (List.range i).all fun j => !s.testBit j || !bitAdj c i j

private def admits (C : CensusSpec) (n g s : ℕ) : Bool :=
  let d := maskDegree n s
  let m := g%32+d
  decide (C.floor (n+1) ≤ m ∧ (n=C.lastParent → m=C.finalEdges) ∧ (n+1)*d ≤ 2*m) &&
    maskIndependent n (g/32) s

private def stepMask (C : CensusSpec) (r : ℕ) := r%2^C.maskBits
private def stepTarget (C : CensusSpec) (n r : ℕ) := (r/2^C.maskBits)%2^(C.targetBits n)
private def stepVertex (C : CensusSpec) (n r i : ℕ) := (r >>> (C.maskBits+C.targetBits n+4*i))%16

private def checkStep (C : CensusSpec) (n g r : ℕ) : Bool :=
  let s := stepMask C r
  let k := stepTarget C n r
  let h := C.graph (n+1) k
  decide (k < C.size (n+1) ∧ h%32 = g%32 + maskDegree n s) &&
  (List.range (n+1)).all fun i =>
    decide (stepVertex C n r i < n+1) &&
    (List.range (n+1)).all fun j =>
      decide ((stepVertex C n r i = stepVertex C n r j → i=j) ∧
        newAdj (g/32) s n i j = bitAdj (h/32) (stepVertex C n r i) (stepVertex C n r j))

private def censusCheck (C : CensusSpec) (n k : ℕ) : Bool :=
  let g := C.graph n k
  let row := C.row n k
  row.all (checkStep C n g) &&
    (List.range (2^n)).all fun s => !(admits C n g s) || row.any (fun r => stepMask C r == s)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_0 (k : Fin 1) : censusCheck census18 0 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_1 (k : Fin 1) : censusCheck census18 1 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_2 (k : Fin 1) : censusCheck census18 2 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_3 (k : Fin 1) : censusCheck census18 3 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_4 (k : Fin 3) : censusCheck census18 4 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_5 (k : Fin 3) : censusCheck census18 5 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_6 (k : Fin 7) : censusCheck census18 6 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_7 (k : Fin 18) : censusCheck census18 7 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_8 (k : Fin 37) : censusCheck census18 8 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level18_9 (k : Fin 93) : censusCheck census18 9 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_0 (k : Fin 1) : censusCheck census24 0 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_1 (k : Fin 1) : censusCheck census24 1 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_2 (k : Fin 1) : censusCheck census24 2 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_3 (k : Fin 1) : censusCheck census24 3 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_4 (k : Fin 1) : censusCheck census24 4 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_5 (k : Fin 1) : censusCheck census24 5 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_6 (k : Fin 3) : censusCheck census24 6 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_7 (k : Fin 7) : censusCheck census24 7 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_8 (k : Fin 15) : censusCheck census24 8 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_9 (k : Fin 40) : censusCheck census24 9 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level24_10 (k : Fin 78) : censusCheck census24 10 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_0 (k : Fin 1) : censusCheck census23 0 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_1 (k : Fin 1) : censusCheck census23 1 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_2 (k : Fin 1) : censusCheck census23 2 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_3 (k : Fin 1) : censusCheck census23 3 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_4 (k : Fin 1) : censusCheck census23 4 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_5 (k : Fin 1) : censusCheck census23 5 k = true := by
  fin_cases k
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_6 (k : Fin 3) : censusCheck census23 6 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_7 (k : Fin 7) : censusCheck census23 7 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_8 (k : Fin 15) : censusCheck census23 8 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_9 (k : Fin 40) : censusCheck census23 9 k = true := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem level23_10 (k : Fin 182) : censusCheck census23 10 k = true := by
  fin_cases k <;> decide +kernel

private theorem floor18_delete {n m d : ℕ} (hn : n < 10)
    (lo : census18.floor (n+1) ≤ m) (avg : (n+1)*d ≤ 2*m) : census18.floor n ≤ m-d := by
  interval_cases n <;> norm_num [census18,censusFloor] at lo avg ⊢ <;> omega

private theorem floor24_delete {n m d : ℕ} (hn : n < 11)
    (lo : census24.floor (n+1) ≤ m) (avg : (n+1)*d ≤ 2*m) : census24.floor n ≤ m-d := by
  interval_cases n <;> norm_num [census24,floor24] at lo avg ⊢ <;> omega

private theorem floor23_delete {n m d : ℕ} (hn : n < 11)
    (lo : census23.floor (n+1) ≤ m) (avg : (n+1)*d ≤ 2*m) : census23.floor n ≤ m-d := by
  interval_cases n <;> norm_num [census23,floor23] at lo avg ⊢ <;> omega

private theorem census_mask {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ∃ s < 2^n, ∀ i : Fin n, s.testBit i.val = true ↔ P i := by
  let raw := indexBits ((List.finRange n).filter (fun i => decide (P i)))
  refine ⟨raw % 2^n,Nat.mod_lt _ (by positivity),fun i => ?_⟩
  rw [Nat.testBit_mod_two_pow]
  simp [raw,indexBits_test,i.isLt,Fin.val_inj]

private theorem mask_degree_sum (n s : ℕ) :
    maskDegree n s = ∑ i : Fin n, (s.testBit i.val).toNat := by
  induction n with
  | zero => simp [maskDegree]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,maskDegree,ih]
    rfl

private theorem census_expand (C : CensusSpec) (n k s : ℕ) (ok : censusCheck C n k = true)
    (hs : s < 2^n) (can : admits C n (C.graph n k) s = true) :
    ∃ (h : Fin (C.size (n+1))) (p : Fin (n+1) ≃ Fin (n+1)),
      C.graph (n+1) h % 32 = C.graph n k % 32 + maskDegree n s ∧
      ∀ i j : Fin (n+1), newAdj (C.graph n k / 32) s n i j =
        bitAdj (C.graph (n+1) h / 32) (p i) (p j) := by
  change (_ && _) = true at ok
  simp only [Bool.and_eq_true] at ok
  have hit := List.all_eq_true.mp ok.2 s (List.mem_range.mpr hs)
  simp only [can,Bool.not_true,Bool.false_or] at hit
  obtain ⟨r,member,sm⟩ := List.any_eq_true.mp hit
  have same : stepMask C r = s := beq_iff_eq.mp sm
  have valid := List.all_eq_true.mp ok.1 r member
  simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq,same] at valid
  let h : Fin (C.size (n+1)) := ⟨stepTarget C n r,valid.1.1⟩
  have each (i : Fin (n+1)) := List.all_eq_true.mp valid.2 i.val (List.mem_range.mpr i.isLt)
  have bound (i : Fin (n+1)) : stepVertex C n r i < n+1 := by
    have pair := each i
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pair
    exact pair.1
  let v (i : Fin (n+1)) : Fin (n+1) := ⟨stepVertex C n r i,bound i⟩
  have sides (i j : Fin (n+1)) :
      (stepVertex C n r i = stepVertex C n r j → i.val = j.val) ∧
      newAdj (C.graph n k / 32) s n i j = bitAdj (C.graph (n+1) h / 32) (v i) (v j) := by
    have pair := each i
    simp only [Bool.and_eq_true] at pair
    exact of_decide_eq_true (List.all_eq_true.mp pair.2 j.val (List.mem_range.mpr j.isLt))
  have inj : Function.Injective v := fun i j eq => Fin.ext ((sides i j).1 (congrArg Fin.val eq))
  let p := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨inj,rfl⟩)
  exact ⟨h,p,valid.1.2,fun i j => (sides i j).2⟩

private theorem census_complete (C : CensusSpec)
    (floors : ∀ {n m d : ℕ}, n < C.lastParent+1 → C.floor (n+1) ≤ m →
      (n+1)*d ≤ 2*m → C.floor n ≤ m-d)
    (audit : ∀ n < C.lastParent+1, ∀ k : Fin (C.size n), censusCheck C n k = true)
    (n : ℕ) : n ≤ C.lastParent+1 → ∀ {W : Type*} [Fintype W] (K : SimpleGraph W),
    Fintype.card W = n → K.CliqueFree 3 → C.floor n ≤ K.edgeFinset.card →
    (n=C.lastParent+1 → K.edgeFinset.card=C.finalEdges) →
    ∃ (k : Fin (C.size n)) (f : Fin n ≃ W),
      C.graph n k % 32 = K.edgeFinset.card ∧
      ∀ i j : Fin n, bitAdj (C.graph n k / 32) i j = true ↔ K.Adj (f i) (f j) := by
  classical
  induction n with
  | zero =>
    intro _ W _ K sz _ _ _
    have empty := K.card_edgeFinset_le_card_choose_two
    rw [sz] at empty
    refine ⟨⟨0,C.hasEmpty⟩,Fintype.equivOfCardEq (by simpa using sz.symm),?_,fun i => i.elim0⟩
    rw [show C.graph 0 (⟨0,C.hasEmpty⟩ : Fin (C.size 0)) % 32 = 0 from C.emptyMass]
    exact Nat.eq_zero_of_le_zero empty |>.symm
  | succ n ih =>
    intro small W _ K sz tri enough last
    have hn : n < C.lastParent+1 := by omega
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨z,zmin⟩ := K.exists_minimal_degree_vertex
    have avg : (n+1)*K.degree z ≤ 2*K.edgeFinset.card := by
      have sum := sum_le_sum (s := (univ : Finset W)) (fun i _ => K.minDegree_le_degree i)
      simpa [zmin,sz,K.sum_degrees_eq_twice_card_edges] using sum
    let S := ({z} : Set W)ᶜ
    let H := K.induce S
    have size : Fintype.card S = n := by
      dsimp only [S]
      rw [Fintype.card_compl_set,sz,Fintype.card_unique]
      omega
    have edges : H.edgeFinset.card = K.edgeFinset.card - K.degree z :=
      (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
    have ht : H.CliqueFree 3 := by
      intro c hc
      obtain ⟨x,y,w,xy,xw,yw,_⟩ := SimpleGraph.is3Clique_iff.mp hc
      exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
        (show K.Adj x.val y.val ∧ K.Adj x.val w.val ∧ K.Adj y.val w.val from ⟨xy,xw,yw⟩))
    obtain ⟨k,f,mass,model⟩ := ih (by omega) H size ht
      (edges ▸ floors hn enough avg) (by omega)
    obtain ⟨s,hs,bits⟩ := census_mask (fun i : Fin n => K.Adj z (f i).val)
    let lab : Fin (n+1) → W := Fin.lastCases z (fun i => (f i).val)
    have onto : Function.Surjective lab := by
      intro w
      by_cases zw : w=z
      · exact ⟨Fin.last n,by simp [lab,zw]⟩
      · have ws : w ∈ S := by simpa [S] using zw
        obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
        exact ⟨i.castSucc,by simpa [lab] using congrArg Subtype.val eq⟩
    let e := Equiv.ofBijective lab ((Fintype.bijective_iff_surjective_and_card lab).mpr ⟨onto,by simp [sz]⟩)
    have relation (i j : Fin (n+1)) :
        newAdj (C.graph n k / 32) s n i j = true ↔ K.Adj (lab i) (lab j) := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨b,rfl⟩ | rfl
      · simpa [newAdj,lab,H] using model a b
      · simpa [newAdj,lab,K.adj_comm] using bits a
      · simpa [newAdj,lab] using bits b
      · simp [newAdj,lab]
    let A := univ.filter fun i : Fin n => K.Adj z (f i).val
    let emb := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
    have cover : A.map emb = K.neighborFinset z := by
      ext w
      constructor
      · intro hw
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
        exact (K.mem_neighborFinset z _).mpr (mem_filter.mp hi).2
      · intro hw
        have zw := (K.mem_neighborFinset z w).mp hw
        have ws : w ∈ S := by simpa [S] using zw.ne.symm
        obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
        have same := congrArg Subtype.val eq
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,same ▸ zw⟩,same⟩
    have d : maskDegree n s = K.degree z := by
      have point (i : Fin n) : (s.testBit i.val).toNat = if K.Adj z (f i).val then 1 else 0 := by
        by_cases h : K.Adj z (f i).val
        · simp [h,(bits i).mpr h]
        · have no : s.testBit i.val = false := by simpa using mt (bits i).mp h
          simp [h,no]
      rw [mask_degree_sum]; simp_rw [point]
      rw [sum_boole]
      change A.card = K.degree z
      simpa using congrArg Finset.card cover
    have added : C.graph n k % 32 + maskDegree n s = K.edgeFinset.card := by
      have diff := mass.trans edges
      rw [diff,d,Nat.sub_add_cancel (K.degree_le_card_edgeFinset (v := z))]
    have ind : maskIndependent n (C.graph n k / 32) s = true := by
      apply List.all_eq_true.mpr
      intro i hi
      have ib := List.mem_range.mp hi
      by_cases si : s.testBit i = true
      swap
      · simp [show s.testBit i = false by simpa using si]
      simp only [si,Bool.not_true,Bool.false_or]
      apply List.all_eq_true.mpr
      intro j hj
      have jb := List.mem_range.mp hj
      by_cases sj : s.testBit j = true
      swap
      · simp [show s.testBit j = false by simpa using sj]
      simp only [sj,Bool.not_true,Bool.false_or,Bool.not_eq_true']
      by_contra! yes
      have ij := (model ⟨i,ib⟩ ⟨j,by omega⟩).mp (by simpa using yes)
      exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(bits ⟨i,ib⟩).mp si,(bits ⟨j,by omega⟩).mp sj,ij⟩)
    have can : admits C n (C.graph n k) s = true := by
      simp only [admits,Bool.and_eq_true,decide_eq_true_eq,added]
      exact ⟨⟨enough,fun eq => last (by omega),d ▸ avg⟩,ind⟩
    obtain ⟨h,p,weight,mapped⟩ := census_expand C n k s (audit n hn k) hs can
    refine ⟨h,p.symm.trans e,weight.trans added,fun i j => ?_⟩
    have eq := mapped (p.symm i) (p.symm j)
    rw [p.apply_symm_apply,p.apply_symm_apply] at eq
    rw [← eq]
    exact relation _ _

/-- The four exceptional ten-vertex models in the eighteen-edge census.
Bits are ordered by the larger endpoint and then by the smaller endpoint. -/
def exceptionalAdj (k : Fin 4) (i j : Fin 10) : Bool :=
  let codes : Array ℕ := #[0xc5256590265,0xc5a52590265,0xc9256590265,0xa9a52590265]
  bitAdj codes[k.val]! i j

-- Tags 0 and 1 encode a pentagon coloring and a Wagner embedding.
-- The other tags identify an explicit relabeling of an exceptional model.
private def leafCode (k : Fin 242) : ℕ :=
  let table : Array ℕ := #[
    0x11100,0x10000011100,0x30002241100,0x10000011100,0x10000011100,0x10000011100,0x11000011100,
    0x31002241100,0x11000011100,0x31020241100,0x11000011100,0x11000011100,0x11000011100,0x11000011100,
    0x11000011100,0x1000011100,0x1000011100,0x34020041100,0x34220011100,0x33002241100,0x33022241100,
    0x13002241100,0x11000011100,0x11000011100,0x1000011100,0x1000011100,0x43022211100,0x11000011100,
    0x11000011100,0x1000011100,0x1000011100,0x34002041100,0x34022011100,0x11100011100,0x31102241100,
    0x11100011100,0x31120241100,0x11100011100,0x1100011100,0x1100011100,0x31420041100,0x1100011100,
    0x1100011100,0x34420011100,0x13102241100,0x33122241100,0x13102241100,0x3102241100,0x3102241100,
    0x59216483074,0x23102241100,0x43102241100,0x23102241100,0x59216038472,0x11100011100,0x31122041100,
    0x11100011100,0x1100011100,0x1100011100,0x31420041100,0x1100011100,0x1100011100,0x33120241100,
    0x33122241100,0x13120241100,0x3120241100,0x3120241100,0x947386101,0x23120241100,0x43120241100,
    0x23120241100,0x11100011100,0x1100011100,0x1100011100,0x31420041100,0x1100011100,0x1100011100,
    0x1100011100,0x1100011100,0x100011100,0x100011100,0x30420041100,0x10100011100,0x100011100,
    0x100011100,0x30420041100,0x10100011100,0x10100011100,0x10100011100,0x10100011100,0x22130014400,
    0x23420041100,0x43420041100,0x43420041100,0x33322241100,0x43302241100,0x43302241100,0x23302241100,
    0x43302241100,0x33322241100,0x13322241100,0x769384101,0x43322241100,0x23322241100,0x11302241100,
    0x41302241100,0x22302241100,0x42302241100,0x12302241100,0x44302241100,0x4302241100,0x34302241100,
    0x34302241100,0x11100011100,0x1100011100,0x1100011100,0x43322211100,0x1100011100,0x1100011100,
    0x100011100,0x100011100,0x100011100,0x10100011100,0x11100,0x30002241100,0x10000011100,
    0x10000011100,0x11000011100,0x11000011100,0x11000011100,0x11000011100,0x11000011100,0x1000011100,
    0x1000011100,0x1000011100,0x34220011100,0x13002241100,0x13002241100,0x23002241100,0x641389201,
    0x43002241100,0x11000011100,0x11000011100,0x11000011100,0x11000011100,0x1000011100,0x11000011100,
    0x1000011100,0x1000011100,0x11000011100,0x1000011100,0x1000011100,0x1000011100,0x34002041100,
    0x34020014100,0x11000011100,0x1000011100,0x1000011100,0x11100011100,0x11100011100,0x1100011100,
    0x1100011100,0x1100011100,0x11100011100,0x1100011100,0x1100011100,0x641379201,0x1302241100,
    0x22302241100,0x42302241100,0x641379201,0x12302241100,0x641379201,0x641378201,0x1100011100,
    0x1100011100,0x1100011100,0x10100011100,0x57269483015,0x11010011100,0x11010011100,0x1010011100,
    0x1010011100,0x1010011100,0x11010011100,0x1010011100,0x11110011100,0x31112241100,0x1110011100,
    0x3112241100,0x23112241100,0x23112241100,0x110011100,0x10110011100,0x32112041100,0x10110011100,
    0x32142011100,0x22312241100,0x12312241100,0x32312241100,0x12312241100,0x22312241100,0x11130241100,
    0x1130241100,0x130241100,0x10130241100,0x32132241100,0x11010011100,0x11010011100,0x11010011100,
    0x1010011100,0x11110011100,0x1110011100,0x110011100,0x10110011100,0x32110241100,0x10110011100,
    0x11100,0x10000011100,0x22314400,0x40022314400,0x10022314400,0x1100001100,0x1110001100,
    0x1110001100,0x1110001100,0x110001100,0x110001100,0x33442001100,0x10110001100,0x110001100,
    0x1110001100,0x27349685103,0x11101001100,0x32421001100,0x32411001100,0x43211221100,0x1011001100,
    0x10011001100,0x11011001100,0x1011001100,0x11011001100]
  table[k.val]!

private def leafDigit (k : Fin 242) (i : ℕ) := (leafCode k >>> (4+4*i))%16
private def leafTag (k : Fin 242) := (leafCode k)%16
private def leafColor (k : Fin 242) (i : Fin 10) := Fin.ofNat 5 (leafDigit k i)
private def leafVertex (k : Fin 242) (i : ℕ) := Fin.ofNat 10 (leafDigit k i)
private def leafAdj (k : Fin 242) (i j : Fin 10) := bitAdj (censusAt 10 k / 32) i j
private def leafException (k : Fin 242) := Fin.ofNat 4 (leafTag k - 2)

private def leafValid (k : Fin 242) : Prop :=
  if leafTag k = 0 then
    ∀ i j, leafAdj k i j = true → (SimpleGraph.cycleGraph 5).Adj (leafColor k i) (leafColor k j)
  else if leafTag k = 1 then
    ∀ i j : Fin 8, j ∈ wagnerNeighbors i → leafAdj k (leafVertex k i) (leafVertex k j) = true
  else Function.Injective (fun i : Fin 10 => leafVertex k i) ∧
    ∀ i j, exceptionalAdj (leafException k) i j = leafAdj k (leafVertex k i) (leafVertex k j)

private instance (k : Fin 242) : Decidable (leafValid k) := by unfold leafValid; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem leaves_checked (k : Fin 242) : leafValid k := by
  fin_cases k <;> decide +kernel

private def exceptionalCuts : Fin 4 → CutWindow :=
  ![⟨{0,2,6,7},{1,4,9},0,0⟩,
    ⟨{0,2,6,7},{1,4,8,9},0,0⟩,
    ⟨{0,3,6,7},{1,4,9},0,0⟩,
    ⟨{0,2,5,7},{1,8,9},0,0⟩]

private theorem exceptional_checked (k : Fin 4) :
    let adj := exceptionalAdj k
    let w := exceptionalCuts k
    checkAttachments w univ (presentPairs adj) = true ∧ modelLoss adj w.first + modelLoss adj w.second ≤ 26 := by
  fin_cases k <;> decide +kernel


private theorem valid18 (n : ℕ) (h : n < 10) (k : Fin (census18.size n)) :
    censusCheck census18 n k = true := by
  interval_cases n
  · exact level18_0 k
  · exact level18_1 k
  · exact level18_2 k
  · exact level18_3 k
  · exact level18_4 k
  · exact level18_5 k
  · exact level18_6 k
  · exact level18_7 k
  · exact level18_8 k
  · exact level18_9 k

private theorem valid23 (n : ℕ) (h : n < 11) (k : Fin (census23.size n)) :
    censusCheck census23 n k = true := by
  interval_cases n
  · exact level23_0 k
  · exact level23_1 k
  · exact level23_2 k
  · exact level23_3 k
  · exact level23_4 k
  · exact level23_5 k
  · exact level23_6 k
  · exact level23_7 k
  · exact level23_8 k
  · exact level23_9 k
  · exact level23_10 k

private theorem valid24 (n : ℕ) (h : n < 11) (k : Fin (census24.size n)) :
    censusCheck census24 n k = true := by
  interval_cases n
  · exact level24_0 k
  · exact level24_1 k
  · exact level24_2 k
  · exact level24_3 k
  · exact level24_4 k
  · exact level24_5 k
  · exact level24_6 k
  · exact level24_7 k
  · exact level24_8 k
  · exact level24_9 k
  · exact level24_10 k

set_option maxRecDepth 16000 in
/-- Every triangle-free ten-vertex graph with eighteen edges admits a
pentagon homomorphism, contains the Wagner graph, or is isomorphic to one
of the four explicit exceptional models. -/
theorem eighteen_residual_classification (ht : G.CliqueFree 3) (hn : Fintype.card V = 10)
    (he : G.edgeFinset.card = 18) :
    Nonempty (G →g SimpleGraph.cycleGraph 5) ∨ ContainsWagner G ∨
    ∃ (k : Fin 4) (f : Fin 10 ≃ V), ∀ i j, exceptionalAdj k i j = true ↔ G.Adj (f i) (f j) := by
  classical
  obtain ⟨k,f,_,model⟩ := census_complete census18 floor18_delete valid18 10 (by decide) G hn ht
    (by rw [he]; decide) (fun _ => he)
  change Fin 242 at k
  have ok : leafValid k := leaves_checked k
  change ∀ i j, leafAdj k i j = true ↔ G.Adj (f i) (f j) at model
  unfold leafValid at ok
  by_cases hom : leafTag k = 0
  · rw [if_pos hom] at ok
    refine Or.inl ⟨⟨fun x => leafColor k (f.symm x),?_⟩⟩
    intro x y edge
    apply ok
    apply (model _ _).mpr
    simpa using edge
  rw [if_neg hom] at ok
  by_cases wagner : leafTag k = 1
  · rw [if_pos wagner] at ok
    exact Or.inr (Or.inl ⟨fun i => f (leafVertex k i),fun i j edge => (model _ _).mp (ok i j edge)⟩)
  rw [if_neg wagner] at ok
  let p := Equiv.ofBijective (fun i : Fin 10 => leafVertex k i)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ok.1,rfl⟩)
  refine Or.inr (Or.inr ⟨leafException k,p.trans f,fun i j => ?_⟩)
  rw [ok.2]
  exact model _ _

/-- A vertex of degree eleven gives a cut losing at most seventeen edges
in every triangle-free graph on twenty-two vertices. -/
theorem degree_eleven_complete (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 11) : ∃ c, loss G c ≤ 34 := by
  classical
  let R := (G.neighborFinset v)ᶜ.erase v
  let H := G.comap (Subtype.val : R → V)
  by_cases he : H.edgeFinset.card = 18
  swap
  · exact degree_eleven_except_eighteen G ht hn v dv he
  have ten : Fintype.card R = 10 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 10
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  rcases eighteen_residual_classification H (induced_tri G ht R) ten he with hom | core | ⟨k,f,model⟩
  · exact degree_eleven_pentagon_hom G ht hn v dv hom
  · exact degree_eleven_wagner G ht hn v dv core
  · obtain ⟨checks,internal⟩ := exceptional_checked k
    exact degree_eleven_checked_model G ht v dv f (exceptionalAdj k) model (exceptionalCuts k) checks internal

/-- Thus an obstruction to the seventeen-edge bound on twenty-two vertices
has maximum degree at most ten. -/
theorem high_degree_eleven_22 (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (large : 11 ≤ G.degree v) : ∃ c, loss G c ≤ 34 := by
  by_cases eq : G.degree v = 11
  · exact degree_eleven_complete G ht hn v eq
  · exact high_degree_22 G ht hn v (by omega)

/-- A degree-ten root has eleven vertices outside its closed neighborhood.
At 27 residual edges a bipartition is missing at most three cross edges,
and optimizing its extension loses at most fifteen edges. -/
theorem degree_ten_dense (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    27 ≤ H.edgeFinset.card → ∃ c, loss G c ≤ 30 := by
  classical
  intro R H edges
  have sz : R.card = 11 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  obtain ⟨d,proper⟩ := dense_eleven_bipartite H (induced_tri G ht R) (by rwa [Fintype.card_coe]) edges
  obtain ⟨P,Q,parts,dis,pi,qi⟩ := lift_parts G R d proper
  have cross := rect_partition G P Q dis (rect_independent G P pi) (rect_independent G Q qi)
  rw [parts,induced_rect] at cross
  change 2*H.edgeFinset.card = _ at cross
  have sizes := card_union_of_disjoint dis
  rw [parts,sz] at sizes
  have prod (a b : ℕ) (h : a+b=11) : a*b ≤ 30 := by
    have ha : a ≤ 11 := by omega
    interval_cases a <;> simp_all <;> omega
  have cap := prod _ _ sizes.symm
  obtain ⟨c,hc⟩ := three_hole_extension G ht v P Q parts dis pi qi (by omega)
  exact ⟨c,by omega⟩

/-- A bipartite eleven-vertex residual already suffices at 25 edges:
there are at most five holes and the smaller part has size at most five. -/
theorem degree_ten_bipartite_ge_twentyfive (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    25 ≤ H.edgeFinset.card → H.Colorable 2 → ∃ c, loss G c ≤ 32 := by
  classical
  intro R H edges bip
  have sz : R.card = 11 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  let d : H.Coloring Bool := bip.toColoring (by decide)
  obtain ⟨P,Q,parts,dis,pi,qi⟩ := lift_parts G R d (fun _ _ => d.valid)
  have cross := rect_partition G P Q dis (rect_independent G P pi) (rect_independent G Q qi)
  rw [parts,induced_rect] at cross
  change 2*H.edgeFinset.card = _ at cross
  have sizes := card_union_of_disjoint dis
  rw [parts,sz] at sizes
  have prod (a b : ℕ) (h : a+b=11) : a*b ≤ 30 := by
    have ha : a ≤ 11 := by omega
    interval_cases a <;> simp_all <;> omega
  have cap := prod _ _ sizes.symm
  have miss := count_holes G P Q
  by_cases small : Q.card ≤ 5
  · exact five_hole_cut G ht v (by omega) P Q parts dis pi qi small (by omega)
  have flipped := count_holes G Q P
  rw [rect_symm G Q P,Nat.mul_comm Q.card P.card] at flipped
  exact five_hole_cut G ht v (by omega) Q P (by rwa [union_comm]) dis.symm qi pi (by omega) (by omega)

/-- With 25 edges on eleven vertices some edge has endpoint degrees
summing to at least ten. The discrete tangent at degrees four and five
bounds the second degree moment from below. -/
private theorem eleven_near_pair (hn : Fintype.card V = 11) (he : 25 ≤ G.edgeFinset.card) :
    ∃ a b, G.Adj a b ∧ 10 ≤ G.degree a + G.degree b := by
  classical
  by_contra! no
  have up := (edge_sum_moment G (k := 9) no).2
  have tangent (d : ℕ) : 9*d ≤ d*d+20 := by
    by_cases lo : d ≤ 4
    · interval_cases d <;> decide
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ d by omega)
    nlinarith
  have lower := sum_le_sum (s := (univ : Finset V)) (fun x _ => tangent (G.degree x))
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul,hn] at lower
  rw [G.sum_degrees_eq_twice_card_edges] at up lower
  omega

/-- Move one marked vertex across a bipartition and put the extra
vertex on the vacated side. Only one of its two edges stays there. -/
private theorem defect_swap_extension (ht : G.CliqueFree 3) (v z t : V) (P Q : Finset V)
    (parts : insert z (P ∪ Q) = (G.neighborFinset v)ᶜ.erase v) (fresh : z ∉ P ∪ Q)
    (dis : Disjoint P Q) (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y)
    (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (two : (G.neighborFinset z ∩ Q).card = 2)
    (hit : t ∈ G.neighborFinset z ∩ Q) :
    ∃ c, loss G c ≤ 2*(1+(P.card-(G.neighborFinset z ∩ P).card)) +
      2*∑ x ∈ G.neighborFinset v, splitTerm G (insert z (Q.erase t)) (insert t P) true x := by
  classical
  have zq : z ∉ Q := fun h => fresh (mem_union_right _ h)
  have zp : z ∉ P := fun h => fresh (mem_union_left _ h)
  obtain ⟨zt,tq⟩ := mem_inter.mp hit
  have tp : t ∉ P := fun h => disjoint_left.mp dis h tq
  have ztne := ((G.mem_neighborFinset z t).mp zt).ne
  have sub := erase_subset t Q
  have base : Q.erase t ∪ insert t P = P ∪ Q := by
    rw [union_insert,← insert_union,insert_erase tq,union_comm]
  have cover : insert z (Q.erase t) ∪ insert t P = (G.neighborFinset v)ᶜ.erase v := by
    rwa [insert_union,base]
  have dj : Disjoint (insert z (Q.erase t)) (insert t P) := by
    apply disjoint_insert_left.mpr
    exact ⟨by simpa [ztne] using zp, disjoint_insert_right.mpr ⟨notMem_erase _ _,dis.symm.mono_left sub⟩⟩
  have zin : G.neighborFinset z ∩ Q.erase t = (G.neighborFinset z ∩ Q).erase t := by
    ext i; simp only [mem_inter,mem_erase]; tauto
  have zr : rect G {z} (Q.erase t) = 1 := by
    simp [rect,arc_on,zin,card_erase_of_mem hit,two]
  have first := rect_union_square G {z} (Q.erase t) (disjoint_singleton_left.mpr (fun h => zq (sub h)))
  rw [singleton_union,zr,show rect G {z} {z}=0 by simp [rect,arc],
    rect_independent G _ (fun i hi j hj => qi i (sub hi) j (sub hj))] at first
  have row : rect G {t} P ≤ P.card - (G.neighborFinset z ∩ P).card := by
    simp only [rect,sum_singleton,arc_on]
    rw [← card_sdiff_of_subset (show G.neighborFinset z ∩ P ⊆ P from inter_subset_right)]
    apply card_le_card
    intro i hi
    obtain ⟨ti,ip⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨ip,fun g => ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset z t).mp zt,(G.mem_neighborFinset z i).mp (mem_inter.mp g).1,
        (G.mem_neighborFinset t i).mp ti⟩)⟩
  have second := rect_union_square G {t} P (disjoint_singleton_left.mpr tp)
  rw [singleton_union,show rect G {t} {t}=0 by simp [rect,arc],rect_independent G P pi] at second
  obtain ⟨c,h⟩ := split_extension G ht v _ _ cover dj true
  exact ⟨c,by omega⟩

/-- In a complete bipartite core missing a two-by-two rectangle, move
one vertex of that rectangle in each direction in two separate cuts. -/
private theorem two_by_two_swaps (ht : G.CliqueFree 3) (v z : V) (dv : G.degree v = 10)
    (P Q : Finset V) (parts : insert z (P ∪ Q) = (G.neighborFinset v)ᶜ.erase v)
    (fresh : z ∉ P ∪ Q) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (a2 : (G.neighborFinset z ∩ P).card = 2) (b2 : (G.neighborFinset z ∩ Q).card = 2)
    (sizes : P.card+Q.card = 10) (few : (holes G P Q).card ≤ 4) : ∃ c, loss G c ≤ 28 := by
  classical
  let A := G.neighborFinset z ∩ P
  let B := G.neighborFinset z ∩ Q
  change A.card = 2 at a2
  change B.card = 2 at b2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have block : A ×ˢ B = holes G P Q := eq_of_subset_of_card_le (attachment_holes G ht P Q z)
    (by rw [card_product,a2,b2]; exact few)
  have point (x : V) : splitTerm G (insert z (Q.erase b)) (insert b P) true x +
      splitTerm G (insert z (P.erase a)) (insert a Q) true x ≤ 2 := by
    let N := G.neighborFinset x
    let n (S : Finset V) := (N ∩ S).card
    let mark (t : V) := if t ∈ N then 1 else 0
    have ins (t : V) (S : Finset V) : n (insert t S) ≤ mark t + n S := by
      by_cases hit : t ∈ N
      · have h : N ∩ insert t S = insert t (N ∩ S) := by ext i; simp; grind
        simpa [n,h,mark,hit,add_comm] using card_insert_le t (N ∩ S)
      · have h : N ∩ insert t S = N ∩ S := by ext i; simp; grind
        simp [n,h,mark,hit]
    have erase (S : Finset V) (t : V) : n (S.erase t) ≤ n S :=
      card_le_card (inter_subset_inter (Subset.rfl) (erase_subset _ _))
    have mark_le (t : V) : mark t ≤ 1 := by simp [mark]; split <;> decide
    have separate (t : V) (zt : t ∈ G.neighborFinset z) : mark z + mark t ≤ 1 := by
      by_cases xz : z ∈ N
      · have out : t ∉ N := fun xt => ht _ (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨(G.mem_neighborFinset x z).mp xz,(G.mem_neighborFinset x t).mp xt,(G.mem_neighborFinset z t).mp zt⟩)
        simp [mark,xz,out]
      · simpa [mark,xz] using mark_le t
    have az := separate a (mem_inter.mp ha).1
    have bz := separate b (mem_inter.mp hb).1
    have l := ins z (Q.erase b)
    have r := ins z (P.erase a)
    have l' := ins b P
    have r' := ins a Q
    simp only [splitTerm,if_true,zero_add]
    change min (n (insert z (Q.erase b))) (1+n (insert b P)) +
      min (n (insert z (P.erase a))) (1+n (insert a Q)) ≤ 2
    by_cases po : n P = 0
    · have := erase P a
      omega
    by_cases qo : n Q = 0
    · have := erase Q b
      omega
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < n P by omega)
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < n Q by omega)
    have missing := attachment_holes G ht P Q x
    rw [← block] at missing
    have inA (i) (hi : i ∈ N ∩ P) : i ∈ A := (mem_product.mp (missing (show (i,q) ∈ (N ∩ P) ×ˢ (N ∩ Q) from mem_product.mpr ⟨hi,hq⟩))).1
    have inB (j) (hj : j ∈ N ∩ Q) : j ∈ B := (mem_product.mp (missing (show (p,j) ∈ (N ∩ P) ×ˢ (N ∩ Q) from mem_product.mpr ⟨hp,hj⟩))).2
    have no : z ∉ N := fun xz => ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset x z).mp xz,(G.mem_neighborFinset x p).mp (mem_inter.mp hp).1,
        (G.mem_neighborFinset z p).mp (mem_inter.mp (inA p hp)).1⟩)
    have mz : mark z = 0 := if_neg no
    have one (S T : Finset V) (t : V) (hit : t ∈ T) (sz : T.card=2) (sub : N ∩ S ⊆ T) :
        n (S.erase t) ≤ 1 := by
      have h : N ∩ S.erase t ⊆ T.erase t := by
        intro i hi
        obtain ⟨ni,si⟩ := mem_inter.mp hi
        exact mem_erase.mpr ⟨(mem_erase.mp si).1,sub (mem_inter.mpr ⟨ni,(mem_erase.mp si).2⟩)⟩
      simpa [n,card_erase_of_mem hit,sz] using card_le_card h
    have la := one P A a ha a2 (fun _ => inA _)
    have lb := one Q B b hb b2 (fun _ => inB _)
    omega
  obtain ⟨c,h⟩ := defect_swap_extension G ht v z b P Q parts fresh dis pi qi b2 hb
  obtain ⟨d,k⟩ := defect_swap_extension G ht v z a Q P (by simpa [union_comm Q P] using parts)
    (by simpa [union_comm Q P] using fresh) dis.symm qi pi a2 ha
  rw [show (G.neighborFinset z ∩ P).card = 2 from a2] at h
  rw [show (G.neighborFinset z ∩ Q).card = 2 from b2] at k
  have total := sum_le_sum (s := G.neighborFinset v) (fun x _ => point x)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,dv] at total
  have pa := card_le_card (show A ⊆ P from inter_subset_right)
  have qb := card_le_card (show B ⊆ Q from inter_subset_right)
  by_contra! bad
  have := bad c
  have := bad d
  omega

/-- For a root of degree ten, 25 residual edges suffice. A nonbipartite
residual has an edge whose endpoints see all but one vertex. In the two
resulting parts the extra vertex has a single neighbor on one side, or
it gives the two-by-two rectangle treated by the pair of swap cuts. -/
theorem degree_ten_residual_ge_twentyfive (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    25 ≤ H.edgeFinset.card → ∃ c, loss G c ≤ 32 := by
  classical
  intro R H edges
  have sz : R.card = 11 := by
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  have pair := eleven_near_pair H (by simpa using sz) edges
  rcases almost_spanning_pair_split G ht R (k := 10) sz pair with bip |
    ⟨z,P,Q,parts,fresh,dis,pi,qi,a0,b0,sizes,decomp⟩
  · obtain ⟨c,h⟩ := degree_ten_bipartite_ge_twentyfive G ht hn v dv edges bip
    exact ⟨c,by omega⟩
  let A := G.neighborFinset z ∩ P
  let B := G.neighborFinset z ∩ Q
  change 0 < A.card at a0
  change 0 < B.card at b0
  change rect G R R = 2*(rect G P Q + A.card + B.card) at decomp
  have total : rect G R R = 2*H.edgeFinset.card := induced_rect G R
  have cap (a b : ℕ) (h : a+b=10) : a*b ≤ 25 := by
    have ha : a ≤ 10 := by omega
    interval_cases a <;> simp_all <;> omega
  have prod := cap _ _ sizes
  have count := count_holes G P Q
  have reverse := count_holes G Q P
  rw [rect_symm G Q P,Nat.mul_comm Q.card P.card] at reverse
  have block := card_le_card (attachment_holes G ht P Q z)
  rw [card_product] at block
  change A.card*B.card ≤ _ at block
  by_cases a : A.card = 1
  · apply single_defect_cut G ht v z (limit := 16) (by omega) P Q parts fresh dis pi qi a
    change (holes G P Q).card ≤ B.card + 1
    omega
  by_cases b : B.card = 1
  · apply single_defect_cut G ht v z (limit := 16) (by omega) Q P (by simpa [union_comm Q P] using parts)
      (by simpa [union_comm Q P] using fresh) dis.symm qi pi b
    change (holes G Q P).card ≤ A.card + 1
    omega
  have ab : A.card*B.card ≤ A.card+B.card := by omega
  have h₁ := Nat.mul_le_mul_left A.card (show 2 ≤ B.card by omega)
  have h₂ := Nat.mul_le_mul_right B.card (show 2 ≤ A.card by omega)
  have eq : A.card = B.card := by omega
  have le : A.card*A.card ≤ A.card*2 := by simpa only [← eq,two_mul,Nat.mul_two] using ab
  have a2 : A.card = 2 := by have := Nat.le_of_mul_le_mul_left le a0; omega
  have b2 : B.card = 2 := by omega
  obtain ⟨c,hc⟩ := two_by_two_swaps G ht v z dv P Q parts fresh dis pi qi a2 b2 sizes (by omega)
  exact ⟨c,by omega⟩

/-- Sparse residuals are handled by the neighborhood cut itself. -/
theorem degree_ten_outer_ranges (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    (H.edgeFinset.card ≤ 17 ∨ 25 ≤ H.edgeFinset.card) → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H regime
  rcases regime with small | large
  · have e : rect G R R = 2*H.edgeFinset.card := induced_rect G R
    exact sparse_root G ht v (show rect G R R ≤ 34 by omega)
  obtain ⟨c,hc⟩ := degree_ten_residual_ge_twentyfive G ht hn v dv large
  exact ⟨c,by omega⟩


-- Each entry gives the maximum combined attachment cost (three bits),
-- number of cuts (two bits), and their eleven-bit masks.
private def cutRecord24 (k : Fin 124) : ℕ :=
  let entries : Array ℕ := #[
    0x60f32,0x60f32,0x60f32,0x3868333,0x3950d2,0x370d2,0x3868333,0x3950d2,
    0x60f32,0x70f32,0x3950d2,0x8630d3,0x864732,0x64732,0x3c986c33c,0x2064732,
    0x60f32,0x60f32,0x60f32,0x68732,0x370d2,0x7970d3,0x3950d2,0x60f32,
    0x60f32,0x70f32,0x60f32,0x390f33,0x1370d2,0x970d2,0x7970d3,0x8630d3,
    0x64732,0x60f32,0x70f32,0x30f32,0x792733,0x2c670d3,0x970d2,0x7970d3,
    0x7970d3,0x7970d3,0x18670d3,0x7970d3,0x8630d3,0x60f32,0x792733,0x60f32,
    0x2c670d3,0x2c670d3,0x60f32,0xe050d2,0x70732,0x958d2,0x338d2,0x338d2,
    0xb38d2,0x1c63c53,0x64732,0x1c64332,0x190733,0x3970d2,0x970d2,0x10938d2,
    0x792733,0x3950d2,0x2c670d3,0x390e33,0x3978d3,0x1178d2,0x1170d2,0xc638d3,
    0xc638d3,0x2394e33,0x1c64733,0xc638d3,0x39d0d3,0x3970d2,0x3970d2,0xc638d3,
    0xc638d3,0xc638d3,0x8618d3,0x8618d3,0x190733,0xb78d2,0x1978d2,0x3978d3,
    0x958d2,0x3978d3,0x958d2,0x338d2,0x938d2,0x1c64333,0x1c63c53,0x1c63c53,
    0x3968d3,0x938d2,0x1c670d3,0x938d2,0x1c670d3,0x1c64333,0x4618d3,0x64732,
    0xe638d3,0x2396333,0xc6c333,0xc66733,0x390732,0x390c12,0x6038d2,0x934d2,
    0x1a63cd3,0x21994d3,0xa61cd3,0x36332,0xa66333,0x1993b13,0x664cd3,0x991b13,
    0x9964d3,0x190332,0x662cd3,0x665333]
  entries[k.val]!

private def cutRecord23 (k : Fin 282) : ℕ :=
  let entries : Array ℕ := #[
    0x60732,0x60f32,0x3868333,0x60f32,0x3868333,0x3868333,0x60732,0x60f32,
    0x60f32,0x60f32,0x370d2,0x60f32,0x370d2,0xb70d2,0x3950d2,0x60f32,
    0x370d2,0x60f32,0x60f32,0x60f32,0x60f32,0x370d2,0x60f32,0x60f32,
    0x3970d3,0x30f32,0x794733,0xb70d2,0x60f32,0x970d2,0x21870d2,0x60f32,
    0xb30d2,0x864732,0x64732,0x1e670d3,0x3c9e660dc,0x8630d3,0x864732,0x1864733,
    0xc31e03cdc,0x2064f32,0x2064732,0x60732,0x60f32,0x60f32,0x370d2,0x7970d3,
    0x3930d2,0x30f32,0x30f32,0x60f32,0x60f32,0x60f32,0x60f32,0x370d2,
    0x60f32,0x60f32,0x3970d3,0x30f32,0x30f32,0x792b33,0xb70d2,0x970d2,
    0xb70d2,0x7970d3,0x60f32,0x60f32,0x60f32,0x1c670d3,0x2170d2,0x7970d3,
    0x60f32,0x60f32,0x60f32,0x60f32,0x60f32,0x7970d3,0xb30d2,0x64732,
    0x2370d2,0x8630d3,0x864732,0x60f32,0x60f32,0x60f32,0x60f32,0x60f32,
    0x60f32,0x60f32,0x7970d3,0x7970d3,0x60f32,0x794052,0x7970d3,0x8630d3,
    0xe030d2,0x3c98630dc,0x8630d3,0x3ca865c1c,0x60f32,0x28660d3,0x2c670d3,0x2828732,
    0x7940d2,0x60f32,0x28660d3,0xe050d2,0x7940d2,0x6940d2,0x50306673b,0x60732,
    0x378d2,0x97852,0x97852,0x978d2,0x97852,0x70732,0x938d2,0x970d2,
    0x970d2,0x1970d2,0x970d2,0x970d2,0x938d2,0x938d2,0x20970d2,0x338d2,
    0x1c64733,0x938d2,0x930d2,0x338d2,0x938d2,0x938d2,0x938d2,0x938d2,
    0x1c64333,0x1c64333,0x938d2,0x1c64332,0x30732,0x1170d2,0x3978d3,0x190733,
    0x3970d2,0x970d2,0x3970d2,0x970d2,0x3970d2,0x1970d2,0x970d2,0x3930d2,
    0x938d2,0x938d2,0x1868632,0x390e33,0x1138d2,0x1138d2,0x3978d3,0x3170d2,
    0x3978d3,0x390e33,0x3070d2,0x1170d2,0x3978d3,0x3970d3,0x393112,0x1158d2,
    0x1338d2,0x1338d2,0x7038d2,0x18e38d3,0x1864733,0x1c64733,0x64732,0x970d2,
    0x3970d2,0x970d2,0x938d2,0x938d2,0x938d2,0x938d2,0x1864733,0x1c64332,
    0x8618d3,0x66632,0x8618d3,0x8618d3,0xc66332,0x190733,0x978d2,0x1978d2,
    0x978d2,0x1978d2,0x338d2,0xb38d2,0x1c67c93,0x1c68333,0x1c68733,0x938d2,
    0x1e670d3,0x1e678d3,0x1c68733,0x23978d3,0x938d2,0x1c68333,0x338d2,0x1c64333,
    0x938d2,0x1c63c53,0x1c64333,0x1c63c53,0x1c64333,0x1c64333,0x1c64332,0x1c64333,
    0x3958d3,0x392212,0x938d2,0x938d2,0x938d2,0x1c670d3,0x938d2,0x11038d2,
    0x30732,0x3938d3,0x938d2,0x60732,0x3938d3,0x3938d3,0x1c68333,0x938d2,
    0x394333,0x3938d3,0x938d2,0x3978d3,0x3968d3,0x3938d3,0x938d2,0x3930d2,
    0x3930d2,0x1c64333,0xb18d2,0x4618d3,0x4618d3,0xc64733,0x464732,0xe658d3,
    0xc648d3,0xc648d3,0x464732,0xe638d3,0xc64733,0xc62092,0xc66332,0x358d2,
    0x32732,0xc6a333,0x62732,0xe658d3,0x1396333,0xc6a333,0x62732,0x390c12,
    0x6038d2,0x39a8d3,0x3938d3,0x394733,0x3938d3,0x394533,0x3968d3,0x1938d2,
    0x4608d2,0x1934d2,0xa66332,0x91cd2,0xe62333,0x1196333,0xe62333,0x665332,
    0x665332,0x994cd2]
  entries[k.val]!

private def cutCount (r : ℕ) := (r >>> 3) % 4
private def cutCharge (r : ℕ) := r % 8
private def recordCuts (r : ℕ) (j : Fin (cutCount r)) : Finset (Fin 11) :=
  univ.filter (fun i => r.testBit (5+11*j.val+i.val))

private def residualAdj (C : CensusSpec) (k : ℕ) (i j : Fin 11) := bitAdj (C.graph 11 k / 32) i j

private def familyCharge {n t : ℕ} (cuts : Fin t → Finset (Fin n)) (S : Finset (Fin n)) :=
  ∑ j, attachmentCost S (cuts j)

private theorem familyCharge_mono {n t : ℕ} (cuts : Fin t → Finset (Fin n)) {A S : Finset (Fin n)}
    (sub : A ⊆ S) : familyCharge cuts A ≤ familyCharge cuts S := by
  apply sum_le_sum
  intro i _
  apply min_le_min
  · exact card_le_card (inter_subset_inter_right sub)
  · exact Nat.add_le_add_left (card_le_card (inter_subset_inter_right sub)) _

private def checkedRecord (C : CensusSpec) (k r : ℕ) : Prop :=
  checkCharge (familyCharge (recordCuts r)) (cutCharge r) univ (presentPairs (residualAdj C k)) = true ∧
  (∑ j, modelLoss (residualAdj C k) (recordCuts r j)) + 2*(10*cutCharge r) < cutCount r*36

private instance (C : CensusSpec) (k r : ℕ) : Decidable (checkedRecord C k r) := by
  unfold checkedRecord
  infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 24000 in
private theorem all_cuts24 (k : Fin 124) : checkedRecord census24 k (cutRecord24 k) := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 24000 in
private theorem all_cuts23 (k : Fin 282) : checkedRecord census23 k (cutRecord23 k) := by
  fin_cases k <;> decide +kernel

private theorem extend_checked_record (ht : G.CliqueFree 3) (v : V) (dv : G.degree v = 10)
    (C : CensusSpec) (k r : ℕ) (ok : checkedRecord C k r) :
    let R := (G.neighborFinset v)ᶜ.erase v
    ∀ f : Fin 11 ≃ R, (∀ i j, residualAdj C k i j = true ↔ G.Adj (f i).val (f j).val) →
      ∃ c, loss G c ≤ 34 := by
  classical
  intro R f model
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
  have cover : univ.map e = R := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      exact (f i).property
    · intro hy
      obtain ⟨i,hi⟩ := f.surjective ⟨y,hy⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  apply cut_family_certificate G ht v e cover (residualAdj C k) model (recordCuts r) (cutCharge r) 17
  · intro A ind
    apply checked_charge _ _ (fun sub => familyCharge_mono (recordCuts r) sub) A univ
      (presentPairs (residualAdj C k)) (subset_univ _) _ ok.1
    intro pair member hi hj
    obtain ⟨i,_,row⟩ := List.mem_flatMap.mp member
    obtain ⟨j,incl,rfl⟩ := List.mem_map.mp row
    have yes := (List.mem_filter.mp incl).2
    simp only [Bool.and_eq_true] at yes
    exact Bool.noConfusion (yes.2.symm.trans (ind i hi j hj))
  · rw [dv]
    exact ok.2

set_option maxRecDepth 24000 in
/-- For degree ten and exactly 24 residual edges, every eleven-vertex
residual occurs in the checked census. Its two or three recorded cuts
give a cut of the full graph losing at most seventeen edges. -/
theorem degree_ten_twentyfour (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 24 → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H he
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  obtain ⟨k,f,_,model⟩ := census_complete census24 floor24_delete valid24 11 (by decide) H sz
    (induced_tri G ht R) he.ge (fun _ => he)
  change Fin 124 at k
  exact extend_checked_record G ht v dv census24 k _ (all_cuts24 k) f model

set_option maxRecDepth 24000 in
/-- For degree ten and exactly 23 residual edges, every eleven-vertex
residual occurs in the checked census. Its two or three recorded cuts
give a cut of the full graph losing at most seventeen edges. -/
theorem degree_ten_twentythree (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 23 → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H he
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  obtain ⟨k,f,_,model⟩ := census_complete census23 floor23_delete valid23 11 (by decide) H sz
    (induced_tri G ht R) he.ge (fun _ => he)
  change Fin 282 at k
  exact extend_checked_record G ht v dv census23 k _ (all_cuts23 k) f model

/-- For a degree-ten root, it now suffices to handle the six residual
edge counts from eighteen to twenty-three. -/
theorem degree_ten_outside_middle (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    (H.edgeFinset.card ≤ 17 ∨ 24 ≤ H.edgeFinset.card) → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H regime
  by_cases he : H.edgeFinset.card = 24
  · exact degree_ten_twentyfour G ht hn v dv he
  exact degree_ten_outer_ranges G ht hn v dv (by
    change H.edgeFinset.card ≤ 17 ∨ 25 ≤ H.edgeFinset.card
    omega)

/-- All residuals with at least twenty-three edges satisfy the deletion
bound. Together with the sparse neighborhood cut this leaves eighteen
through twenty-two residual edges for a degree-ten root. -/
theorem degree_ten_residual_ge_twentythree (ht : G.CliqueFree 3) (hn : Fintype.card V = 22)
    (v : V) (dv : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    23 ≤ H.edgeFinset.card → ∃ c, loss G c ≤ 34 := by
  classical
  intro R H edges
  by_cases he : H.edgeFinset.card = 23
  · exact degree_ten_twentythree G ht hn v dv he
  apply degree_ten_outside_middle G ht hn v dv
  right
  change 24 ≤ H.edgeFinset.card
  omega

end DenseNeighborhoodCut

#print axioms DenseNeighborhoodCut.neighborhood_identity
#print axioms DenseNeighborhoodCut.score_certificate
#print axioms DenseNeighborhoodCut.dense22
#print axioms DenseNeighborhoodCut.min_degree22
#print axioms DenseNeighborhoodCut.at_least_99
#print axioms DenseNeighborhoodCut.exactly_98
#print axioms DenseNeighborhoodCut.at_least_98
#print axioms DenseNeighborhoodCut.fin22

#print axioms DenseNeighborhoodCut.independent_identity
#print axioms DenseNeighborhoodCut.exactly_97
#print axioms DenseNeighborhoodCut.at_least_97
#print axioms DenseNeighborhoodCut.fin22_from_97
#print axioms DenseNeighborhoodCut.cut_identity
#print axioms DenseNeighborhoodCut.exactly_96
#print axioms DenseNeighborhoodCut.fin22_from_96
#print axioms DenseNeighborhoodCut.dense_nine_bipartite
#print axioms DenseNeighborhoodCut.high_degree_22
#print axioms DenseNeighborhoodCut.fin22_high_degree
#print axioms DenseNeighborhoodCut.best_extension
#print axioms DenseNeighborhoodCut.residual_threshold
#print axioms DenseNeighborhoodCut.dense_ten_bipartite
#print axioms DenseNeighborhoodCut.degree_eleven_residual
#print axioms DenseNeighborhoodCut.maximal_attachment
#print axioms DenseNeighborhoodCut.degree_eleven_masks
#print axioms DenseNeighborhoodCut.thin_attachment_extension

#print axioms DenseNeighborhoodCut.degree_eleven_bipartite_21

#print axioms DenseNeighborhoodCut.degree_eleven_all_21

#print axioms DenseNeighborhoodCut.degree_eleven_regular_residual
#print axioms DenseNeighborhoodCut.degree_eleven_twenty_cover

#print axioms DenseNeighborhoodCut.degree_eleven_bipartite_ge_twenty

#print axioms DenseNeighborhoodCut.degree_eleven_residual_ge_twenty

#print axioms DenseNeighborhoodCut.degree_eleven_bipartite_ge_nineteen

#print axioms DenseNeighborhoodCut.nineteen_no_pair_degrees

#print axioms DenseNeighborhoodCut.degree_eleven_nineteen_cover

#print axioms DenseNeighborhoodCut.degree_eleven_nineteen_patterns

#print axioms DenseNeighborhoodCut.degree_eleven_all_nineteen
#print axioms DenseNeighborhoodCut.degree_eleven_except_eighteen

#print axioms DenseNeighborhoodCut.degree_eleven_eighteen_switches
#print axioms DenseNeighborhoodCut.degree_eleven_sparse
#print axioms DenseNeighborhoodCut.degree_eleven_four_attachments
#print axioms DenseNeighborhoodCut.degree_eleven_few_independent_fours

#print axioms DenseNeighborhoodCut.degree_eleven_bipartite_residual

#print axioms DenseNeighborhoodCut.dense_ten_pentagon

#print axioms DenseNeighborhoodCut.pentagon_profile

#print axioms DenseNeighborhoodCut.degree_eleven_pentagon_residual

#print axioms DenseNeighborhoodCut.pentagon_three_retraction

#print axioms DenseNeighborhoodCut.two_cut_certificate

#print axioms DenseNeighborhoodCut.degree_eleven_pentagon_double

#print axioms DenseNeighborhoodCut.degree_eleven_balanced_pentagon

#print axioms DenseNeighborhoodCut.degree_eleven_uneven_pentagon

#print axioms DenseNeighborhoodCut.degree_eleven_pentagon_capacity
#print axioms DenseNeighborhoodCut.degree_eleven_pentagon_two_singletons

#print axioms DenseNeighborhoodCut.degree_eleven_pentagon_hom
#print axioms DenseNeighborhoodCut.degree_eleven_exterior_obstruction

#print axioms DenseNeighborhoodCut.degree_eleven_wagner
#print axioms DenseNeighborhoodCut.pentagon_four_alternatives
#print axioms DenseNeighborhoodCut.degree_eleven_exterior_four
#print axioms DenseNeighborhoodCut.degree_eleven_exterior_five_or_six

#print axioms DenseNeighborhoodCut.eighteen_residual_classification
#print axioms DenseNeighborhoodCut.degree_eleven_complete
#print axioms DenseNeighborhoodCut.high_degree_eleven_22

#print axioms DenseNeighborhoodCut.dense_eleven_bipartite
#print axioms DenseNeighborhoodCut.degree_ten_dense
#print axioms DenseNeighborhoodCut.degree_ten_bipartite_ge_twentyfive
#print axioms DenseNeighborhoodCut.degree_ten_outer_ranges
#print axioms DenseNeighborhoodCut.degree_ten_residual_ge_twentyfive

#print axioms DenseNeighborhoodCut.cut_family_certificate
#print axioms DenseNeighborhoodCut.degree_ten_twentyfour
#print axioms DenseNeighborhoodCut.degree_ten_outside_middle

#print axioms DenseNeighborhoodCut.degree_ten_twentythree
#print axioms DenseNeighborhoodCut.degree_ten_residual_ge_twentythree
