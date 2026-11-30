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
  obtain ⟨P,Q,parts,dis,pi,qi⟩ := lift_parts G R d proper
  have e := rect_partition G P Q dis (rect_independent G P pi) (rect_independent G Q qi)
  rw [parts] at e
  have sizes := card_union_of_disjoint dis
  rw [parts,rn] at sizes
  have maxprod (a b : ℕ) (h : a+b=9) : a*b ≤ 20 := by
    have ha : a ≤ 9 := by omega
    interval_cases a <;> simp_all <;> omega
  have bound := maxprod _ _ sizes.symm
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
private theorem five_hole_cut (ht : G.CliqueFree 3) (v : V) (dv : G.degree v = 11)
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
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,dv] at total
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
    · exact five_hole_cut G ht v dv P Q parts dis pi qi small (by omega)
    · have flipped := count_holes G Q P
      rw [rect_symm G Q P,Nat.mul_comm Q.card P.card] at flipped
      exact five_hole_cut G ht v dv Q P (by rwa [union_comm]) dis.symm qi pi (by omega) (by omega)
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

private theorem edge_sum_moment (no : ∀ x y, G.Adj x y → G.degree x + G.degree y < 9) :
    (∀ x, G.degree x * G.degree x + score G x ≤ 8 * G.degree x) ∧
    (∑ x, G.degree x * G.degree x) + (∑ x, G.degree x * G.degree x) ≤ 8 * ∑ x, G.degree x := by
  classical
  have bound (x : V) : G.degree x * G.degree x + score G x ≤ 8 * G.degree x := by
    rw [score_eq_sum]
    have e := sum_le_sum (s := G.neighborFinset x) (fun y hy =>
      Nat.le_of_lt_succ (no x y ((G.mem_neighborFinset x y).mp hy)))
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree] at e
    rw [Nat.mul_comm 8]; exact e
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
private theorem cover_of_pair (R : Finset V)
    (ht : G.CliqueFree 3) (full : let H := G.comap (Subtype.val : R → V)
      ∃ a b : R, H.Adj a b ∧ 9 ≤ H.degree a + H.degree b) :
    ∃ P Q : Finset V, P ∪ Q ⊆ R ∧ 9 ≤ (P ∪ Q).card ∧ Disjoint P Q ∧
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
private theorem single_defect_rows (ht : G.CliqueFree 3) (v z : V) (dv : G.degree v = 11)
    (P Q : Finset V) (parts : insert z (P ∪ Q) = (G.neighborFinset v)ᶜ.erase v)
    (fresh : z ∉ P ∪ Q) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (one : (G.neighborFinset z ∩ P).card = 1)
    (rows : ∀ p ∈ P, p ∉ G.neighborFinset z ∩ P → ∀ S : Finset V,
      {p} ×ˢ S ⊆ (holes G P Q) \ ((G.neighborFinset z ∩ P) ×ˢ (G.neighborFinset z ∩ Q)) → S.card ≤ 1) :
    ∃ c, loss G c ≤ 34 := by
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
  rw [core,rect_independent G Q qi,dv] at h
  have even := loss_twice G c
  exact ⟨c,by omega⟩

private theorem single_defect_cut (ht : G.CliqueFree 3) (v z : V) (dv : G.degree v = 11)
    (P Q : Finset V) (parts : insert z (P ∪ Q) = (G.neighborFinset v)ᶜ.erase v)
    (fresh : z ∉ P ∪ Q) (dis : Disjoint P Q)
    (pi : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) (qi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y)
    (one : (G.neighborFinset z ∩ P).card = 1)
    (few : (holes G P Q).card ≤ (G.neighborFinset z ∩ Q).card + 1) :
    ∃ c, loss G c ≤ 34 := by
  classical
  apply single_defect_rows G ht v z dv P Q parts fresh dis pi qi one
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

private theorem nine_vertex_split (ht : G.CliqueFree 3) (R : Finset V) (sz : R.card = 10)
    (highPair : let H := G.comap (Subtype.val : R → V)
      ∃ a b : R, H.Adj a b ∧ 9 ≤ H.degree a + H.degree b) :
    (G.comap (Subtype.val : R → V)).Colorable 2 ∨
    ∃ (z : V) (P Q : Finset V), insert z (P ∪ Q) = R ∧ z ∉ P ∪ Q ∧ Disjoint P Q ∧
      (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) ∧ (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) ∧
      0 < (G.neighborFinset z ∩ P).card ∧ 0 < (G.neighborFinset z ∩ Q).card ∧
      P.card + Q.card = 9 ∧
      rect G R R = 2 * (rect G P Q + (G.neighborFinset z ∩ P).card + (G.neighborFinset z ∩ Q).card) := by
  classical
  obtain ⟨P,Q,sub,many,dis,pi,qi⟩ := cover_of_pair G R ht highPair
  by_cases full : P ∪ Q = R
  · exact Or.inl (cover_colorable G R P Q full pi qi)
  have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,full⟩)
  have size9 : (P ∪ Q).card = 9 := by omega
  have diff : (R \ (P ∪ Q)).card = 1 := by rw [card_sdiff_of_subset sub,sz,size9]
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
  rw [size9] at cardSum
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
  rcases nine_vertex_split G ht R sz highPair with colorable |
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
  · apply single_defect_cut G ht v z dv P Q parts fresh dis pi qi a1
    change (holes G P Q).card ≤ B.card + 1
    omega
  by_cases b1 : B.card = 1
  · apply single_defect_cut G ht v z dv Q P (by simpa [union_comm Q P] using parts)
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
    apply single_defect_cut G ht v z dv P Q parts fresh dis pi qi one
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
    · exact Or.inl (single_defect_rows G ht v z dv P Q parts fresh dis pi qi one rows)
    push Not at rows
    obtain ⟨p,hp,pa,S,subS,many⟩ := rows
    have cap := card_le_card subS
    rw [card_product,card_singleton,one_mul,two] at cap
    have s2 : S.card=2 := by omega
    have block : F = {p} ×ˢ S :=
      (eq_of_subset_of_card_le subS (by rw [two,card_product,card_singleton,one_mul,s2])).symm
    by_cases b1 : B.card=1
    · left
      apply single_defect_rows G ht v z dv Q P (by simpa [union_comm Q P] using parts)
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
  rcases nine_vertex_split G ht R sz pair with bip |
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
    obtain ⟨c,hc⟩ := five_hole_cut G ht v dv Q P (by rwa [union_comm]) dis.symm qi pi (by omega) (by omega)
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
  have sumBound := sum_le_sum (s := U) fun x _ => bound (A x) (ind x)
  rw [sum_add_distrib] at sumBound
  simp only [sum_const,Nat.nsmul_eq_mul,U,G.card_neighborFinset_eq_degree] at sumBound
  obtain ⟨c,hc⟩ := extend P
  obtain ⟨d,hd⟩ := extend Q
  by_contra! bad
  have hc' := bad c
  have hd' := bad d
  have evenC := loss_twice G c
  have evenD := loss_twice G d
  dsimp only [U] at hc hd
  rw [Nat.mul_assoc] at combined
  omega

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
private def checkAttachments (w : CutWindow) (S : Finset (Fin 10)) :
    List (Fin 10 × Fin 10) → Bool
  | [] => decide (attachmentCost S w.first + attachmentCost S w.second ≤ 2)
  | e :: es =>
    if attachmentCost S w.first + attachmentCost S w.second ≤ 2 then true
    else if e.1 ∈ S ∧ e.2 ∈ S then
      checkAttachments w (S.erase e.1) es && checkAttachments w (S.erase e.2) es
    else checkAttachments w S es

private theorem checked_attachment (w : CutWindow) (A S : Finset (Fin 10))
    (es : List (Fin 10 × Fin 10)) (sub : A ⊆ S)
    (ind : ∀ e ∈ es, e.1 ∈ A → e.2 ∉ A) (ok : checkAttachments w S es = true) :
    attachmentCost A w.first + attachmentCost A w.second ≤ 2 := by
  have mono (P : Finset (Fin 10)) {T : Finset (Fin 10)} (h : A ⊆ T) :
      attachmentCost A P ≤ attachmentCost T P := by
    apply min_le_min
    · exact card_le_card (inter_subset_inter_right h)
    · exact Nat.add_le_add_left (card_le_card (inter_subset_inter_right h)) _
  induction es generalizing S with
  | nil =>
    exact (Nat.add_le_add (mono _ sub) (mono _ sub)).trans (of_decide_eq_true ok)
  | cons e es ih =>
    have rest : ∀ z ∈ es, z.1 ∈ A → z.2 ∉ A := fun z hz => ind z (List.mem_cons_of_mem _ hz)
    by_cases cap : attachmentCost S w.first + attachmentCost S w.second ≤ 2
    · exact (Nat.add_le_add (mono _ sub) (mono _ sub)).trans cap
    by_cases present : e.1 ∈ S ∧ e.2 ∈ S
    · simp only [checkAttachments,if_neg cap,if_pos present,Bool.and_eq_true] at ok
      by_cases used : e.1 ∈ A
      · exact ih _ (subset_erase.mpr ⟨sub,ind _ (List.mem_cons_self) used⟩) rest ok.2
      · exact ih _ (subset_erase.mpr ⟨sub,used⟩) rest ok.1
    · simp only [checkAttachments,if_neg cap,if_neg present] at ok
      exact ih S sub rest ok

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

private def presentPairs (adj : Fin 10 → Fin 10 → Bool) : List (Fin 10 × Fin 10) :=
  (List.finRange 10).flatMap fun i =>
    ((List.finRange 10).filter fun j => decide (i < j) && adj i j).map fun j => (i,j)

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
  let w := wagnerCuts k
  let adj := wagnerModel k
  obtain ⟨checked,internal⟩ := wagner_cut_checks k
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
    change modelLoss adj w.first + modelLoss adj w.second ≤ 26 at internal
    omega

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
