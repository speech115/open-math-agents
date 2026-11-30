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
