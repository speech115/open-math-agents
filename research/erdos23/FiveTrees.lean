import Broom

/-! Six-vertex residual trees of maximum degree three. For an induced
three-edge path, count overlaps of the four attachment rectangles inside
the set of missing root pairs. Test the resulting necessary conditions
against a small collection of explicit cuts of the whole graph. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FiveTrees
open Broom (Counts)
open private Broom.pool Broom.in_pool Broom.side_mass Broom.four_boxes
  Broom.tint_lower Broom.pieces from Broom

/-- Double star, fork with arms 1-2-2, fork with arms 1-1-3, and path. -/
def neighbors : Fin 4 → Fin 6 → Finset (Fin 6) :=
  ![![{1,2,3},{0,4,5},{0},{0},{1},{1}],![{1,2,3},{0,4},{0,5},{0},{1},{2}],![{1,3,4},{0,2},{1,5},{0},{0},{2}],![{1},{0,2},{1,3},{2,4},{3,5},{4}]]

private def degree : Fin 4 → Fin 6 → ℕ :=
  ![![3,3,1,1,1,1],![3,2,2,1,1,1],![3,2,2,1,1,1],![1,2,2,2,2,1]]

private structure Path4 where
  x : Fin 6
  z : Fin 6
  s : Fin 6
  y : Fin 6
  deriving DecidableEq

private def paths : Fin 4 → List Path4 :=
  ![[⟨2,0,1,4⟩,⟨2,0,1,5⟩,⟨3,0,1,4⟩,⟨3,0,1,5⟩],[⟨1,0,2,5⟩,⟨2,0,1,4⟩,⟨3,0,1,4⟩,⟨3,0,2,5⟩],[⟨0,1,2,5⟩,⟨2,1,0,3⟩,⟨2,1,0,4⟩],[⟨0,1,2,3⟩,⟨1,2,3,4⟩,⟨2,3,4,5⟩]]

private theorem path_edges : ∀ t : Fin 4,∀ p∈paths t,
    p.x∈neighbors t p.z ∧ p.y∈neighbors t p.s ∧ p.s∈neighbors t p.z ∧
    p.x≠p.y ∧ p.y∉neighbors t p.x ∧ ∀ j∈neighbors t p.x,j∉neighbors t p.y := by decide

private def paint (m : ℕ) (i : Fin 6) := m.testBit i.val

-- Store the ordered internal loss alongside each bit mask, and audit it.
private def paints : Fin 4 → List (ℕ × ℕ) :=
  ![[(6,2),(57,2)],[(6,2),(57,2)],[(5,0),(58,0),(28,2),(35,2)],[(5,4),(58,4)]]

private theorem paint_cost : ∀ t : Fin 4,∀ p∈paints t,
    (∑ i,∑ j,if j∈neighbors t i ∧ paint p.1 i=paint p.1 j then 1 else 0)=p.2 := by decide

private def total (f : Fin 6 → ℕ) := f 0+(f 1+(f 2+(f 3+(f 4+f 5))))

private theorem total_sum (f : Fin 6 → ℕ) : total f=∑ i,f i := by
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty, add_zero]
  rfl

private def pathOK (D : ℕ) (z s x y : Counts) : Bool :=
  (List.range (min x.a y.a+1)).any fun j =>
  (List.range (min x.b y.b+1)).any fun k =>
    let za := min z.a (y.a-j)
    let zb := min z.b (y.b-k)
    let sa := min s.a (x.a-j)
    let sb := min s.b (x.b-k)
    decide (0 < j+k ∧ z.a+x.a+s.a+y.a≤7+j+za+sa ∧
      z.b+x.b+s.b+y.b≤7+k+zb+sb ∧
      z.a*z.b+x.a*x.b+s.a*s.b+y.a*y.b+D≤21+j*k+za*zb+sa*sb)

private def acceptsRow (t : Fin 4) (D : ℕ) (r : Fin 6 → Counts) : Bool :=
  decide (total (fun i => (r i).d)=D ∧ total (fun i => (r i).a)+D≤21 ∧
    total (fun i => (r i).b)+D≤21) &&
  (paints t).all (fun p => decide (34<p.2+2*total (fun i => if paint p.1 i then (r i).a else (r i).b))) &&
  (paths t).all (fun p => pathOK D (r p.z) (r p.s) (r p.x) (r p.y))

-- Enumerate the vertices of one path first. Test additional paths as soon
-- as their four rows are known, keeping each kernel computation small.
private def tail0 (D : ℕ) (r2 : Counts) :=
  (Broom.pool D 3).any fun r0 =>
  decide (r2.d+r0.d≤D) && (
  (Broom.pool D 3).any fun r1 =>
  decide (r2.d+r0.d+r1.d≤D) && (
  (Broom.pool D 1).any fun r4 =>
  decide (r2.d+r0.d+r1.d+r4.d≤D) && (
  pathOK D r0 r1 r2 r4 && (
  (Broom.pool D 1).any fun r3 =>
  decide (r2.d+r0.d+r1.d+r4.d+r3.d≤D) && (
  pathOK D r0 r1 r3 r4 && (
  (Broom.pool D 1).any fun r5 =>
  decide (r2.d+r0.d+r1.d+r4.d+r3.d+r5.d=D) && (
  pathOK D r0 r1 r2 r5 && (
  pathOK D r0 r1 r3 r5 && (
  decide (r0.a+r1.a+r2.a+r3.a+r4.a+r5.a+D≤21 ∧
    r0.b+r1.b+r2.b+r3.b+r4.b+r5.b+D≤21 ∧
    34<2+2*(r0.b+r1.a+r2.a+r3.b+r4.b+r5.b) ∧
    34<2+2*(r0.a+r1.b+r2.b+r3.a+r4.a+r5.a)))))))))))


private theorem fail0 : ∀ D : Fin 3,∀ x∈Broom.pool D.val 1,tail0 D.val x=false := by
  intro D
  fin_cases D <;> decide +kernel

private theorem reject0 (D : ℕ) (small : D≤2) (r : Fin 6 → Counts)
    (rows : ∀ i,r i∈Broom.pool D (degree 0 i)) (ok : acceptsRow 0 D r=true) : False := by
  simp only [acceptsRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨sumD,sumA,sumB⟩,cuts⟩,fits⟩ := ok
  have bound0 := cuts (6,2) (by decide)
  have bound1 := cuts (57,2) (by decide)
  change ((r 0).d+((r 1).d+((r 2).d+((r 3).d+((r 4).d+((r 5).d))))))=D at sumD
  change ((r 0).a+((r 1).a+((r 2).a+((r 3).a+((r 4).a+((r 5).a))))))+D≤21 at sumA
  change ((r 0).b+((r 1).b+((r 2).b+((r 3).b+((r 4).b+((r 5).b))))))+D≤21 at sumB
  change 34<2+2*((r 0).b+((r 1).a+((r 2).a+((r 3).b+((r 4).b+((r 5).b)))))) at bound0
  change 34<2+2*((r 0).a+((r 1).b+((r 2).b+((r 3).a+((r 4).a+((r 5).a)))))) at bound1
  have h : tail0 D (r 2)=true := by
    unfold tail0
    apply List.any_eq_true.mpr ⟨r 0,rows 0,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 1,rows 1,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 4,rows 4,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨2,0,1,4⟩ (by decide),?_⟩
    apply List.any_eq_true.mpr ⟨r 3,rows 3,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨3,0,1,4⟩ (by decide),?_⟩
    apply List.any_eq_true.mpr ⟨r 5,rows 5,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨2,0,1,5⟩ (by decide),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨3,0,1,5⟩ (by decide),?_⟩
    apply decide_eq_true
    omega
  exact Bool.noConfusion (h.symm.trans (fail0 ⟨D,by omega⟩ (r 2) (rows 2)))

private def tail1 (D : ℕ) (r1 : Counts) :=
  (Broom.pool D 3).any fun r0 =>
  decide (r1.d+r0.d≤D) && (
  (Broom.pool D 2).any fun r2 =>
  decide (r1.d+r0.d+r2.d≤D) && (
  (Broom.pool D 1).any fun r5 =>
  decide (r1.d+r0.d+r2.d+r5.d≤D) && (
  pathOK D r0 r2 r1 r5 && (
  (Broom.pool D 1).any fun r3 =>
  decide (r1.d+r0.d+r2.d+r5.d+r3.d≤D) && (
  pathOK D r0 r2 r3 r5 && (
  (Broom.pool D 1).any fun r4 =>
  decide (r1.d+r0.d+r2.d+r5.d+r3.d+r4.d=D) && (
  pathOK D r0 r1 r2 r4 && (
  pathOK D r0 r1 r3 r4 && (
  decide (r0.a+r1.a+r2.a+r3.a+r4.a+r5.a+D≤21 ∧
    r0.b+r1.b+r2.b+r3.b+r4.b+r5.b+D≤21 ∧
    34<2+2*(r0.b+r1.a+r2.a+r3.b+r4.b+r5.b) ∧
    34<2+2*(r0.a+r1.b+r2.b+r3.a+r4.a+r5.a)))))))))))


private theorem fail1 : ∀ D : Fin 3,∀ x∈Broom.pool D.val 2,tail1 D.val x=false := by
  intro D
  fin_cases D <;> decide +kernel

private theorem reject1 (D : ℕ) (small : D≤2) (r : Fin 6 → Counts)
    (rows : ∀ i,r i∈Broom.pool D (degree 1 i)) (ok : acceptsRow 1 D r=true) : False := by
  simp only [acceptsRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨sumD,sumA,sumB⟩,cuts⟩,fits⟩ := ok
  have bound0 := cuts (6,2) (by decide)
  have bound1 := cuts (57,2) (by decide)
  change ((r 0).d+((r 1).d+((r 2).d+((r 3).d+((r 4).d+((r 5).d))))))=D at sumD
  change ((r 0).a+((r 1).a+((r 2).a+((r 3).a+((r 4).a+((r 5).a))))))+D≤21 at sumA
  change ((r 0).b+((r 1).b+((r 2).b+((r 3).b+((r 4).b+((r 5).b))))))+D≤21 at sumB
  change 34<2+2*((r 0).b+((r 1).a+((r 2).a+((r 3).b+((r 4).b+((r 5).b)))))) at bound0
  change 34<2+2*((r 0).a+((r 1).b+((r 2).b+((r 3).a+((r 4).a+((r 5).a)))))) at bound1
  have h : tail1 D (r 1)=true := by
    unfold tail1
    apply List.any_eq_true.mpr ⟨r 0,rows 0,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 2,rows 2,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 5,rows 5,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨1,0,2,5⟩ (by decide),?_⟩
    apply List.any_eq_true.mpr ⟨r 3,rows 3,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨3,0,2,5⟩ (by decide),?_⟩
    apply List.any_eq_true.mpr ⟨r 4,rows 4,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨2,0,1,4⟩ (by decide),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨3,0,1,4⟩ (by decide),?_⟩
    apply decide_eq_true
    omega
  exact Bool.noConfusion (h.symm.trans (fail1 ⟨D,by omega⟩ (r 1) (rows 1)))

private def tail2 (D : ℕ) (r0 : Counts) :=
  (Broom.pool D 2).any fun r1 =>
  decide (r0.d+r1.d≤D) && (
  (Broom.pool D 2).any fun r2 =>
  decide (r0.d+r1.d+r2.d≤D) && (
  (Broom.pool D 1).any fun r5 =>
  decide (r0.d+r1.d+r2.d+r5.d≤D) && (
  pathOK D r1 r2 r0 r5 && (
  (Broom.pool D 1).any fun r3 =>
  decide (r0.d+r1.d+r2.d+r5.d+r3.d≤D) && (
  pathOK D r1 r0 r2 r3 && (
  (Broom.pool D 1).any fun r4 =>
  decide (r0.d+r1.d+r2.d+r5.d+r3.d+r4.d=D) && (
  pathOK D r1 r0 r2 r4 && (
  decide (r0.a+r1.a+r2.a+r3.a+r4.a+r5.a+D≤21 ∧
    r0.b+r1.b+r2.b+r3.b+r4.b+r5.b+D≤21 ∧
    34<0+2*(r0.a+r1.b+r2.a+r3.b+r4.b+r5.b) ∧
    34<0+2*(r0.b+r1.a+r2.b+r3.a+r4.a+r5.a) ∧
    34<2+2*(r0.b+r1.b+r2.a+r3.a+r4.a+r5.b) ∧
    34<2+2*(r0.a+r1.a+r2.b+r3.b+r4.b+r5.a))))))))))


private theorem fail2 : ∀ D : Fin 3,∀ x∈Broom.pool D.val 3,tail2 D.val x=false := by
  intro D
  fin_cases D <;> decide +kernel

private theorem reject2 (D : ℕ) (small : D≤2) (r : Fin 6 → Counts)
    (rows : ∀ i,r i∈Broom.pool D (degree 2 i)) (ok : acceptsRow 2 D r=true) : False := by
  simp only [acceptsRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨sumD,sumA,sumB⟩,cuts⟩,fits⟩ := ok
  have bound0 := cuts (5,0) (by decide)
  have bound1 := cuts (58,0) (by decide)
  have bound2 := cuts (28,2) (by decide)
  have bound3 := cuts (35,2) (by decide)
  change ((r 0).d+((r 1).d+((r 2).d+((r 3).d+((r 4).d+((r 5).d))))))=D at sumD
  change ((r 0).a+((r 1).a+((r 2).a+((r 3).a+((r 4).a+((r 5).a))))))+D≤21 at sumA
  change ((r 0).b+((r 1).b+((r 2).b+((r 3).b+((r 4).b+((r 5).b))))))+D≤21 at sumB
  change 34<0+2*((r 0).a+((r 1).b+((r 2).a+((r 3).b+((r 4).b+((r 5).b)))))) at bound0
  change 34<0+2*((r 0).b+((r 1).a+((r 2).b+((r 3).a+((r 4).a+((r 5).a)))))) at bound1
  change 34<2+2*((r 0).b+((r 1).b+((r 2).a+((r 3).a+((r 4).a+((r 5).b)))))) at bound2
  change 34<2+2*((r 0).a+((r 1).a+((r 2).b+((r 3).b+((r 4).b+((r 5).a)))))) at bound3
  have h : tail2 D (r 0)=true := by
    unfold tail2
    apply List.any_eq_true.mpr ⟨r 1,rows 1,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 2,rows 2,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 5,rows 5,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨0,1,2,5⟩ (by decide),?_⟩
    apply List.any_eq_true.mpr ⟨r 3,rows 3,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨2,1,0,3⟩ (by decide),?_⟩
    apply List.any_eq_true.mpr ⟨r 4,rows 4,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨2,1,0,4⟩ (by decide),?_⟩
    apply decide_eq_true
    omega
  exact Bool.noConfusion (h.symm.trans (fail2 ⟨D,by omega⟩ (r 0) (rows 0)))

private def tail3 (D : ℕ) (r0 : Counts) :=
  (Broom.pool D 2).any fun r1 =>
  decide (r0.d+r1.d≤D) && (
  (Broom.pool D 2).any fun r2 =>
  decide (r0.d+r1.d+r2.d≤D) && (
  (Broom.pool D 2).any fun r3 =>
  decide (r0.d+r1.d+r2.d+r3.d≤D) && (
  pathOK D r1 r2 r0 r3 && (
  (Broom.pool D 2).any fun r4 =>
  decide (r0.d+r1.d+r2.d+r3.d+r4.d≤D) && (
  pathOK D r2 r3 r1 r4 && (
  (Broom.pool D 1).any fun r5 =>
  decide (r0.d+r1.d+r2.d+r3.d+r4.d+r5.d=D) && (
  pathOK D r3 r4 r2 r5 && (
  decide (r0.a+r1.a+r2.a+r3.a+r4.a+r5.a+D≤21 ∧
    r0.b+r1.b+r2.b+r3.b+r4.b+r5.b+D≤21 ∧
    34<4+2*(r0.a+r1.b+r2.a+r3.b+r4.b+r5.b) ∧
    34<4+2*(r0.b+r1.a+r2.b+r3.a+r4.a+r5.a))))))))))


private theorem fail3 : ∀ D : Fin 3,∀ x∈Broom.pool D.val 1,tail3 D.val x=false := by
  intro D
  fin_cases D <;> decide +kernel

private theorem reject3 (D : ℕ) (small : D≤2) (r : Fin 6 → Counts)
    (rows : ∀ i,r i∈Broom.pool D (degree 3 i)) (ok : acceptsRow 3 D r=true) : False := by
  simp only [acceptsRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨sumD,sumA,sumB⟩,cuts⟩,fits⟩ := ok
  have bound0 := cuts (5,4) (by decide)
  have bound1 := cuts (58,4) (by decide)
  change ((r 0).d+((r 1).d+((r 2).d+((r 3).d+((r 4).d+((r 5).d))))))=D at sumD
  change ((r 0).a+((r 1).a+((r 2).a+((r 3).a+((r 4).a+((r 5).a))))))+D≤21 at sumA
  change ((r 0).b+((r 1).b+((r 2).b+((r 3).b+((r 4).b+((r 5).b))))))+D≤21 at sumB
  change 34<4+2*((r 0).a+((r 1).b+((r 2).a+((r 3).b+((r 4).b+((r 5).b)))))) at bound0
  change 34<4+2*((r 0).b+((r 1).a+((r 2).b+((r 3).a+((r 4).a+((r 5).a)))))) at bound1
  have h : tail3 D (r 0)=true := by
    unfold tail3
    apply List.any_eq_true.mpr ⟨r 1,rows 1,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 2,rows 2,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 3,rows 3,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨0,1,2,3⟩ (by decide),?_⟩
    apply List.any_eq_true.mpr ⟨r 4,rows 4,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨1,2,3,4⟩ (by decide),?_⟩
    apply List.any_eq_true.mpr ⟨r 5,rows 5,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨fits ⟨2,3,4,5⟩ (by decide),?_⟩
    apply decide_eq_true
    omega
  exact Bool.noConfusion (h.symm.trans (fail3 ⟨D,by omega⟩ (r 0) (rows 0)))

private theorem excluded (t : Fin 4) (D : ℕ) (small : D≤2) (r : Fin 6 → Counts)
    (rows : ∀ i,r i∈Broom.pool D (degree t i)) (ok : acceptsRow t D r=true) : False := by
  fin_cases t
  · exact reject0 D small r rows ok
  · exact reject1 D small r rows ok
  · exact reject2 D small r rows ok
  · exact reject3 D small r rows ok

variable {W : Type*} [Fintype W]

-- Grow a connected initial segment by adding the endpoint of a boundary edge.
private theorem connected_order (H : SimpleGraph W) (con : H.Connected)
    (size : Fintype.card W=6) (n : ℕ) (hn : n+1≤6) :
    ∃ f : Fin (n+1) → W, Function.Injective f ∧
      ∀ j,0<j.val → ∃ i,i.val<j.val ∧ H.Adj (f i) (f j) := by
  classical
  induction n with
  | zero =>
    obtain ⟨w⟩ := con.nonempty
    exact ⟨fun _ => w,fun i j _ => Fin.ext (by omega),fun j h => by omega⟩
  | succ n ih =>
    obtain ⟨f,inj,parents⟩ := ih (by omega)
    have ns : ¬Function.Surjective f := by
      intro h
      have le := Fintype.card_le_of_surjective f h
      rw [size,Fintype.card_fin] at le
      omega
    obtain ⟨y,hy⟩ : ∃ y, y∉Set.range f := by simpa [Function.Surjective,Set.mem_range] using ns
    obtain ⟨walk⟩ := con.preconnected (f 0) y
    obtain ⟨⟨⟨a,b⟩,edge⟩,_,ha,hb⟩ := walk.exists_boundary_dart (Set.range f) ⟨0,rfl⟩ hy
    obtain ⟨i,hi⟩ := ha
    let g : Fin (n+1+1) → W := Fin.snoc f b
    refine ⟨g,Fin.snoc_injective_of_injective inj hb,?_⟩
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      refine ⟨i.castSucc,i.isLt,?_⟩
      simpa only [g,Fin.snoc_castSucc,Fin.snoc_last,hi] using edge
    · intro pos
      obtain ⟨k,lt,e⟩ := parents j pos
      exact ⟨k.castSucc,lt,by simpa only [g,Fin.snoc_castSucc] using e⟩


-- Parent of each vertex in a connected ordering. The first edge is forced.
private def parent (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 5) : Fin 6 → Fin 6 :=
  ![0,0,⟨a.val,by omega⟩,⟨b.val,by omega⟩,⟨c.val,by omega⟩,⟨d.val,by omega⟩]

private def children (p : Fin 6 → Fin 6) (i : Fin 6) :=
  univ.filter fun j => (i < j ∧ p j=i) ∨ (j < i ∧ p i=j)

private theorem tree_sum : ∀ (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 5),
    (∑ i,(children (parent a b c d) i).card)=10 := by decide +kernel

-- The 120 possible parent lists give a small relabelling certificate.
private def witness : Fin 2 → Fin 3 → Fin 4 → Fin 5 → Fin 4 × (Fin 6 → Fin 6) :=
  ![![![![(0,id),(0,id),(0,id),(0,id),(0,id)],
      ![(0,id),(0,![0,1,2,3,4,5]),(1,![0,1,2,3,4,5]),(1,![0,1,3,2,4,5]),(2,![0,1,4,2,3,5])],
      ![(0,id),(1,![0,1,2,3,5,4]),(0,![0,2,1,3,4,5]),(1,![0,2,3,1,4,5]),(2,![0,2,4,1,3,5])],
      ![(0,id),(1,![0,1,3,2,5,4]),(1,![0,2,3,1,5,4]),(0,![0,3,1,2,4,5]),(2,![0,3,4,1,2,5])]],
    ![![(0,id),(0,![0,1,2,4,3,5]),(1,![0,1,2,4,3,5]),(2,![0,1,3,2,4,5]),(1,![0,1,4,2,3,5])],
      ![(0,![0,1,2,5,3,4]),(0,id),(2,![1,0,2,3,4,5]),(1,![1,0,3,4,2,5]),(1,![1,0,4,3,2,5])],
      ![(1,![0,1,2,5,3,4]),(2,![1,0,2,3,5,4]),(2,![2,0,1,4,5,3]),(3,![4,2,0,1,3,5]),(3,![3,1,0,2,4,5])],
      ![(2,![0,1,3,2,5,4]),(1,![1,0,3,5,2,4]),(3,![4,3,1,0,2,5]),(2,![3,1,0,4,5,2]),(3,![2,0,1,3,4,5])]],
    ![![(0,id),(1,![0,1,2,4,5,3]),(0,![0,2,1,4,3,5]),(2,![0,2,3,1,4,5]),(1,![0,2,4,1,3,5])],
      ![(1,![0,1,2,5,4,3]),(2,![1,0,2,4,5,3]),(2,![2,0,1,3,5,4]),(3,![4,1,0,2,3,5]),(3,![3,2,0,1,4,5])],
      ![(0,![0,2,1,5,3,4]),(2,![2,0,1,3,4,5]),(0,id),(1,![2,0,3,4,1,5]),(1,![2,0,4,3,1,5])],
      ![(2,![0,2,3,1,5,4]),(3,![4,3,2,0,1,5]),(1,![2,0,3,5,1,4]),(2,![3,2,0,4,5,1]),(3,![1,0,2,3,4,5])]]],
    ![![![(0,id),(0,![0,1,3,4,2,5]),(2,![0,1,2,3,4,5]),(1,![0,1,3,4,2,5]),(1,![0,1,4,3,2,5])],
      ![(0,![0,1,3,5,2,4]),(0,id),(1,![1,0,2,4,3,5]),(2,![1,0,3,2,4,5]),(1,![1,0,4,2,3,5])],
      ![(2,![0,1,2,3,5,4]),(1,![1,0,2,5,3,4]),(2,![2,1,0,4,5,3]),(3,![4,2,1,0,3,5]),(3,![3,0,1,2,4,5])],
      ![(1,![0,1,3,5,2,4]),(2,![1,0,3,2,5,4]),(3,![4,3,0,1,2,5]),(2,![3,0,1,4,5,2]),(3,![2,1,0,3,4,5])]],
    ![![(0,![0,1,4,5,2,3]),(0,id),(1,![1,0,2,3,4,5]),(1,![1,0,3,2,4,5]),(2,![1,0,4,2,3,5])],
      ![(0,id),(0,id),(0,id),(0,id),(0,id)],
      ![(1,![1,0,2,3,5,4]),(0,id),(0,![1,2,0,3,4,5]),(1,![1,2,3,0,4,5]),(2,![1,2,4,0,3,5])],
      ![(1,![1,0,3,2,5,4]),(0,id),(1,![1,2,3,0,5,4]),(0,![1,3,0,2,4,5]),(2,![1,3,4,0,2,5])]],
    ![![(2,![0,1,2,4,5,3]),(1,![1,0,2,5,4,3]),(2,![2,1,0,3,5,4]),(3,![4,0,1,2,3,5]),(3,![3,2,1,0,4,5])],
      ![(1,![1,0,2,4,5,3]),(0,id),(0,![1,2,0,4,3,5]),(2,![1,2,3,0,4,5]),(1,![1,2,4,0,3,5])],
      ![(2,![2,1,0,3,4,5]),(0,![1,2,0,5,3,4]),(0,id),(1,![2,1,3,4,0,5]),(1,![2,1,4,3,0,5])],
      ![(3,![4,3,2,1,0,5]),(2,![1,2,3,0,5,4]),(1,![2,1,3,5,0,4]),(2,![3,2,1,4,5,0]),(3,![0,1,2,3,4,5])]]]]

private theorem atlas : ∀ (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 5),
    let N := children (parent a b c d)
    let w := witness a b c d
    (∀ i,(N i).card≤3) → Function.Injective w.2 ∧
      ∀ i j,w.2 j∈N (w.2 i) ↔ j∈neighbors w.1 i := by
  intro a b; fin_cases a <;> fin_cases b <;> decide +kernel


open scoped Classical
open private mask mask_add mask_disjoint internal_sum mono loss_on_union neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine
open private NineCover.proper from NineReroot
open private DenseThirteen.holes from Thirteen
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private SixCycleCut.nonedge_common from SixCycleCut
open private HubStar.touches HubStar.root_sizes from HubStar
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem paint_bound (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (t : Fin 4) (f : Fin 6 → V) (inj : Function.Injective f)
    (cover : (G.neighborFinset u∪G.neighborFinset v)ᶜ=univ.image f)
    (shape : ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors t i)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (p : ℕ×ℕ) (hp : p∈paints t) :
    34<p.2+2*total (fun i => if paint p.1 i then (mask G (G.neighborFinset u) (f i)).card
      else (mask G (G.neighborFinset v) (f i)).card) := by
  classical
  let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
  let g (x : V) := decide (x∈(univ.filter fun i => paint p.1 i=true).image f)
  have gf (i : Fin 6) : g (f i)=paint p.1 i := by simp [g,inj.eq_iff]
  have pull (F : V → ℕ) : (∑ x∈R,F x)=∑ i,F (f i) := by rw [show R=univ.image f from cover,sum_image (fun _ _ _ _ h => inj h)]
  have loss : lossOn G R g=p.2 := by
    unfold lossOn mono
    rw [pull]
    simp_rw [pull,gf,shape]
    exact paint_cost t p hp
  have lo := Broom.tint_lower G ht uv bad g
  change 34<lossOn G R g+2*(∑ x∈R,if g x then _ else _) at lo
  rw [loss,pull] at lo
  simpa only [gf,total_sum] using lo

/-- Each of the four six-vertex tree models gives a seventeen-edge cut. -/
theorem model_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (t : Fin 4) (f : Fin 6 → V) (inj : Function.Injective f)
    (cover : (G.neighborFinset u∪G.neighborFinset v)ᶜ=univ.image f)
    (shape : ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors t i) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let R := (A∪B)ᶜ
  let L (i : Fin 6) := mask G A (f i)
  let T (i : Fin 6) := mask G B (f i)
  let a (i : Fin 6) := (L i).card
  let b (i : Fin 6) := (T i).card
  let d (i : Fin 6) := 8-G.degree (f i)
  let D := ∑ x∈R,(8-G.degree x)
  change R=univ.image f at cover
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have pull (F : V → ℕ) : (∑ x∈R,F x)=∑ i,F (f i) := by
    rw [cover,sum_image (fun _ _ _ _ eq => inj eq)]
  have six : R.card=6 := by rw [cover,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have rows (i : Fin 6) : mask G R (f i)=(neighbors t i).image f := by
    ext w
    constructor
    · intro m
      obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ (mem_inter.mp m).2)
      exact mem_image_of_mem f ((shape i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
    · intro m
      obtain ⟨j,jm,rfl⟩ := mem_image.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((shape i j).mpr jm),inside j⟩
  let n (i : Fin 6) := (neighbors t i).card
  have count (i : Fin 6) : (mask G R (f i)).card=n i := by rw [rows,card_image_of_injective _ inj]
  have sizes : n=degree t := by
    exact funext ((by decide : ∀ t : Fin 4,∀ i,(neighbors t i).card=degree t i) t)
  have total : (∑ x∈R,(mask G R x).card)=2*(G.induce (R:Set V)).edgeFinset.card :=
    FiveHighParts.induced_volume G R
  have five : (G.induce (R:Set V)).edgeFinset.card=5 := by
    rw [pull] at total
    simp only [count,sizes] at total
    have tab := (by decide : ∀ t : Fin 4,(∑ i,degree t i)=10) t
    rw [tab] at total
    omega
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
  have budget := ResidualTree.switch_budget G sat.prop cap uv six bad g proper
  change 2*(G.induce (R:Set V)).edgeFinset.card+D+_≤12 at budget
  have Dle : D≤2 := by omega
  have dis : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have exterior (i : Fin 6) : a i+b i+d i+n i=8 := by
    have t := mask_add G (f i) (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G _ A B dis,count] at t
    change (G.neighborFinset (f i)∩univ).card=a i+b i+n i at t
    rw [inter_univ,G.card_neighborFinset_eq_degree] at t
    have := cap (f i)
    dsimp only [d]; omega
  have pivot (i : Fin 6) : D+d i+2*max (a i) (b i)≤10 := by
    have fail := fun bound => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six (f i) (inside i)
      ⟨g,fun x xm y ym xy => proper x (mem_erase.mp xm).2 y (mem_erase.mp ym).2 xy⟩ bound)
    change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+D+d i+2*max (a i) (b i) at fail
    rw [five] at fail; omega
  have dsmall (i : Fin 6) : d i≤D := single_le_sum (s:=R) (f:=fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) (inside i)
  let box (i : Fin 6) := L i ×ˢ T i
  let H := DenseThirteen.holes G A B
  have sub (i : Fin 6) : box i⊆H := SixIsolateCut.rect G sat.prop A B (f i)
  have id := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ i∈A,(B\G.neighborFinset i).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at id
  rw [←SixIsolateCut.holes_sum,five,six] at id
  have ub := Nat.mul_le_mul (by simpa [A] using cap u : A.card≤8) (by simpa [B] using cap v : B.card≤8)
  have hole : H.card+D≤21 := by dsimp only [H]; omega
  have roots := HubStar.root_sizes G sat.prop order cap uv six
  have capA := Broom.side_mass G cap (u:=u) roots.2
  have capB := Broom.side_mass G cap (u:=v) roots.1
  change (∑ x∈R,(mask G A x).card)≤H.card at capA
  have mirror : (DenseThirteen.holes G B A).card=H.card := by
    dsimp only [H]
    simp only [SixIsolateCut.holes_sum]
    have sub (P Q : Finset V) : (∑ x∈P,(Q\G.neighborFinset x).card)+(∑ x∈P,(mask G Q x).card)=P.card*Q.card := by
      rw [←sum_add_distrib]
      have row (x) : (Q\G.neighborFinset x).card+(mask G Q x).card=Q.card := by
        rw [show mask G Q x=Q∩G.neighborFinset x from inter_comm ..,card_sdiff_add_card_inter]
      simp only [row,sum_const,Nat.nsmul_eq_mul]
    have ab := sub A B
    have ba := sub B A
    rw [internal_sum G B A,Nat.mul_comm B.card A.card] at ba
    omega
  change (∑ x∈(B∪A)ᶜ,(mask G B x).card)≤(DenseThirteen.holes G B A).card at capB
  rw [union_comm B A,mirror] at capB
  rw [pull] at capA capB
  change (∑ i,a i)≤H.card at capA
  change (∑ i,b i)≤H.card at capB
  let cell (i : Fin 6) : Counts := ⟨a i,b i,d i⟩
  have poolOK (i : Fin 6) : cell i∈Broom.pool D (n i) := by
    have r := inside i
    have rev : f i∈(B∪A)ᶜ := by rwa [union_comm]
    exact Broom.in_pool D (n i) _ (dsmall i) (HubStar.touches G sat uv r) (HubStar.touches G sat uv.symm rev) (exterior i) (pivot i)
  have maskSub (w q : V) (K : Finset V) (wq : ¬G.Adj w q) :
      mask G K w⊆K.erase q := by
    intro i hi
    obtain ⟨e,m⟩ := mem_inter.mp hi
    exact mem_erase.mpr ⟨fun eq => wq (eq ▸ (G.mem_neighborFinset _ _).mp e),m⟩
  have extA (i : Fin 6) : L i⊆A.erase v :=
    maskSub (f i) v A (fun ed => (mem_compl.mp (inside i))
      (mem_union_right _ ((G.mem_neighborFinset _ _).mpr ed.symm)))
  have extB (i : Fin 6) : T i⊆B.erase u :=
    maskSub (f i) u B (fun ed => (mem_compl.mp (inside i))
      (mem_union_left _ ((G.mem_neighborFinset _ _).mpr ed.symm)))
  have sevenA : (A.erase v).card=7 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv)]
    rw [G.card_neighborFinset_eq_degree,roots.1]
  have sevenB : (B.erase u).card=7 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm)]
    rw [G.card_neighborFinset_eq_degree,roots.2]
  have geom (p : Path4) (hp : p∈paths t) :
      pathOK D (cell p.z) (cell p.s) (cell p.x) (cell p.y)=true := by
    obtain ⟨zx,sy,zs,ne,no,far⟩ := path_edges t p hp
    let x := p.x
    let y := p.y
    let z := p.z
    let s := p.s
    let j := (L x∩L y).card
    let k := (T x∩T y).card
    have zx' := (shape z x).mpr zx
    have sy' := (shape s y).mpr sy
    have zs' := (shape z s).mpr zs
    obtain ⟨w,xw,yw⟩ := SixCycleCut.nonedge_common G sat (inj.ne ne) (fun h => no ((shape x y).mp h))
    have out : w∉R := by
      intro wr
      obtain ⟨i,_,rfl⟩ := mem_image.mp (cover ▸ wr)
      exact far i ((shape x i).mp xw) ((shape y i).mp yw)
    have attach (K : Finset V) (wk : w∈K) : 0<(mask G K (f x)∩mask G K (f y)).card :=
      card_pos.mpr ⟨w,mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,wk⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yw,wk⟩⟩⟩
    have touch : 0 < j+k := by
      have wm : w∈A∪B := by by_contra m; exact out (mem_compl.mpr m)
      rcases mem_union.mp wm with wm|wm
      · have pos : 0 < j := attach A wm; omega
      · have pos : 0 < k := attach B wm; omega
    have upper {Z X Y : Finset V} (sep : Disjoint Z X) :
        (Z∩Y).card≤min Z.card (Y.card-(X∩Y).card) := by
      have h := Broom.pieces (J:=Y) sep
      exact le_min (card_le_card inter_subset_left) (by omega)
    have bounds (K : Finset V) :
        let N (i : Fin 6) := mask G K (f i)
        let o := (N x∩N y).card
        (N z∩N y).card≤min (N z).card ((N y).card-o) ∧
          (N s∩N x).card≤min (N s).card ((N x).card-o) := by
      intro N o
      refine ⟨upper (mask_disjoint G sat.prop K zx'),?_⟩
      dsimp only [o]
      rw [inter_comm (N x) (N y)]
      exact upper (mask_disjoint G sat.prop K sy')
    have side (K M : Finset V) (seven : M.card=7) (inc : ∀ i, mask G K (f i)⊆M) :
        let N (i : Fin 6) := mask G K (f i)
        let o := (N x∩N y).card
        (N z).card+(N x).card+(N s).card+(N y).card≤
          7+o+min (N z).card ((N y).card-o)+min (N s).card ((N x).card-o) := by
      intro N o
      have h := Broom.four_boxes (N z) (N x) (N s) (N y) M
        (mask_disjoint G sat.prop K zx') (mask_disjoint G sat.prop K sy')
        (mask_disjoint G sat.prop K zs') (inc z) (inc x) (inc s) (inc y)
      rw [seven,inter_comm (N x) (N s)] at h
      obtain ⟨az,as'⟩ := bounds K
      change (N z∩N y).card≤min (N z).card ((N y).card-o) at az
      change (N s∩N x).card≤min (N s).card ((N x).card-o) at as'
      change _≤7+(N s∩N x).card+o+(N z∩N y).card at h
      omega
    have bd (i l : Fin 6) (edge : G.Adj (f i) (f l)) : Disjoint (box i) (box l) :=
      Finset.disjoint_left.mpr fun _ hi hl => Finset.disjoint_left.mp (mask_disjoint G sat.prop A edge)
        (mem_product.mp hi).1 (mem_product.mp hl).1
    have area := Broom.four_boxes (box z) (box x) (box s) (box y) H
      (bd _ _ zx') (bd _ _ sy') (bd _ _ zs') (sub z) (sub x) (sub s) (sub y)
    rw [inter_comm (box x) (box s)] at area
    simp only [box,product_inter_product,card_product] at area
    have az := (bounds A).1
    have bz := (bounds B).1
    have as' := (bounds A).2
    have bs := (bounds B).2
    have zbound := Nat.mul_le_mul az bz
    have sbound := Nat.mul_le_mul as' bs
    change (L z∩L y).card*(T z∩T y).card≤min (a z) (a y-j)*min (b z) (b y-k) at zbound
    change (L s∩L x).card*(T s∩T x).card≤min (a s) (a x-j)*min (b s) (b x-k) at sbound
    change a z*b z+a x*b x+a s*b s+a y*b y≤H.card+
      (L s∩L x).card*(T s∩T x).card+j*k+(L z∩L y).card*(T z∩T y).card at area
    unfold pathOK
    apply List.any_eq_true.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le (le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right))),?_⟩
    apply List.any_eq_true.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le (le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right))),?_⟩
    refine decide_eq_true ⟨touch,side A _ sevenA extA,side B _ sevenB extB,?_⟩
    change a z*b z+a x*b x+a s*b s+a y*b y+D≤21+j*k+
      min (a z) (a y-j)*min (b z) (b y-k)+min (a s) (a x-j)*min (b s) (b x-k)
    omega
  have totalD : (∑ i,d i)=D := (pull (fun i => 8-G.degree i)).symm
  apply excluded t D Dle cell (sizes ▸ poolOK)
  unfold acceptsRow
  apply Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr geom⟩
  apply Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr (fun p hp => decide_eq_true (paint_bound G sat.prop uv t f inj cover shape bad p hp))⟩
  apply decide_eq_true
  simp only [total_sum,cell]
  exact ⟨totalD,by omega,by omega⟩

#print axioms model_cut
private theorem label_subcubic (R : Finset V) (six : R.card=6)
    (five : (G.induce (R:Set V)).edgeFinset.card=5) (con : (G.induce (R:Set V)).Connected)
    (sub : ∀ z∈R,(G.neighborFinset z∩R).card≤3) :
    ∃ (t : Fin 4) (f : Fin 6 → V),Function.Injective f ∧ R=univ.image f ∧
      ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors t i := by
  classical
  let H := G.induce (R:Set V)
  have size : Fintype.card (R:Set V)=6 := (Fintype.card_coe R).trans six
  obtain ⟨g,inj,earlier⟩ := connected_order H con size 5 (by decide)
  let f (i : Fin 6) : V := (g i).val
  have fi : Function.Injective f := fun _ _ h => inj (Subtype.ext h)
  have sur : Function.Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [six]⟩ |>.2
  have cover : R=univ.image f := by
    ext w
    constructor
    · intro wm
      obtain ⟨i,hi⟩ := sur ⟨w,wm⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    · intro m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact (g i).prop
  have edge (j : Fin 6) (pos : 0<j.val) : ∃ i : Fin j.val,G.Adj (f ⟨i.val,by omega⟩) (f j) := by
    obtain ⟨i,lt,e⟩ := earlier j pos
    exact ⟨⟨i.val,lt⟩,e⟩
  obtain ⟨a0,e1⟩ := edge 1 (by decide)
  obtain ⟨a,e2⟩ := edge 2 (by decide)
  obtain ⟨b,e3⟩ := edge 3 (by decide)
  obtain ⟨c,e4⟩ := edge 4 (by decide)
  obtain ⟨d,e5⟩ := edge 5 (by decide)
  let p := parent a b c d
  have first : a0.val=0 := by have := a0.isLt; change _<1 at this; omega
  have pa (j : Fin 6) (pos : 0<j.val) : G.Adj (f (p j)) (f j) := by
    fin_cases j
    · contradiction
    · change G.Adj (f 0) (f 1)
      convert e1 using 2; exact Fin.ext first.symm
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  let N (i : Fin 6) := (children p i).image f
  have inside (i : Fin 6) : N i⊆mask G R (f i) := by
    intro w wm
    obtain ⟨j,jm,rfl⟩ := mem_image.mp wm
    refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,(g j).prop⟩
    rcases (mem_filter.mp jm).2 with ⟨lt,eq⟩|⟨lt,eq⟩
    · exact eq ▸ pa j (by omega)
    · exact eq ▸ (pa i (by omega)).symm
  have whole := FiveHighParts.induced_volume G R
  rw [five] at whole
  have pull (F : V → ℕ) : (∑ x∈R,F x)=∑ i,F (f i) := by
    rw [cover,sum_image (fun _ _ _ _ eq => fi eq)]
  rw [pull] at whole
  have cnt (i) : (N i).card=(children p i).card := card_image_of_injective _ fi
  have sums : (∑ i,(N i).card)=∑ i,(mask G R (f i)).card := by
    simp only [cnt]; exact (tree_sum a b c d).trans whole.symm
  have eq (i : Fin 6) : N i=mask G R (f i) :=
    eq_of_subset_of_card_le (inside i) (((sum_eq_sum_iff_of_le (fun j _ => card_le_card (inside j))).mp sums i (mem_univ i)).ge)
  have short (i : Fin 6) : (children p i).card≤3 := by rw [←cnt,eq]; exact sub _ (g i).prop
  obtain ⟨wi,rel⟩ := atlas a b c d short
  let w := witness a b c d
  have ws : Function.Surjective w.2 := Finite.surjective_of_injective wi
  refine ⟨w.1,f ∘ w.2,fi.comp wi,?_,?_⟩
  · rw [cover,image_comp,Finset.image_univ_of_surjective ws]
  · intro i j
    rw [←rel i j]
    change G.Adj (f (w.2 i)) (f (w.2 j)) ↔ w.2 j∈children p (w.2 i)
    have iff : f (w.2 j)∈N (w.2 i) ↔ w.2 j∈children p (w.2 i) := by simp [N,fi.eq_iff]
    rw [←iff,eq]
    simp [mask,show f (w.2 j)∈R from (g (w.2 j)).prop]

/-- At 86 edges, five or more edges among six common nonneighbours of an
adjacent pair give a seventeen-edge cut of the entire graph. -/
theorem five_or_more_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → 5≤(G.induce (R:Set V)).edgeFinset.card → ∃ c : V → Bool,lossOn G univ c≤34 := by
  intro R six many
  by_contra bad
  have bound := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).1
  change (G.induce (R:Set V)).edgeFinset.card≤5 at bound
  have five := Nat.le_antisymm bound many
  obtain ⟨tree,sub⟩ := Broom.subcubic_tree_necessary G sat order mass cap uv six five bad
  obtain ⟨t,f,inj,cover,shape⟩ := label_subcubic G R six five tree.connected sub
  exact bad (model_cut G sat order mass.ge cap uv t f inj cover shape)

#print axioms five_or_more_cut

/-- Every edge joining two degree-eight vertices of a counterexample at
86 edges leaves at most four edges among their six common nonneighbours. -/
theorem full_edge_at_most_four (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=8) (dv : G.degree v=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 ∧ (G.induce (R:Set V)).edgeFinset.card≤4 := by
  intro R
  have six := (CommonLeaves.full_edge_sparse G sat order mass.ge cap uv du dv bad).1
  refine ⟨six,?_⟩
  by_contra! many
  exact bad (five_or_more_cut G sat order mass cap uv six many)

#print axioms full_edge_at_most_four
end Erdos23AdjacentNine.FiveTrees
