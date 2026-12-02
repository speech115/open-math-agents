import CoreFive

/-! Track the overlap of each tree vertex with the isolated vertex on both
root sides. A row must use the same overlap on every incident tree edge. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.TreeOverlap
open Broom (Counts)
open CoreFive (neighbors)
open private CoreFive.degrees from CoreFive
open private FourBlocks.rows from FourBlocks
open private FiveTrees.total FiveTrees.paint from FiveTrees

private abbrev Overlap := ℕ × ℕ
private def area (r : Counts) := r.a*r.b

private def grid (z p : Counts) : List Overlap := do
  let a ← List.range (min z.a p.a+1)
  let b ← List.range (min z.b p.b+1)
  guard (0<a+b)
  pure (a,b)

private theorem on_grid (z p : Counts) (h : Overlap) (a : h.1≤min z.a p.a)
    (b : h.2≤min z.b p.b) (pos : 0<h.1+h.2) : h∈grid z p := by
  rcases h with ⟨i,j⟩
  unfold grid
  apply List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le a),?_⟩
  apply List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le b),?_⟩
  have hp : 0 < i + j := pos
  simp [hp]

-- An edge links disjoint row supports in each coordinate. Once the
-- overlap at p is fixed, the largest possible overlap at q gives a bound.
private def reach (D : ℕ) (z p q : Counts) (h : Overlap) : Bool :=
  let i := min q.a (z.a-h.1)
  let j := min q.b (z.b-h.2)
  decide (0 < i + j ∧ area z+area p+area q+D≤22+h.1*h.2+i*j)

private def linked (D : ℕ) (z p q : Counts) (h k : Overlap) : Bool :=
  decide (h.1+k.1≤z.a ∧ h.2+k.2≤z.b ∧
    area z+area p+area q+D≤22+h.1*h.2+k.1*k.2)

private theorem can_reach (D : ℕ) (z p q : Counts) (h k : Overlap)
    (hk : k∈grid z q) (ok : linked D z p q h k=true) : reach D z p q h=true := by
  obtain ⟨a,am,tail⟩ := List.mem_flatMap.mp hk
  obtain ⟨b,bm,rest⟩ := List.mem_flatMap.mp tail
  by_cases pos : 0<a+b
  · have eq : k=(a,b) := by simpa [pos] using rest
    subst k
    have ia := List.mem_range.mp am
    have ib := List.mem_range.mp bm
    obtain ⟨sa,sb,total⟩ := of_decide_eq_true ok
    change h.1+a≤z.a at sa; change h.2+b≤z.b at sb
    have l : a≤min q.a (z.a-h.1) := by omega
    have r : b≤min q.b (z.b-h.2) := by omega
    have product := Nat.mul_le_mul l r
    apply decide_eq_true
    change area z+area p+area q+D≤22+h.1*h.2+a*b at total
    exact ⟨by omega,by omega⟩
  · simp only [guard,if_neg pos,List.bind_eq_flatMap] at rest
    exact (List.not_mem_nil rest).elim

private def children (D : ℕ) (z p : Counts) (n : ℕ) :=
  (FourBlocks.rows D n).filter fun q =>
    decide (z.d+p.d+q.d≤D ∧ p.a+q.a≤7 ∧ p.b+q.b≤7) &&
    (grid z p).any (reach D z p q)

private def tests (fork : Bool) : List (ℕ × ℕ) :=
  if fork then [(6,0),(57,0),(10,2),(53,2),(7,0),(56,0)] else [(6,0),(56,0),(20,2),(34,2)]

private def expensive (fork : Bool) (r : Fin 6 → Counts) :=
  (tests fork).all fun c => decide (34<c.2+2*FiveTrees.total
    (fun i => if FiveTrees.paint c.1 i then (r i).a else (r i).b))

-- On the path 4,1,3,2, the same two middle overlaps must certify all
-- three edges. Testing each edge separately would lose this constraint.
private def pathFits (D : ℕ) (z p c a q : Counts) :=
  (grid z p).any fun h => reach D z p a h && (
  (grid z c).any fun k => linked D z p c h k && reach D z c q k)

private def scan (D : ℕ) (fork : Bool) (z p : Counts) : Bool :=
  (children D z p 2).any fun c =>
  (children D z c (CoreFive.degrees fork 2)).any fun q =>
  z.d+p.d+c.d+q.d≤D && (
  (children D z p 1).any fun a =>
  z.d+p.d+c.d+q.d+a.d≤D && (
  (children D z (if fork then p else q) 1).any fun b =>
  z.d+p.d+c.d+q.d+a.d+b.d=D && expensive fork ![z,p,q,c,a,b] && pathFits D z p c a q))

private def block (D : ℕ) (fork : Bool) (z : Counts) :=
  (FourBlocks.rows D (CoreFive.degrees fork 1)).all fun p => !(scan D fork z p)

-- Each block covers every isolate row for one deficit and one tree shape.
private def clear (D : ℕ) (fork : Bool) := (FourBlocks.rows D 0).all (block D fork)

set_option maxHeartbeats 3000000 in
private theorem clear_0_false : clear 0 false=true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem clear_0_true : clear 0 true=true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem clear_1_false : clear 1 false=true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem clear_1_true : clear 1 true=true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem clear_2_false : clear 2 false=true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem clear_2_true : clear 2 true=true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem clear_3_false : clear 3 false=true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem clear_3_true : clear 3 true=true := by decide +kernel

private theorem all_clear (D : ℕ) (small : D≤3) (fork : Bool) : clear D fork=true := by
  have casesD : D=0 ∨ D=1 ∨ D=2 ∨ D=3 := by omega
  rcases casesD with rfl | rfl | rfl | rfl
  · cases fork
    · exact clear_0_false
    · exact clear_0_true
  · cases fork
    · exact clear_1_false
    · exact clear_1_true
  · cases fork
    · exact clear_2_false
    · exact clear_2_true
  · cases fork
    · exact clear_3_false
    · exact clear_3_true

private theorem internal_cost : ∀ fork : Bool,∀ p∈tests fork,
    (∑ i,∑ j,if j∈neighbors fork i ∧ FiveTrees.paint p.1 i=FiveTrees.paint p.1 j then 1 else 0)=p.2 := by decide

open scoped Classical
open private mask mask_disjoint mono from AdjacentNine
open private Broom.tint_lower Broom.pieces from Broom
open private FourBlocks.frame FourBlocks.vertex from FourBlocks
open private DenseThirteen.holes from Thirteen
open private IsolateBoxes.triple IsolateBoxes.overlap from IsolateBoxes
open private SixCycleCut.nonedge_common from SixCycleCut
open private FiveTrees.total_sum from FiveTrees
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Whenever the six common nonneighbours of adjacent roots span four edges,
the graph has a bipartition losing at most seventeen edges. -/
theorem four_edges_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six four
  by_contra bad
  let D := ∑ x∈R,(8-G.degree x)
  have small : D≤3 := CoreFive.four_edges_deficit_at_most_three G sat order mass cap uv six four bad
  obtain ⟨fork,f,inj,cover,shape⟩ := CoreFive.path_or_fork G sat order mass cap uv six four bad
  change R=univ.image f at cover
  let r (i : Fin 6) := FourBlocks.vertex G A B (f i)
  have pull (F : V → ℕ) : (∑ x∈R,F x)=∑ i,F (f i) := by rw [cover,sum_image fun _ _ _ _ eq => inj eq]
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have count (i : Fin 6) : (G.neighborFinset (f i)∩R).card=(neighbors fork i).card := by
    have eq : G.neighborFinset (f i)∩R=(neighbors fork i).image f := by
      ext y
      constructor
      · intro m
        obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ (mem_inter.mp m).2)
        exact mem_image_of_mem f ((shape i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
      · intro m
        obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((shape i j).mpr jm),inside j⟩
    rw [eq,card_image_of_injective _ inj]
  have iso : G.neighborFinset (f 0)∩R=∅ := card_eq_zero.mp ((count 0).trans (by cases fork <;> decide))
  obtain ⟨holes,rows⟩ := FourBlocks.frame G sat order mass.ge cap uv six four bad
  change (DenseThirteen.holes G A B).card+D≤22 at holes
  have row (i) : r i∈FourBlocks.rows D (CoreFive.degrees fork i) := by
    have h := rows (f i) (inside _)
    change r i∈FourBlocks.rows D (G.neighborFinset (f i)∩R).card at h
    rwa [count,(by decide : ∀ b : Bool,∀ j,(neighbors b j).card=CoreFive.degrees b j) fork i] at h
  have pay : (r 0).d+(r 1).d+(r 3).d+(r 2).d+(r 4).d+(r 5).d=D := by
    have h := pull (fun x => 8-G.degree x)
    change D=∑ i,(r i).d at h
    rw [←FiveTrees.total_sum] at h
    dsimp only [FiveTrees.total] at h; omega
  let h (i : Fin 6) : Overlap :=
    ⟨(mask G A (f i)∩mask G A (f 0)).card,(mask G B (f i)∩mask G B (f 0)).card⟩
  have no (x) (xm : x∈R) : ¬G.Adj (f 0) x := fun e => notMem_empty x
    (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xm⟩ : x∈G.neighborFinset (f 0)∩R))
  have gridOK (i : Fin 6) (ne : i≠0) : h i∈grid (r 0) (r i) := by
    have n : f i≠f 0 := fun e => ne (inj e)
    obtain ⟨x,ix,zx⟩ := SixCycleCut.nonedge_common G sat n (fun e => no (f i) (inside i) e.symm)
    have xw : x∈A∪B := by by_contra nx; exact no x (mem_compl.mpr nx) zx
    have hit (S : Finset V) (xs : x∈S) : 0<(mask G S (f i)∩mask G S (f 0)).card := card_pos.mpr ⟨x,mem_inter.mpr
      ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ix,xs⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zx,xs⟩⟩⟩
    apply on_grid _ _ _ (le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left))
      (le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left))
    rcases mem_union.mp xw with xa|xb
    · exact Nat.add_pos_left (hit A xa) _
    · exact Nat.add_pos_right _ (hit B xb)
  have link (i j : Fin 6) (m : j∈neighbors fork i) : linked D (r 0) (r i) (r j) (h i) (h j)=true := by
    have e := (shape i j).mpr m
    have l := Broom.pieces (J:=mask G A (f 0)) (mask_disjoint G sat.prop A e)
    have b := Broom.pieces (J:=mask G B (f 0)) (mask_disjoint G sat.prop B e)
    have geo := IsolateBoxes.triple G sat.prop A B (f 0) (f i) (f j)
    simp only [if_pos e,Nat.add_zero,IsolateBoxes.overlap,inter_comm (mask G A (f 0)),inter_comm (mask G B (f 0))] at geo
    change area (r 0)+area (r i)+area (r j)≤(DenseThirteen.holes G A B).card+
      (h i).1*(h i).2+(h j).1*(h j).2 at geo
    exact decide_eq_true ⟨l,b,by omega⟩
  have child (i j : Fin 6) (ni : i≠0) (nj : j≠0) (m : j∈neighbors fork i)
      (budget : (r 0).d+(r i).d+(r j).d≤D) : r j∈children D (r 0) (r i) (CoreFive.degrees fork j) := by
    have e := (shape i j).mpr m
    have side (K : Finset V) (w : V) (wm : w∈K) (kc : K.card≤8) (no : ∀ l : Fin 6,¬G.Adj (f l) w) :
        (mask G K (f i)).card+(mask G K (f j)).card≤7 := by
      have inc (l) : mask G K (f l)⊆K.erase w := fun t ht =>
        mem_erase.mpr ⟨fun eq => no l (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1),(mem_inter.mp ht).2⟩
      have le := card_le_card (union_subset (inc i) (inc j))
      rw [card_union_of_disjoint (mask_disjoint G sat.prop K e),card_erase_of_mem wm] at le; omega
    have noA (l : Fin 6) (a : G.Adj (f l) v) := (mem_compl.mp (inside l)) (mem_union_right A ((G.mem_neighborFinset _ _).mpr a.symm))
    have noB (l : Fin 6) (a : G.Adj (f l) u) := (mem_compl.mp (inside l)) (mem_union_left B ((G.mem_neighborFinset _ _).mpr a.symm))
    have a := side A v ((G.mem_neighborFinset _ _).mpr uv) (by simpa [A] using cap u) noA
    have b := side B u ((G.mem_neighborFinset _ _).mpr uv.symm) (by simpa [B] using cap v) noB
    exact List.mem_filter.mpr ⟨row j,Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨budget,a,b⟩,
      List.any_eq_true.mpr ⟨h i,gridOK i ni,can_reach _ _ _ _ _ _ (gridOK j nj) (link i j m)⟩⟩⟩
  have hi : expensive fork r=true := by
    apply List.all_eq_true.mpr
    intro p hp
    apply decide_eq_true
    let g (x : V) := decide (x∈(univ.filter fun i => FiveTrees.paint p.1 i=true).image f)
    have gf (i : Fin 6) : g (f i)=FiveTrees.paint p.1 i := by simp [g,inj.eq_iff]
    have loss : lossOn G R g=p.2 := by
      unfold lossOn mono
      rw [pull]
      simp_rw [pull,gf,shape]
      exact internal_cost fork p hp
    have lo := Broom.tint_lower G sat.prop uv bad g
    change 34<lossOn G R g+2*(∑ x∈R,if g x then _ else _) at lo
    rw [loss,pull] at lo
    simpa only [gf,FiveTrees.total_sum,r,FourBlocks.vertex,A,B] using lo
  have path : pathFits D (r 0) (r 1) (r 3) (r 4) (r 2)=true := by
    apply List.any_eq_true.mpr ⟨h 1,gridOK 1 (by decide),?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨can_reach _ _ _ _ _ _ (gridOK 4 (by decide)) (link 1 4 (by cases fork <;> decide)),?_⟩
    exact List.any_eq_true.mpr ⟨h 3,gridOK 3 (by decide),Bool.and_eq_true_iff.mpr
      ⟨link 1 3 (by cases fork <;> decide),can_reach _ _ _ _ _ _ (gridOK 2 (by decide)) (link 3 2 (by cases fork <;> decide))⟩⟩
  have re : ![r 0,r 1,r 2,r 3,r 4,r 5]=r := by funext i; fin_cases i <;> rfl
  have c3 := child 1 3 (by decide) (by decide) (by cases fork <;> decide) (by omega)
  have c2 := child 3 2 (by decide) (by decide) (by cases fork <;> decide) (by omega)
  have c4 := child 1 4 (by decide) (by decide) (by cases fork <;> decide) (by omega)
  have c5 : r 5∈children D (r 0) (if fork then r 1 else r 2) 1 := by
    cases fork
    · exact child 2 5 (by decide) (by decide) (by decide) (by omega)
    · exact child 1 5 (by decide) (by decide) (by decide) (by omega)
  have hit : scan D fork (r 0) (r 1)=true := by
    unfold scan
    apply List.any_eq_true.mpr ⟨r 3,by simpa only [(by decide : ∀ b : Bool,CoreFive.degrees b 3=2) fork] using c3,?_⟩
    apply List.any_eq_true.mpr ⟨r 2,c2,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 4,by simpa only [(by decide : ∀ b : Bool,CoreFive.degrees b 4=1) fork] using c4,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨r 5,c5,?_⟩
    simp [pay,re,hi,path]
  have cz := (List.all_eq_true.mp (show (FourBlocks.rows D 0).all (block D fork)=true from all_clear D small fork)) (r 0)
    (by simpa only [(by decide : ∀ b : Bool,CoreFive.degrees b 0=0) fork] using row 0)
  have nohit := (List.all_eq_true.mp (show (FourBlocks.rows D (CoreFive.degrees fork 1)).all _=true from cz)) (r 1) (row 1)
  change (!scan D fork (r 0) (r 1))=true at nohit
  simp [hit] at nohit

#print axioms four_edges_cut

/-- Any counterexample with six common nonneighbours now spans at most three
edges on those vertices. -/
theorem at_most_three_residual_edges (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) → (G.induce (R:Set V)).edgeFinset.card≤3 := by
  intro R six bad
  rcases SquareWide.four_edges_unique_isolate G sat order mass cap uv six bad with small|⟨four,_⟩
  · exact small
  · exact (bad (four_edges_cut G sat order mass cap uv six four)).elim

#print axioms at_most_three_residual_edges
end Erdos23AdjacentNine.TreeOverlap
