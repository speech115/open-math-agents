import FiveTrees

/-! Four residual edges. If one edge is a component, the other four
vertices form a three-edge tree. Compare a leaf edge of that tree with
the separate edge. Their attachment rectangles count missing pairs
between the two root neighbourhoods. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FourBlocks
open Broom (Counts)

private def rows (D n : ℕ) : List Counts := do
  let d ← List.range (D+1)
  let a ← List.range 7
  let b := 8-n-d-a
  guard (0<a ∧ 0<b ∧ a+b+d+n=8 ∧ D+d+2*max a b≤12)
  pure ⟨a,b,d⟩

private theorem in_rows (D n : ℕ) (r : Counts) (sm : r.d≤D) (ha : 0<r.a) (hb : 0<r.b)
    (size : r.a+r.b+r.d+n=8) (cap : D+r.d+2*max r.a r.b≤12) : r∈rows D n := by
  obtain ⟨a,b,d⟩ := r
  dsimp only at *
  have := Nat.le_max_left a b
  unfold rows
  change _∈List.flatMap _ _
  apply List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  simp [show 8-n-d-a=b by omega,ha,hb,size,cap]

private theorem row_size {D n : ℕ} {r : Counts} (h : r∈rows D n) :
    r.a+r.b+r.d+n=8 := by
  unfold rows at h
  obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hd
  by_cases ok : 0<a ∧ 0<8-n-d-a ∧ a+(8-n-d-a)+d+n=8 ∧ D+d+2*max a (8-n-d-a)≤12
  · have eq : r=⟨a,8-n-d-a,d⟩ := by simpa [ok] using ha
    exact eq ▸ ok.2.2.1
  · simp only [guard,if_neg ok,List.bind_eq_flatMap] at ha
    change r ∈ ([] : List Counts) at ha
    exact (List.not_mem_nil ha).elim

-- The four intersections of a vertex with the two endpoint rectangles,
-- in row and column coordinates respectively.
private structure Profile where
  r : Counts
  ap : ℕ
  aq : ℕ
  bp : ℕ
  bq : ℕ
  deriving DecidableEq

private def area (r : Counts) := r.a*r.b
private def used (x : Profile) := x.ap*x.bp+x.aq*x.bq

private def overlaps (D : ℕ) (p q r : Counts) : List Profile := do
  guard (p.d+q.d+r.d≤D)
  let ap ← List.range (min r.a p.a+1)
  let aq ← List.range (min (r.a-ap) q.a+1)
  let bp ← List.range (min r.b p.b+1)
  let bq ← List.range (min (r.b-bp) q.b+1)
  let x := Profile.mk r ap aq bp bq
  guard (0 < ap+bp ∧ 0 < aq+bq ∧ area p+area q+area r+D≤22+used x)
  pure x

private def options (D n : ℕ) (p q : Counts) : List Profile := (rows D n).flatMap (overlaps D p q)

private theorem in_overlaps (D : ℕ) (p q : Counts) (x : Profile)
    (pay : p.d+q.d+x.r.d≤D)
    (ap : x.ap≤p.a) (aq : x.aq≤q.a) (bp : x.bp≤p.b) (bq : x.bq≤q.b)
    (aw : x.ap+x.aq≤x.r.a) (bw : x.bp+x.bq≤x.r.b)
    (tp : 0<x.ap+x.bp) (tq : 0<x.aq+x.bq) (cost : area p+area q+area x.r+D≤22+used x) :
    x∈overlaps D p q x.r := by
  rcases x with ⟨r,i,j,k,l⟩
  dsimp only at *
  unfold overlaps
  change _∈List.flatMap _ _
  apply List.mem_flatMap.mpr ⟨⟨⟩,by simp [pay],?_⟩
  apply List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr ⟨l,List.mem_range.mpr (by omega),?_⟩
  simp [tp,tq,cost]

private def possible (D : ℕ) (p q : Counts) : Bool :=
  decide (p.d+q.d≤D ∧ p.a+q.a≤7 ∧ p.b+q.b≤7 ∧
    D+Nat.dist (p.a+q.b) (p.b+q.a)≤4 ∧ area p+area q+D≤22) &&
  (options D 1 p q).any fun x =>
  ([1,2,3] : List ℕ).any fun n =>
  (options D n p q).any fun y =>
  decide (p.d+q.d+x.r.d+y.r.d≤D ∧ x.ap+y.ap≤p.a ∧ x.aq+y.aq≤q.a ∧
    x.bp+y.bp≤p.b ∧ x.bq+y.bq≤q.b ∧
    area p+area q+area x.r+area y.r+D≤22+used x+used y)

private theorem impossible : ∀ D : Fin 5,∀ p∈rows D.val 1,∀ q∈rows D.val 1,possible D.val p q=false := by
  intro D
  fin_cases D <;> decide +kernel

open scoped Classical
open private ComponentCut.orientation_lower from ComponentCut
open private mask mask_add mask_disjoint neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private DenseThirteen.holes from Thirteen
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private SixCycleCut.nonedge_common from SixCycleCut
open private HubStar.touches from HubStar
open private Broom.pieces from Broom
open private ResidualTree.three_vertices ResidualTree.vol from ResidualTree
variable {V : Type*} [Fintype V] (G : SimpleGraph V)


private noncomputable def vertex (A B : Finset V) (i : V) : Counts :=
  ⟨(mask G A i).card,(mask G B i).card,8-G.degree i⟩

private noncomputable def profileOf (A B : Finset V) (p q i : V) : Profile :=
  ⟨vertex G A B i,(mask G A i∩mask G A p).card,(mask G A i∩mask G A q).card,
    (mask G B i∩mask G B p).card,(mask G B i∩mask G B q).card⟩

private theorem frame (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let D := ∑ i∈R,(8-G.degree i)
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (DenseThirteen.holes G A B).card+D≤22 ∧ ∀ i∈R,vertex G A B i∈rows D (mask G R i).card := by
  classical
  intro A B R D six four bad
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
  let d (x : V) := 8-G.degree x
  let a (x : V) := (mask G A x).card
  let b (x : V) := (mask G B x).card
  let k (x : V) := (mask G R x).card
  have capA : A.card≤8 := by simpa [A] using cap u
  have capB : B.card≤8 := by simpa [B] using cap v
  let H := DenseThirteen.holes G A B
  have ident := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ x∈A,(B\G.neighborFinset x).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at ident
  rw [←SixIsolateCut.holes_sum,four,six] at ident
  have ab64 := Nat.mul_le_mul capA capB
  have holes : H.card+D≤22 := by dsimp only [H]; omega
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have deg (x) : a x+b x+k x+d x=8 := by
    have t := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B sep] at t
    change (G.neighborFinset x∩univ).card=a x+b x+k x at t
    rw [inter_univ,G.card_neighborFinset_eq_degree] at t
    have := cap x
    dsimp only [d]; omega
  have pivot (x) (xm : x∈R) : D+d x+2*max (a x) (b x)≤12 := by
    have fail := fun h => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six x xm
      ⟨g,fun i im j jm ij => proper i (mem_erase.mp im).2 j (mem_erase.mp jm).2 ij⟩ h)
    change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+D+d x+2*max (a x) (b x) at fail
    rw [four] at fail
    omega
  let r (w : V) : Counts := vertex G A B w
  have rowOK (w) (wr : w∈R) : r w∈rows D (k w) := by
    have rev : w∈(B∪A)ᶜ := by rwa [union_comm]
    have dw := single_le_sum (s:=R) (f:=d) (fun _ _ => Nat.zero_le _) wr
    exact in_rows D _ _ dw (HubStar.touches G sat uv wr) (HubStar.touches G sat uv.symm rev)
      (by have h := deg w; change a w+b w+d w+k w=8; omega) (pivot w wr)
  exact ⟨holes,rowOK⟩

private def jointOK (D : ℕ) (p q : Counts) (x y : Profile) :=
  p.d+q.d+x.r.d+y.r.d≤D ∧ x.ap+y.ap≤p.a ∧ x.aq+y.aq≤q.a ∧
  x.bp+y.bp≤p.b ∧ x.bq+y.bq≤q.b ∧
  area p+area q+area x.r+area y.r+D≤22+used x+used y

private def room (p q : Counts) := p.a+q.a≤7 ∧ p.b+q.b≤7
private instance (p q : Counts) : Decidable (room p q) := by unfold room; infer_instance
private instance (D : ℕ) (p q : Counts) (x y : Profile) : Decidable (jointOK D p q x y) := by unfold jointOK; infer_instance

private def pathCost (p q l : Counts) (t : Bool) :=
  if t then p.a+q.b+l.a else p.b+q.a+l.b

-- Keep a single copy of each feasible triple of row sizes before testing
-- their possible intersections across the two components.
private structure Triple where
  p : Counts
  q : Counts
  l : Counts
  deriving DecidableEq

private def sizeOK (D : ℕ) (p q : Counts) := room p q ∧ area p+area q+D≤22
private instance (D : ℕ) (p q : Counts) : Decidable (sizeOK D p q) := by unfold sizeOK; infer_instance

private def triples (D : ℕ) : List Triple := do
  let p ← rows D 1
  let q ← rows D 2
  let l ← rows D 1
  guard (sizeOK D p q ∧ sizeOK D l q ∧ p.d+q.d+l.d≤D ∧
    D+Nat.dist (pathCost p q l true) (pathCost p q l false)≤4)
  pure ⟨p,q,l⟩

private theorem in_triples (D : ℕ) (p q l : Counts)
    (hp : p∈rows D 1) (hq : q∈rows D 2) (hl : l∈rows D 1)
    (pq : sizeOK D p q) (lq : sizeOK D l q) (pay : p.d+q.d+l.d≤D)
    (gap : D+Nat.dist (pathCost p q l true) (pathCost p q l false)≤4) :
    ⟨p,q,l⟩∈triples D := by
  unfold triples
  apply List.mem_flatMap.mpr ⟨p,hp,?_⟩
  apply List.mem_flatMap.mpr ⟨q,hq,?_⟩
  apply List.mem_flatMap.mpr ⟨l,hl,?_⟩
  simp [pq,lq,pay,gap]

-- Fix the row counts before trying the four overlap sizes for each row.
private def hasPair (D : ℕ) (a b : Triple) : Bool :=
  decide (a.p.d+a.q.d+b.p.d+b.q.d+a.l.d+b.l.d=D ∧
    ∀ t z : Bool,18≤pathCost a.p a.q a.l t+pathCost b.p b.q b.l z) &&
  (overlaps D a.p a.q b.p).any fun x =>
  (overlaps D a.p a.q b.q).any fun y =>
  decide (jointOK D a.p a.q x y)

-- Check the compact tables against the row enumeration, then check each
-- block of four left triples independently against every right triple.
private def blocks : Fin 5 → List (List Triple) :=
  ![[[⟨⟨3,4,0⟩,⟨3,3,0⟩,⟨3,4,0⟩⟩,⟨⟨3,4,0⟩,⟨3,3,0⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨4,2,0⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨2,4,0⟩,⟨4,3,0⟩⟩],
    [⟨⟨4,3,0⟩,⟨3,3,0⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨3,3,0⟩,⟨4,3,0⟩⟩]],
   [[⟨⟨2,5,0⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨3,3,0⟩,⟨3,4,0⟩⟩,⟨⟨3,4,0⟩,⟨3,3,0⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨3,3,0⟩,⟨2,4,1⟩⟩],
    [⟨⟨3,4,0⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩,⟨⟨3,4,0⟩,⟨3,3,0⟩,⟨4,2,1⟩⟩,⟨⟨3,4,0⟩,⟨4,2,0⟩,⟨3,3,1⟩⟩,⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩],
    [⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨5,2,0⟩⟩,⟨⟨3,4,0⟩,⟨3,2,1⟩,⟨3,4,0⟩⟩,⟨⟨3,4,0⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩],
    [⟨⟨4,3,0⟩,⟨2,4,0⟩,⟨3,3,1⟩⟩,⟨⟨4,3,0⟩,⟨3,3,0⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨3,3,0⟩,⟨4,3,0⟩⟩,⟨⟨4,3,0⟩,⟨3,3,0⟩,⟨2,4,1⟩⟩],
    [⟨⟨4,3,0⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩,⟨⟨4,3,0⟩,⟨3,3,0⟩,⟨4,2,1⟩⟩,⟨⟨4,3,0⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨2,3,1⟩,⟨4,3,0⟩⟩],
    [⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨2,5,0⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨5,2,0⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩],
    [⟨⟨2,4,1⟩,⟨3,3,0⟩,⟨3,4,0⟩⟩,⟨⟨2,4,1⟩,⟨3,3,0⟩,⟨4,3,0⟩⟩,⟨⟨3,3,1⟩,⟨2,4,0⟩,⟨4,3,0⟩⟩,⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨3,4,0⟩⟩],
    [⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨4,3,0⟩⟩,⟨⟨3,3,1⟩,⟨4,2,0⟩,⟨3,4,0⟩⟩,⟨⟨4,2,1⟩,⟨3,3,0⟩,⟨3,4,0⟩⟩,⟨⟨4,2,1⟩,⟨3,3,0⟩,⟨4,3,0⟩⟩]],
   [[⟨⟨2,5,0⟩,⟨3,2,1⟩,⟨4,2,1⟩⟩,⟨⟨2,5,0⟩,⟨2,2,2⟩,⟨4,3,0⟩⟩,⟨⟨2,5,0⟩,⟨2,2,2⟩,⟨5,2,0⟩⟩,⟨⟨3,4,0⟩,⟨4,2,0⟩,⟨3,2,2⟩⟩],
    [⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨2,4,1⟩⟩,⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨3,3,1⟩⟩],
    [⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨4,2,1⟩⟩,⟨⟨3,4,0⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨3,2,1⟩,⟨3,3,1⟩⟩,⟨⟨3,4,0⟩,⟨3,2,1⟩,⟨4,2,1⟩⟩],
    [⟨⟨3,4,0⟩,⟨1,3,2⟩,⟨3,4,0⟩⟩,⟨⟨3,4,0⟩,⟨1,3,2⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨2,2,2⟩,⟨3,4,0⟩⟩,⟨⟨3,4,0⟩,⟨2,2,2⟩,⟨4,3,0⟩⟩],
    [⟨⟨3,4,0⟩,⟨2,2,2⟩,⟨5,2,0⟩⟩,⟨⟨3,4,0⟩,⟨3,1,2⟩,⟨4,3,0⟩⟩,⟨⟨4,3,0⟩,⟨2,4,0⟩,⟨2,3,2⟩⟩,⟨⟨4,3,0⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩],
    [⟨⟨4,3,0⟩,⟨2,3,1⟩,⟨2,4,1⟩⟩,⟨⟨4,3,0⟩,⟨2,3,1⟩,⟨3,3,1⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩],
    [⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨2,4,1⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨3,3,1⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨4,2,1⟩⟩,⟨⟨4,3,0⟩,⟨1,3,2⟩,⟨3,4,0⟩⟩],
    [⟨⟨4,3,0⟩,⟨2,2,2⟩,⟨2,5,0⟩⟩,⟨⟨4,3,0⟩,⟨2,2,2⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨2,2,2⟩,⟨4,3,0⟩⟩,⟨⟨4,3,0⟩,⟨3,1,2⟩,⟨3,4,0⟩⟩],
    [⟨⟨4,3,0⟩,⟨3,1,2⟩,⟨4,3,0⟩⟩,⟨⟨5,2,0⟩,⟨2,3,1⟩,⟨2,4,1⟩⟩,⟨⟨5,2,0⟩,⟨2,2,2⟩,⟨2,5,0⟩⟩,⟨⟨5,2,0⟩,⟨2,2,2⟩,⟨3,4,0⟩⟩],
    [⟨⟨2,4,1⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩,⟨⟨2,4,1⟩,⟨3,3,0⟩,⟨4,2,1⟩⟩,⟨⟨2,4,1⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨2,4,1⟩,⟨2,3,1⟩,⟨4,3,0⟩⟩],
    [⟨⟨2,4,1⟩,⟨2,3,1⟩,⟨5,2,0⟩⟩,⟨⟨2,4,1⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨3,3,1⟩,⟨2,4,0⟩,⟨3,3,1⟩⟩,⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨2,4,1⟩⟩],
    [⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩,⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨4,2,1⟩⟩,⟨⟨3,3,1⟩,⟨4,2,0⟩,⟨3,3,1⟩⟩,⟨⟨3,3,1⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩],
    [⟨⟨3,3,1⟩,⟨2,3,1⟩,⟨4,3,0⟩⟩,⟨⟨3,3,1⟩,⟨3,2,1⟩,⟨3,4,0⟩⟩,⟨⟨3,3,1⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨4,2,1⟩,⟨3,3,0⟩,⟨2,4,1⟩⟩],
    [⟨⟨4,2,1⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩,⟨⟨4,2,1⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨4,2,1⟩,⟨3,2,1⟩,⟨2,5,0⟩⟩,⟨⟨4,2,1⟩,⟨3,2,1⟩,⟨3,4,0⟩⟩],
    [⟨⟨4,2,1⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨2,3,2⟩,⟨2,4,0⟩,⟨4,3,0⟩⟩,⟨⟨3,2,2⟩,⟨4,2,0⟩,⟨3,4,0⟩⟩]],
   [[⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨3,3,1⟩⟩,⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨2,3,2⟩⟩],
    [⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨3,2,2⟩⟩,⟨⟨3,4,0⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨3,2,1⟩,⟨4,2,1⟩⟩,⟨⟨3,4,0⟩,⟨3,2,1⟩,⟨3,2,2⟩⟩],
    [⟨⟨3,4,0⟩,⟨1,3,2⟩,⟨3,4,0⟩⟩,⟨⟨3,4,0⟩,⟨1,3,2⟩,⟨2,4,1⟩⟩,⟨⟨3,4,0⟩,⟨1,3,2⟩,⟨3,3,1⟩⟩,⟨⟨3,4,0⟩,⟨2,2,2⟩,⟨4,3,0⟩⟩],
    [⟨⟨3,4,0⟩,⟨2,2,2⟩,⟨3,3,1⟩⟩,⟨⟨3,4,0⟩,⟨2,2,2⟩,⟨4,2,1⟩⟩,⟨⟨3,4,0⟩,⟨3,1,2⟩,⟨4,2,1⟩⟩,⟨⟨3,4,0⟩,⟨1,2,3⟩,⟨3,4,0⟩⟩],
    [⟨⟨3,4,0⟩,⟨1,2,3⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨2,1,3⟩,⟨4,3,0⟩⟩,⟨⟨4,3,0⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨2,3,1⟩,⟨2,4,1⟩⟩],
    [⟨⟨4,3,0⟩,⟨2,3,1⟩,⟨2,3,2⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨3,3,1⟩⟩],
    [⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨2,3,2⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨3,2,2⟩⟩,⟨⟨4,3,0⟩,⟨1,3,2⟩,⟨2,4,1⟩⟩,⟨⟨4,3,0⟩,⟨2,2,2⟩,⟨3,4,0⟩⟩],
    [⟨⟨4,3,0⟩,⟨2,2,2⟩,⟨2,4,1⟩⟩,⟨⟨4,3,0⟩,⟨2,2,2⟩,⟨3,3,1⟩⟩,⟨⟨4,3,0⟩,⟨3,1,2⟩,⟨4,3,0⟩⟩,⟨⟨4,3,0⟩,⟨3,1,2⟩,⟨3,3,1⟩⟩],
    [⟨⟨4,3,0⟩,⟨3,1,2⟩,⟨4,2,1⟩⟩,⟨⟨4,3,0⟩,⟨1,2,3⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨2,1,3⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨2,1,3⟩,⟨4,3,0⟩⟩],
    [⟨⟨2,4,1⟩,⟨3,3,0⟩,⟨4,2,1⟩⟩,⟨⟨2,4,1⟩,⟨3,3,0⟩,⟨3,2,2⟩⟩,⟨⟨2,4,1⟩,⟨2,3,1⟩,⟨4,3,0⟩⟩,⟨⟨2,4,1⟩,⟨2,3,1⟩,⟨3,3,1⟩⟩],
    [⟨⟨2,4,1⟩,⟨2,3,1⟩,⟨4,2,1⟩⟩,⟨⟨2,4,1⟩,⟨3,2,1⟩,⟨4,2,1⟩⟩,⟨⟨2,4,1⟩,⟨1,3,2⟩,⟨3,4,0⟩⟩,⟨⟨2,4,1⟩,⟨1,3,2⟩,⟨4,3,0⟩⟩],
    [⟨⟨2,4,1⟩,⟨2,2,2⟩,⟨4,3,0⟩⟩,⟨⟨3,3,1⟩,⟨2,4,0⟩,⟨2,3,2⟩⟩,⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩,⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨2,3,2⟩⟩],
    [⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨3,2,2⟩⟩,⟨⟨3,3,1⟩,⟨4,2,0⟩,⟨3,2,2⟩⟩,⟨⟨3,3,1⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨3,3,1⟩,⟨2,3,1⟩,⟨2,4,1⟩⟩],
    [⟨⟨3,3,1⟩,⟨2,3,1⟩,⟨3,3,1⟩⟩,⟨⟨3,3,1⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨3,3,1⟩,⟨3,2,1⟩,⟨3,3,1⟩⟩,⟨⟨3,3,1⟩,⟨3,2,1⟩,⟨4,2,1⟩⟩],
    [⟨⟨3,3,1⟩,⟨1,3,2⟩,⟨3,4,0⟩⟩,⟨⟨3,3,1⟩,⟨2,2,2⟩,⟨3,4,0⟩⟩,⟨⟨3,3,1⟩,⟨2,2,2⟩,⟨4,3,0⟩⟩,⟨⟨3,3,1⟩,⟨3,1,2⟩,⟨4,3,0⟩⟩],
    [⟨⟨4,2,1⟩,⟨3,3,0⟩,⟨2,4,1⟩⟩,⟨⟨4,2,1⟩,⟨3,3,0⟩,⟨2,3,2⟩⟩,⟨⟨4,2,1⟩,⟨2,3,1⟩,⟨2,4,1⟩⟩,⟨⟨4,2,1⟩,⟨3,2,1⟩,⟨3,4,0⟩⟩],
    [⟨⟨4,2,1⟩,⟨3,2,1⟩,⟨2,4,1⟩⟩,⟨⟨4,2,1⟩,⟨3,2,1⟩,⟨3,3,1⟩⟩,⟨⟨4,2,1⟩,⟨2,2,2⟩,⟨3,4,0⟩⟩,⟨⟨4,2,1⟩,⟨3,1,2⟩,⟨3,4,0⟩⟩],
    [⟨⟨4,2,1⟩,⟨3,1,2⟩,⟨4,3,0⟩⟩,⟨⟨2,3,2⟩,⟨2,4,0⟩,⟨3,3,1⟩⟩,⟨⟨2,3,2⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩,⟨⟨2,3,2⟩,⟨3,3,0⟩,⟨4,2,1⟩⟩],
    [⟨⟨2,3,2⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨2,3,2⟩,⟨2,3,1⟩,⟨4,3,0⟩⟩,⟨⟨2,3,2⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨3,2,2⟩,⟨3,3,0⟩,⟨2,4,1⟩⟩],
    [⟨⟨3,2,2⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩,⟨⟨3,2,2⟩,⟨4,2,0⟩,⟨3,3,1⟩⟩,⟨⟨3,2,2⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨3,2,2⟩,⟨3,2,1⟩,⟨3,4,0⟩⟩],
    [⟨⟨3,2,2⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩]],
   [[⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨3,3,1⟩⟩,⟨⟨3,4,0⟩,⟨2,3,1⟩,⟨2,2,3⟩⟩,⟨⟨3,4,0⟩,⟨1,3,2⟩,⟨3,4,0⟩⟩,⟨⟨3,4,0⟩,⟨1,3,2⟩,⟨2,3,2⟩⟩],
    [⟨⟨3,4,0⟩,⟨2,2,2⟩,⟨4,3,0⟩⟩,⟨⟨3,4,0⟩,⟨2,2,2⟩,⟨3,2,2⟩⟩,⟨⟨3,4,0⟩,⟨1,2,3⟩,⟨3,3,1⟩⟩,⟨⟨3,4,0⟩,⟨1,1,4⟩,⟨4,3,0⟩⟩],
    [⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨3,3,1⟩⟩,⟨⟨4,3,0⟩,⟨3,2,1⟩,⟨2,2,3⟩⟩,⟨⟨4,3,0⟩,⟨2,2,2⟩,⟨3,4,0⟩⟩,⟨⟨4,3,0⟩,⟨2,2,2⟩,⟨2,3,2⟩⟩],
    [⟨⟨4,3,0⟩,⟨3,1,2⟩,⟨4,3,0⟩⟩,⟨⟨4,3,0⟩,⟨3,1,2⟩,⟨3,2,2⟩⟩,⟨⟨4,3,0⟩,⟨2,1,3⟩,⟨3,3,1⟩⟩,⟨⟨4,3,0⟩,⟨1,1,4⟩,⟨3,4,0⟩⟩],
    [⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩,⟨⟨3,3,1⟩,⟨3,3,0⟩,⟨2,2,3⟩⟩,⟨⟨3,3,1⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨3,3,1⟩,⟨2,3,1⟩,⟨2,3,2⟩⟩],
    [⟨⟨3,3,1⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩,⟨⟨3,3,1⟩,⟨3,2,1⟩,⟨3,2,2⟩⟩,⟨⟨3,3,1⟩,⟨2,2,2⟩,⟨3,3,1⟩⟩,⟨⟨3,3,1⟩,⟨1,2,3⟩,⟨3,4,0⟩⟩],
    [⟨⟨3,3,1⟩,⟨2,1,3⟩,⟨4,3,0⟩⟩,⟨⟨2,3,2⟩,⟨2,4,0⟩,⟨2,3,2⟩⟩,⟨⟨2,3,2⟩,⟨3,3,0⟩,⟨3,2,2⟩⟩,⟨⟨2,3,2⟩,⟨2,3,1⟩,⟨3,3,1⟩⟩],
    [⟨⟨2,3,2⟩,⟨1,3,2⟩,⟨3,4,0⟩⟩,⟨⟨2,3,2⟩,⟨2,2,2⟩,⟨4,3,0⟩⟩,⟨⟨3,2,2⟩,⟨3,3,0⟩,⟨2,3,2⟩⟩,⟨⟨3,2,2⟩,⟨4,2,0⟩,⟨3,2,2⟩⟩],
    [⟨⟨3,2,2⟩,⟨3,2,1⟩,⟨3,3,1⟩⟩,⟨⟨3,2,2⟩,⟨2,2,2⟩,⟨3,4,0⟩⟩,⟨⟨3,2,2⟩,⟨3,1,2⟩,⟨4,3,0⟩⟩,⟨⟨2,2,3⟩,⟨3,3,0⟩,⟨3,3,1⟩⟩],
    [⟨⟨2,2,3⟩,⟨2,3,1⟩,⟨3,4,0⟩⟩,⟨⟨2,2,3⟩,⟨3,2,1⟩,⟨4,3,0⟩⟩]]]

private theorem faithful : ∀ D : Fin 5,(blocks D).flatten=triples D.val := by
  intro D; fin_cases D <;> decide +kernel

private def audit (D : Fin 5) (i : ℕ) := ((blocks D)[i]?.getD []).all fun a =>
  (blocks D).flatten.all fun b => !hasPair D.val a b

private theorem batch_0_0 : audit 0 0=true := by decide +kernel
private theorem batch_0_1 : audit 0 1=true := by decide +kernel
private theorem batch_1_0 : audit 1 0=true := by decide +kernel
private theorem batch_1_1 : audit 1 1=true := by decide +kernel
private theorem batch_1_2 : audit 1 2=true := by decide +kernel
private theorem batch_1_3 : audit 1 3=true := by decide +kernel
private theorem batch_1_4 : audit 1 4=true := by decide +kernel
private theorem batch_1_5 : audit 1 5=true := by decide +kernel
private theorem batch_1_6 : audit 1 6=true := by decide +kernel
private theorem batch_1_7 : audit 1 7=true := by decide +kernel
private theorem batch_2_0 : audit 2 0=true := by decide +kernel
private theorem batch_2_1 : audit 2 1=true := by decide +kernel
private theorem batch_2_2 : audit 2 2=true := by decide +kernel
private theorem batch_2_3 : audit 2 3=true := by decide +kernel
private theorem batch_2_4 : audit 2 4=true := by decide +kernel
private theorem batch_2_5 : audit 2 5=true := by decide +kernel
private theorem batch_2_6 : audit 2 6=true := by decide +kernel
private theorem batch_2_7 : audit 2 7=true := by decide +kernel
private theorem batch_2_8 : audit 2 8=true := by decide +kernel
private theorem batch_2_9 : audit 2 9=true := by decide +kernel
private theorem batch_2_10 : audit 2 10=true := by decide +kernel
private theorem batch_2_11 : audit 2 11=true := by decide +kernel
private theorem batch_2_12 : audit 2 12=true := by decide +kernel
private theorem batch_2_13 : audit 2 13=true := by decide +kernel
private theorem batch_2_14 : audit 2 14=true := by decide +kernel
private theorem batch_3_0 : audit 3 0=true := by decide +kernel
private theorem batch_3_1 : audit 3 1=true := by decide +kernel
private theorem batch_3_2 : audit 3 2=true := by decide +kernel
private theorem batch_3_3 : audit 3 3=true := by decide +kernel
private theorem batch_3_4 : audit 3 4=true := by decide +kernel
private theorem batch_3_5 : audit 3 5=true := by decide +kernel
private theorem batch_3_6 : audit 3 6=true := by decide +kernel
private theorem batch_3_7 : audit 3 7=true := by decide +kernel
private theorem batch_3_8 : audit 3 8=true := by decide +kernel
private theorem batch_3_9 : audit 3 9=true := by decide +kernel
private theorem batch_3_10 : audit 3 10=true := by decide +kernel
private theorem batch_3_11 : audit 3 11=true := by decide +kernel
private theorem batch_3_12 : audit 3 12=true := by decide +kernel
private theorem batch_3_13 : audit 3 13=true := by decide +kernel
private theorem batch_3_14 : audit 3 14=true := by decide +kernel
private theorem batch_3_15 : audit 3 15=true := by decide +kernel
private theorem batch_3_16 : audit 3 16=true := by decide +kernel
private theorem batch_3_17 : audit 3 17=true := by decide +kernel
private theorem batch_3_18 : audit 3 18=true := by decide +kernel
private theorem batch_3_19 : audit 3 19=true := by decide +kernel
private theorem batch_3_20 : audit 3 20=true := by decide +kernel
private theorem batch_4_0 : audit 4 0=true := by decide +kernel
private theorem batch_4_1 : audit 4 1=true := by decide +kernel
private theorem batch_4_2 : audit 4 2=true := by decide +kernel
private theorem batch_4_3 : audit 4 3=true := by decide +kernel
private theorem batch_4_4 : audit 4 4=true := by decide +kernel
private theorem batch_4_5 : audit 4 5=true := by decide +kernel
private theorem batch_4_6 : audit 4 6=true := by decide +kernel
private theorem batch_4_7 : audit 4 7=true := by decide +kernel
private theorem batch_4_8 : audit 4 8=true := by decide +kernel
private theorem batch_4_9 : audit 4 9=true := by decide +kernel

private theorem checked (D : Fin 5) (i : ℕ) (hi : i<(blocks D).length) : audit D i=true := by
  fin_cases D
  · change i<2 at hi
    interval_cases i
    · exact batch_0_0
    · exact batch_0_1
  · change i<8 at hi
    interval_cases i
    · exact batch_1_0
    · exact batch_1_1
    · exact batch_1_2
    · exact batch_1_3
    · exact batch_1_4
    · exact batch_1_5
    · exact batch_1_6
    · exact batch_1_7
  · change i<15 at hi
    interval_cases i
    · exact batch_2_0
    · exact batch_2_1
    · exact batch_2_2
    · exact batch_2_3
    · exact batch_2_4
    · exact batch_2_5
    · exact batch_2_6
    · exact batch_2_7
    · exact batch_2_8
    · exact batch_2_9
    · exact batch_2_10
    · exact batch_2_11
    · exact batch_2_12
    · exact batch_2_13
    · exact batch_2_14
  · change i<21 at hi
    interval_cases i
    · exact batch_3_0
    · exact batch_3_1
    · exact batch_3_2
    · exact batch_3_3
    · exact batch_3_4
    · exact batch_3_5
    · exact batch_3_6
    · exact batch_3_7
    · exact batch_3_8
    · exact batch_3_9
    · exact batch_3_10
    · exact batch_3_11
    · exact batch_3_12
    · exact batch_3_13
    · exact batch_3_14
    · exact batch_3_15
    · exact batch_3_16
    · exact batch_3_17
    · exact batch_3_18
    · exact batch_3_19
    · exact batch_3_20
  · change i<10 at hi
    interval_cases i
    · exact batch_4_0
    · exact batch_4_1
    · exact batch_4_2
    · exact batch_4_3
    · exact batch_4_4
    · exact batch_4_5
    · exact batch_4_6
    · exact batch_4_7
    · exact batch_4_8
    · exact batch_4_9

private theorem paths_impossible (D : Fin 5) (a : Triple) (ha : a∈triples D.val) (b : Triple)
    (hb : b∈triples D.val) : hasPair D.val a b=false := by
  rw [←faithful D] at ha hb
  obtain ⟨block,hm,ha⟩ := List.mem_flatten.mp ha
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hm
  have h := checked D i hi
  unfold audit at h
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.getD_some,eq] at h
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb

-- Each of two separated edges supplies two disjoint rectangles. Intersect
-- the rectangles of the second edge with the union for the first edge.
set_option maxHeartbeats 600000 in
private theorem pair_geometry (ht : G.CliqueFree 3) (A B : Finset V) (D : ℕ)
    {p q x y : V} (pq : G.Adj p q) (xy : G.Adj x y) :
    let r := vertex G A B
    let f := profileOf G A B p q
    (DenseThirteen.holes G A B).card+D≤22 →
    (r p).d+(r q).d+(r x).d+(r y).d≤D →
    (∀ w,w=x ∨ w=y → 0<(f w).ap+(f w).bp ∧ 0<(f w).aq+(f w).bq) →
    f x∈overlaps D (r p) (r q) (r x) ∧ f y∈overlaps D (r p) (r q) (r y) ∧ jointOK D (r p) (r q) (f x) (f y) := by
  classical
  intro r profile holes pay4 touch
  let H := DenseThirteen.holes G A B
  change H.card+D≤22 at holes
  let L (w : V) := mask G A w
  let T (w : V) := mask G B w
  let box (x : V) := mask G A x ×ˢ mask G B x
  let E := box p∪box q
  have sub (x) : box x⊆H := SixIsolateCut.rect G ht A B x
  have eh : E⊆H := union_subset (sub p) (sub q)
  have boxes : Disjoint (box p) (box q) := by
    exact Finset.disjoint_left.mpr fun x h j => Finset.disjoint_left.mp (mask_disjoint G ht A pq)
      (mem_product.mp h).1 (mem_product.mp j).1
  have cost (w) : (box w).card=area (r w) := card_product ..
  have overlap (w) : (box w∩E).card=used (profile w) := by
    have dis := boxes.mono (inter_subset_right (s₁:=box w)) (inter_subset_right (s₁:=box w))
    dsimp only [E]
    rw [inter_union_distrib_left,card_union_of_disjoint dis]
    simp only [box,product_inter_product,card_product,used,profile,profileOf]
  have base : E.card=area (r p)+area (r q) := by rw [show E=box p∪box q from rfl,card_union_of_disjoint boxes,cost,cost]
  have single (w) : area (r p)+area (r q)+area (r w)+D≤22+used (profile w) := by
    have h := card_union_add_card_inter (box w) E
    have c := card_le_card (union_subset (sub w) eh)
    rw [overlap,cost,base] at h
    omega
  have opt (w) (hw : w=x ∨ w=y) (paid : (r p).d+(r q).d+(r w).d≤D) : profile w∈overlaps D (r p) (r q) (r w) := by
    have sepA := Broom.pieces (J:=L w) (mask_disjoint G ht A pq)
    have sepB := Broom.pieces (J:=T w) (mask_disjoint G ht B pq)
    change (L p∩L w).card+(L q∩L w).card≤_ at sepA
    change (T p∩T w).card+(T q∩T w).card≤_ at sepB
    rw [inter_comm (L p),inter_comm (L q)] at sepA
    rw [inter_comm (T p),inter_comm (T q)] at sepB
    exact in_overlaps D (r p) (r q) (profile w) paid
      (card_le_card inter_subset_right) (card_le_card inter_subset_right)
      (card_le_card inter_subset_right) (card_le_card inter_subset_right) sepA sepB
      (touch w hw).1
      (touch w hw).2 (single w)
  have disXY : Disjoint (box x) (box y) := Finset.disjoint_left.mpr fun _ m n =>
    Finset.disjoint_left.mp (mask_disjoint G ht A xy) (mem_product.mp m).1 (mem_product.mp n).1
  have joint : area (r p)+area (r q)+area (r x)+area (r y)+D≤22+used (profile x)+used (profile y) := by
    have t := card_union_add_card_inter (box x∪box y) E
    have h := card_le_card (union_subset (union_subset (sub x) (sub y)) eh)
    rw [union_inter_distrib_right,card_union_of_disjoint (disXY.mono inter_subset_left inter_subset_left),
      card_union_of_disjoint disXY,overlap,overlap,cost,cost,base] at t
    omega
  refine ⟨opt x (Or.inl rfl) (by omega),opt y (Or.inr rfl) (by omega),?_⟩
  exact ⟨pay4,Broom.pieces (J:=L p) (mask_disjoint G ht A xy),
    Broom.pieces (J:=L q) (mask_disjoint G ht A xy),
    Broom.pieces (J:=T p) (mask_disjoint G ht B xy),
    Broom.pieces (J:=T q) (mask_disjoint G ht B xy),joint⟩

/-- If the four-edge residual of adjacent roots contains an isolated
edge, deleting at most seventeen edges makes the entire graph bipartite. -/
theorem four_edge_component_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    ∀ p∈R,∀ q∈R,G.Adj p q → (G.neighborFinset p∩R).card=1 → (G.neighborFinset q∩R).card=1 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six four p pm q qm pq kp kq
  by_contra bad
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
  let d (x : V) := 8-G.degree x
  let D := ∑ x∈R,d x
  let a (x : V) := (mask G A x).card
  let b (x : V) := (mask G B x).card
  let k (x : V) := (mask G R x).card
  let P : Finset V := {p,q}
  let S := R\P
  let tag (x : V) := decide (x∈P)
  have pr : P⊆R := insert_subset pm (singleton_subset_iff.mpr qm)
  have side (x y : V) (ym : y∈R) (edge : G.Adj x y) (one : k x=1) : mask G R x={y} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,ym⟩))
    rw [card_singleton]
    exact one.le
  have onlyP := side p q qm pq kp
  have onlyQ := side q p pm pq.symm kq
  have stay (x y : V) (ym : y∈R) (xy : G.Adj x y) (xp : x∈P) : y∈P := by
    have inside : y∈mask G R x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ym⟩
    rcases mem_insert.mp xp with rfl|h
    · rw [onlyP,mem_singleton] at inside
      simp [P,inside]
    · obtain rfl := mem_singleton.mp h
      rw [onlyQ,mem_singleton] at inside
      simp [P,inside]
  have ok (x) (xm : x∈R) (y) (ym : y∈R) (xy : G.Adj x y) : tag x=tag y ∧ g x≠g y := by
    exact ⟨by simp only [tag,decide_eq_decide]; exact ⟨stay x y ym xy,stay y x xm xy.symm⟩,proper x xm y ym xy⟩
  have budget := ComponentCut.component_budget G sat.prop cap uv six bad tag g ok
  let cost (t s : Bool) := ∑ x∈R.filter (fun x => tag x=t),if g x=s then a x else b x
  change 2*(G.induce (R:Set V)).edgeFinset.card+D+(∑ t,Nat.dist (cost t true) (cost t false))≤12 at budget
  rw [four] at budget
  have part := single_le_sum (s:=(univ : Finset Bool)) (f:=fun t => Nat.dist (cost t true) (cost t false))
    (fun _ _ => Nat.zero_le _) (mem_univ true)
  have gap : D+Nat.dist (a p+b q) (b p+a q)≤4 := by
    have slice : R.filter (fun x => tag x=true)=P := by
      ext x
      simp only [mem_filter,tag,decide_eq_true_eq,and_iff_right_iff_imp]
      exact fun h => pr h
    have both : D+Nat.dist (cost true true) (cost true false)≤4 := by omega
    have colors := proper p pm q qm pq
    dsimp only [cost] at both
    rw [slice] at both
    simp only [P,sum_insert (show p∉({q}:Finset V) by simpa using pq.ne),sum_singleton] at both
    cases hp : g p <;> cases hq : g q <;> simp [hp,hq] at colors both
    · simpa only [Nat.dist_comm] using both
    · exact both
  let H := DenseThirteen.holes G A B
  obtain ⟨holes,rowsR⟩ := frame G sat order mass cap uv six four bad
  change H.card+D≤22 at holes
  have capA : A.card≤8 := by simpa [A] using cap u
  have capB : B.card≤8 := by simpa [B] using cap v
  have away (x) (xm : x∈R) : ¬G.Adj x u ∧ ¬G.Adj x v := by
    simpa [R,A,B,G.adj_comm u x,G.adj_comm v x] using xm
  have sides (X : Finset V) (r : V) (rm : r∈X) (sz : X.card≤8) (xp : ¬G.Adj p r) (xq : ¬G.Adj q r) :
      (mask G X p).card+(mask G X q).card≤7 := by
    have avoid (x : V) (nr : ¬G.Adj x r) : mask G X x⊆X.erase r := fun y h => mem_erase.mpr
      ⟨fun eq => nr (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1),(mem_inter.mp h).2⟩
    have z := card_le_card (union_subset (avoid p xp) (avoid q xq))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop X pq),card_erase_of_mem rm] at z
    omega
  have row := sides A v ((G.mem_neighborFinset _ _).mpr uv) capA (away p pm).2 (away q qm).2
  have col := sides B u ((G.mem_neighborFinset _ _).mpr uv.symm) capB (away p pm).1 (away q qm).1
  let box (x : V) := mask G A x ×ˢ mask G B x
  let E := box p∪box q
  have sub (x) : box x⊆H := SixIsolateCut.rect G sat.prop A B x
  have eh : E⊆H := union_subset (sub p) (sub q)
  have boxes : Disjoint (box p) (box q) := by
    exact Finset.disjoint_left.mpr fun x h j => Finset.disjoint_left.mp (mask_disjoint G sat.prop A pq)
      (mem_product.mp h).1 (mem_product.mp j).1
  have endpointArea : E.card=a p*b p+a q*b q := by simp only [E,card_union_of_disjoint boxes,box,card_product,a,b]
  have bound := card_le_card eh
  rw [endpointArea] at bound
  have pay := sum_le_sum_of_subset (f:=d) pr
  have pp : p∉({q}:Finset V) := by simpa using pq.ne
  have ppSum (f : V → ℕ) : (∑ x∈P,f x)=f p+f q := by simp [P,pp]
  rw [ppSum] at pay
  change d p+d q≤D at pay
  change k p=1 at kp
  change k q=1 at kq
  have add (F : V → ℕ) : (∑ j∈S,F j)+(F p+F q)=∑ j∈R,F j := by
    rw [←ppSum,show S=R\P from rfl,sum_sdiff pr]
  have sizeS : S.card=4 := by simp only [S,card_sdiff_of_subset pr,P,card_pair pq.ne,six]
  have sr : S⊆R := sdiff_subset
  have noP (w) (wm : w∈S) (z) (zm : z∈P) : ¬G.Adj w z :=
    fun e => (mem_sdiff.mp wm).2 (stay z w (sr wm) e.symm zm)
  have neigh (w) (wm : w∈S) : mask G S w=mask G R w := by
    ext t
    constructor
    · exact fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,sr (mem_inter.mp m).2⟩
    · intro m
      obtain ⟨e,tR⟩ := mem_inter.mp m
      exact mem_inter.mpr ⟨e,mem_sdiff.mpr ⟨tR,fun tP => noP w wm t tP ((G.mem_neighborFinset _ _).mp e)⟩⟩
  have nsum : (∑ j∈S,k j)=6 := by
    have total := FiveHighParts.induced_volume G R
    change (∑ j∈R,k j)=_ at total
    rw [four] at total
    have h := add k
    omega
  have nonzero (w) (wm : w∈S) : k w≠0 := by
    intro zero
    let J := S.erase w
    have three : J.card=3 := by rw [show J=S.erase w from rfl,card_erase_of_mem wm,sizeS]
    have max := ResidualTree.three_vertices G J three g (fun i im j jm => proper i (sr (mem_erase.mp im).2) j (sr (mem_erase.mp jm).2))
    have jrow (i) (im : i∈J) : mask G J i=mask G R i := by
      rw [←neigh i (mem_erase.mp im).2]
      have absent : ¬G.Adj i w := by
        intro iw
        have pos := card_pos.mpr (show (mask G R w).Nonempty from ⟨i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iw.symm,sr (mem_erase.mp im).2⟩⟩)
        change 0<k w at pos; omega
      ext t
      by_cases e : t=w
      · subst t; simp [mask,J,absent]
      · simp [mask,J,e]
    change (∑ i∈J,(mask G J i).card)≤4 at max
    rw [sum_congr rfl (fun i im => congrArg card (jrow i im))] at max
    change (∑ i∈J,k i)≤4 at max
    have e := sum_erase_add (s:=S) k wm
    change (∑ i∈J,k i)+k w=∑ i∈S,k i at e
    omega
  obtain ⟨x,xs,kx⟩ : ∃ x∈S,k x=1 := by
    by_contra! no
    have large := sum_le_sum (s:=S) (fun i im => (show 2≤k i by have := nonzero i im; have := no i im; omega))
    rw [sum_const,sizeS,Nat.nsmul_eq_mul] at large; omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(mask G S x).card by rw [neigh x xs]; change 0<k x; omega)
  have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
  have ys := (mem_inter.mp hy).2
  have ky : k y≤3 := by
    have h : mask G S y⊆S.erase y := fun i hi => mem_erase.mpr
      ⟨fun eq => G.loopless.irrefl _ (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1),(mem_inter.mp hi).2⟩
    have l := card_le_card h
    rw [neigh y ys,card_erase_of_mem ys,sizeS] at l; exact l
  have pay4 : d p+d q+d x+d y≤D := by
    have pair : ({x,y}:Finset V)⊆S := insert_subset xs (singleton_subset_iff.mpr ys)
    have subD := sum_le_sum_of_subset (f:=d) pair
    rw [sum_pair xy.ne] at subD
    have total := add d
    change _+_=D at total
    omega
  let L (w : V) := mask G A w
  let T (w : V) := mask G B w
  let r := vertex G A B
  let profile := profileOf G A B p q
  have rowOK (w) (wr : w∈R) : r w∈rows D (k w) := rowsR w wr
  have touch (w) (wm : w∈S) (z other : V) (zm : z∈P) (om : other∈P) (only : mask G R z={other}) :
      0<(L w∩L z).card+(T w∩T z).card := by
    obtain ⟨t,wt,zt⟩ := SixCycleCut.nonedge_common G sat (fun h : w=z => (mem_sdiff.mp wm).2 (h ▸ zm)) (noP w wm z zm)
    have out : t∉R := by
      intro tr
      have m : t∈mask G R z := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zt,tr⟩
      rw [only,mem_singleton] at m
      exact noP w wm other om (m ▸ wt)
    have outside : t∈A∪B := by by_contra h; exact out (mem_compl.mpr h)
    have positive (K : Finset V) (m : t∈K) : 0<(mask G K w∩mask G K z).card :=
      card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wt,m⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zt,m⟩⟩⟩
    rcases mem_union.mp outside with m|m
    · have h : 0<(L w∩L z).card := positive A m; omega
    · have h : 0<(T w∩T z).card := positive B m; omega
  have both (w : V) (e : w=x ∨ w=y) : 0<(profile w).ap+(profile w).bp ∧ 0<(profile w).aq+(profile w).bq := by
    have wm : w∈S := e.elim (fun eq => eq ▸ xs) (fun eq => eq ▸ ys)
    exact ⟨touch w wm p q (by simp [P]) (by simp [P]) onlyP,touch w wm q p (by simp [P]) (by simp [P]) onlyQ⟩
  obtain ⟨opx,opy,joint⟩ := pair_geometry G sat.prop A B D pq xy holes pay4 both
  have Dle : D≤4 := by omega
  have aBound : area (r p)+area (r q)+D≤22 := by change a p*b p+a q*b q+D≤22; omega
  have pp0 : r p∈rows D 1 := kp ▸ rowOK p pm
  have qq0 : r q∈rows D 1 := kq ▸ rowOK q qm
  have feasible : possible D (r p) (r q)=true := by
    unfold possible
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨pay,row,col,gap,aBound⟩,?_⟩
    apply List.any_eq_true.mpr ⟨profile x,List.mem_flatMap.mpr ⟨r x,kx ▸ rowOK x (sr xs),opx⟩,?_⟩
    have yn := nonzero y ys
    apply List.any_eq_true.mpr ⟨k y,by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega,?_⟩
    apply List.any_eq_true.mpr ⟨profile y,List.mem_flatMap.mpr ⟨r y,rowOK y (sr ys),opy⟩,?_⟩
    exact decide_eq_true joint
  exact Bool.noConfusion (feasible.symm.trans (impossible ⟨D,by omega⟩ _ pp0 _ qq0))

#print axioms four_edge_component_cut
-- Two disjoint three-vertex paths, in the order leaf, centre, leaf.
def pathNeighbors : Fin 6 → Finset (Fin 6) := ![{1},{0,2},{1},{4},{3,5},{4}]

private def tint (t z : Bool) : Fin 6 → Bool := ![t,!t,t,z,!z,z]

/-- A six-vertex residual consisting of two paths of length two gives
a cut of the whole graph losing at most seventeen edges. -/
theorem two_paths_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (f : Fin 6 → V) (inj : Function.Injective f)
    (cover : (G.neighborFinset u∪G.neighborFinset v)ᶜ=univ.image f)
    (shape : ∀ i j,G.Adj (f i) (f j) ↔ j∈pathNeighbors i) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let R := (A∪B)ᶜ
  let r (i : Fin 6) := vertex G A B (f i)
  let D := ∑ w∈R,(8-G.degree w)
  let n : Fin 6 → ℕ := ![1,2,1,1,2,1]
  change R=univ.image f at cover
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have pull (F : V → ℕ) : (∑ x∈R,F x)=∑ i,F (f i) := by rw [cover,sum_image (fun _ _ _ _ e => inj e)]
  have six : R.card=6 := by rw [cover,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have count (i : Fin 6) : (mask G R (f i)).card=n i := by
    have eq : mask G R (f i)=(pathNeighbors i).image f := by
      ext w
      constructor
      · intro m
        obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ (mem_inter.mp m).2)
        exact mem_image_of_mem f ((shape i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
      · intro m
        obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((shape i j).mpr jm),inside j⟩
    rw [eq,card_image_of_injective _ inj]
    exact (by decide : ∀ i : Fin 6,(pathNeighbors i).card=(![1,2,1,1,2,1] : Fin 6 → ℕ) i) i
  have four : (G.induce (R:Set V)).edgeFinset.card=4 := by
    have h := FiveHighParts.induced_volume G R
    change (∑ i∈R,(mask G R i).card)=_ at h
    rw [pull] at h
    simp only [count] at h
    have eight : (∑ i,n i)=8 := by decide
    rw [eight] at h; omega
  obtain ⟨holes,rowsR⟩ := frame G sat order mass cap uv six four bad
  have cells (i : Fin 6) : r i∈rows D (n i) := count i ▸ rowsR _ (inside i)
  have ds : (r 0).d+(r 1).d+(r 3).d+(r 4).d+(r 2).d+(r 5).d=D := by
    have h := pull (fun w => 8-G.degree w)
    simp only [Fin.sum_univ_succ] at h
    change D=(r 0).d+((r 1).d+((r 2).d+((r 3).d+((r 4).d+((r 5).d+0))))) at h
    omega
  have e01 := (shape 0 1).mpr (by decide)
  have e34 := (shape 3 4).mpr (by decide)
  let prof (i : Fin 6) := profileOf G A B (f 0) (f 1) (f i)
  have touches (i j : Fin 6) (hi : i=3 ∨ i=4) (hj : j=0 ∨ j=1) :
      0<(mask G A (f i)∩mask G A (f j)).card+(mask G B (f i)∩mask G B (f j)).card := by
    have far : i≠j ∧ j∉pathNeighbors i ∧ ∀ k∈pathNeighbors i,k∉pathNeighbors j := by
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> decide
    obtain ⟨w,iw,jw⟩ := SixCycleCut.nonedge_common G sat (inj.ne far.1) (fun e => far.2.1 ((shape i j).mp e))
    have out : w∉R := by
      intro wr; obtain ⟨k,_,rfl⟩ := mem_image.mp (cover ▸ wr)
      exact far.2.2 k ((shape i k).mp iw) ((shape j k).mp jw)
    have pos (K : Finset V) (m : w∈K) : 0<(mask G K (f i)∩mask G K (f j)).card :=
      card_pos.mpr ⟨w,mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iw,m⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr jw,m⟩⟩⟩
    have wm : w∈A∪B := by by_contra h; exact out (mem_compl.mpr h)
    rcases mem_union.mp wm with h|h
    · have := pos A h; omega
    · have := pos B h; omega
  have both (w : V) (hw : w=f 3 ∨ w=f 4) :
      let g := profileOf G A B (f 0) (f 1) w
      0<g.ap+g.bp ∧ 0<g.aq+g.bq := by
    rcases hw with rfl|rfl
    · exact ⟨touches 3 0 (Or.inl rfl) (Or.inl rfl),touches 3 1 (Or.inl rfl) (Or.inr rfl)⟩
    · exact ⟨touches 4 0 (Or.inr rfl) (Or.inl rfl),touches 4 1 (Or.inr rfl) (Or.inr rfl)⟩
  obtain ⟨ox,oy,joint⟩ := pair_geometry G sat.prop A B D e01 e34 holes
    (show (r 0).d+(r 1).d+(r 3).d+(r 4).d≤D by omega) both
  have boxcost (i j : Fin 6) (ij : G.Adj (f i) (f j)) : area (r i)+area (r j)+D≤22 := by
    let box (i : Fin 6) := mask G A (f i) ×ˢ mask G B (f i)
    have h := card_le_card (union_subset (SixIsolateCut.rect G sat.prop A B (f i)) (SixIsolateCut.rect G sat.prop A B (f j)))
    change (box i∪box j).card≤(DenseThirteen.holes G A B).card at h
    have dis : Disjoint (box i) (box j) := Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp (mask_disjoint G sat.prop A ij) (mem_product.mp hx).1 (mem_product.mp hy).1
    rw [card_union_of_disjoint dis] at h
    simp only [box,card_product] at h
    change area (r i)+area (r j)≤_ at h
    change (DenseThirteen.holes G A B).card+D≤22 at holes
    omega
  have space (i j : Fin 6) (e : G.Adj (f i) (f j)) : room (r i) (r j) := by
    have side (K : Finset V) (w : V) (wm : w∈K) (kc : K.card≤8) (no : ∀ l : Fin 6,¬G.Adj (f l) w) :
        (mask G K (f i)).card+(mask G K (f j)).card≤7 := by
      have inc (l) : mask G K (f l)⊆K.erase w := fun t h =>
        mem_erase.mpr ⟨fun eq => no l (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1),(mem_inter.mp h).2⟩
      have h := card_le_card (union_subset (inc i) (inc j))
      rw [card_union_of_disjoint (mask_disjoint G sat.prop K e),card_erase_of_mem wm] at h; omega
    refine ⟨side A v ((G.mem_neighborFinset _ _).mpr uv) (by simpa [A] using cap u) ?_,
      side B u ((G.mem_neighborFinset _ _).mpr uv.symm) (by simpa [B] using cap v) ?_⟩
    · exact fun l h => (mem_compl.mp (inside l)) (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm))
    · exact fun l h => (mem_compl.mp (inside l)) (mem_union_left _ ((G.mem_neighborFinset _ _).mpr h.symm))
  have cuts (t z : Bool) : 18≤pathCost (r 0) (r 1) (r 2) t+pathCost (r 3) (r 4) (r 5) z := by
    let g (w : V) := decide (w∈(univ.filter fun i => tint t z i=true).image f)
    have gf (i : Fin 6) : g (f i)=tint t z i := by simp [g,inj.eq_iff]
    have ok (x) (xr : x∈R) (y) (yr : y∈R) (e : G.Adj x y) : g x≠g y := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp (cover ▸ xr)
      obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ yr)
      rw [gf,gf]
      exact (by decide : ∀ t z : Bool,∀ i j : Fin 6,j∈pathNeighbors i → tint t z i≠tint t z j) t z i j ((shape i j).mp e)
    have h := ComponentCut.orientation_lower G sat.prop uv bad g ok
    change 18≤∑ x∈R,if g x then (mask G A x).card else (mask G B x).card at h
    rw [pull] at h
    simp only [gf,Fin.sum_univ_succ] at h
    cases t <;> cases z <;> simp [tint,pathCost] at h ⊢ <;>
      change _≤_ at h <;> dsimp only [r,vertex] <;> omega
  have Dle : D≤4 := by
    have budget := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
    obtain ⟨g,ok⟩ := budget
    have switch := ResidualTree.switch_budget G sat.prop cap uv six bad g ok
    change 2*(G.induce (R:Set V)).edgeFinset.card+D+_≤12 at switch
    omega
  have v0 : (r 0).a+(r 0).b+(r 0).d+1=8 := row_size (cells 0)
  have v1 : (r 1).a+(r 1).b+(r 1).d+2=8 := row_size (cells 1)
  have v2 : (r 2).a+(r 2).b+(r 2).d+1=8 := row_size (cells 2)
  have v3 : (r 3).a+(r 3).b+(r 3).d+1=8 := row_size (cells 3)
  have v4 : (r 4).a+(r 4).b+(r 4).d+2=8 := row_size (cells 4)
  have v5 : (r 5).a+(r 5).b+(r 5).d+1=8 := row_size (cells 5)
  have ct := cuts true true
  have cf := cuts true false
  have fc := cuts false true
  have ff := cuts false false
  simp only [pathCost,if_true,Bool.false_eq_true,if_false] at ct cf fc ff
  have gaps : D+Nat.dist (pathCost (r 0) (r 1) (r 2) true) (pathCost (r 0) (r 1) (r 2) false)≤4 ∧
      D+Nat.dist (pathCost (r 3) (r 4) (r 5) true) (pathCost (r 3) (r 4) (r 5) false)≤4 := by
    simp only [pathCost,if_true,Bool.false_eq_true,if_false,Nat.dist]
    omega
  let left : Triple := ⟨r 0,r 1,r 2⟩
  let right : Triple := ⟨r 3,r 4,r 5⟩
  have sizeOK' (i j : Fin 6) (h : j∈pathNeighbors i) : sizeOK D (r i) (r j) :=
    ⟨space i j ((shape i j).mpr h),boxcost i j ((shape i j).mpr h)⟩
  have hl : left∈triples D := in_triples D _ _ _ (cells 0) (cells 1) (cells 2)
    (sizeOK' 0 1 (by decide)) (sizeOK' 2 1 (by decide)) (by omega) gaps.1
  have hr : right∈triples D := in_triples D _ _ _ (cells 3) (cells 4) (cells 5)
    (sizeOK' 3 4 (by decide)) (sizeOK' 5 4 (by decide)) (by omega) gaps.2
  have feasible : hasPair D left right=true := by
    unfold hasPair
    apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨ds,cuts⟩,?_⟩
    apply List.any_eq_true.mpr ⟨prof 3,ox,?_⟩
    apply List.any_eq_true.mpr ⟨prof 4,oy,?_⟩
    exact decide_eq_true joint
  exact Bool.noConfusion (feasible.symm.trans (paths_impossible ⟨D,by omega⟩ _ hl _ hr))

#print axioms two_paths_cut

open private ResidualTree.small_separation ResidualTree.cut_volume from ResidualTree

private theorem path_triple (ht : G.CliqueFree 3) (S : Finset V)
    (size : S.card=3) (edges : ResidualTree.vol G S=4) :
    ∃ a b c : V,S={a,b,c} ∧ G.Adj a b ∧ G.Adj c b ∧ ¬G.Adj a c := by
  classical
  obtain ⟨b,bm,deg⟩ : ∃ b∈S,2≤(mask G S b).card := by
    by_contra! no
    have h := sum_le_sum (s:=S) (fun i im => (show (mask G S i).card≤1 by have := no i im; omega))
    change (∑ i∈S,(mask G S i).card)=4 at edges
    rw [sum_const,size,Nat.nsmul_eq_mul] at h; omega
  have sub : mask G S b⊆S.erase b := fun i hi => mem_erase.mpr
    ⟨fun e => G.loopless.irrefl _ (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1),(mem_inter.mp hi).2⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem bm,size]; exact deg)
  have sz : (S.erase b).card=2 := by rw [card_erase_of_mem bm,size]
  obtain ⟨a,c,_,pair⟩ := card_eq_two.mp sz
  have ma : a∈mask G S b := (eq.trans pair) ▸ mem_insert_self _ _
  have mc : c∈mask G S b := (eq.trans pair) ▸ mem_insert_of_mem (mem_singleton_self _)
  refine ⟨a,b,c,?_,((G.mem_neighborFinset _ _).mp (mem_inter.mp ma).1).symm,
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp mc).1).symm,neighbor_independent G ht b a c (mem_inter.mp ma).1 (mem_inter.mp mc).1⟩
  rw [←insert_erase bm,pair,insert_comm]

/-- At four edges, every six-vertex residual without isolated vertices
gives a seventeen-edge cut. Thus every remaining four-edge residual
has a vertex whose entire neighbourhood lies on the two root sides. -/
theorem four_edge_no_isolate_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    (∀ x∈R,0<(G.neighborFinset x∩R).card) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six four active
  by_contra bad
  have disc : ¬(G.induce (R:Set V)).Connected := by
    intro con
    have size := con.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,(G.induce (R:Set V)).card_edgeSet,four] at size
    have rc : Fintype.card (R:Set V)=6 := (Fintype.card_coe R).trans six
    rw [rc] at size
    omega
  obtain ⟨X,Y,join,sep,non,le,no⟩ := ResidualTree.small_separation G R (card_pos.mp (by omega)) disc
  have xs : X⊆R := join ▸ subset_union_left
  have ys : Y⊆R := join ▸ subset_union_right
  have sz := card_union_of_disjoint sep
  rw [join,six] at sz
  have pos := card_pos.mpr non
  have confined (i) (im : i∈X) : mask G R i⊆X.erase i := by
    intro j jm
    obtain ⟨e,jr⟩ := mem_inter.mp jm
    have ij := (G.mem_neighborFinset _ _).mp e
    exact mem_erase.mpr ⟨ij.ne.symm,(mem_union.mp (join ▸ jr : j∈X∪Y)).resolve_right (fun y => no i im j y ij)⟩
  have small (i) (im : i∈X) : (mask G R i).card≤X.card-1 := by
    have h := card_le_card (confined i im)
    rwa [card_erase_of_mem im] at h
  have three : X.card=3 := by
    by_contra diff
    have atmost : X.card≤2 := by omega
    obtain ⟨i,im⟩ := non
    obtain ⟨j,jm⟩ := card_pos.mp (active i (xs im))
    have jr := (mem_inter.mp jm).2
    have jx := (mem_erase.mp (confined i im jm)).2
    have ij := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    have one (z) (zm : z∈X) : (mask G R z).card=1 := by
      have lo := active z (xs zm)
      change 0<(mask G R z).card at lo
      have hi := small z zm
      omega
    exact bad (four_edge_component_cut G sat order mass cap uv six four i (xs im) j jr ij (one i im) (one j jx))
  have other : Y.card=3 := by omega
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
  have vx := ResidualTree.three_vertices G X three g (fun i im j jm => proper i (xs im) j (xs jm))
  have vy := ResidualTree.three_vertices G Y other g (fun i im j jm => proper i (ys im) j (ys jm))
  have v := ResidualTree.cut_volume G X Y sep no
  rw [join] at v
  have tot := FiveHighParts.induced_volume G R
  rw [four] at tot
  change ResidualTree.vol G R=8 at tot
  obtain ⟨p,q,l,xlab,pq,lq,pl⟩ := path_triple G sat.prop X three (by omega)
  obtain ⟨a,b,c,ylab,ab,cb,ac⟩ := path_triple G sat.prop Y other (by omega)
  let f : Fin 6 → V := ![p,q,l,a,b,c]
  have labels : univ.image f={p,q,l,a,b,c} := by
    ext w
    simp only [mem_image,mem_univ,true_and,Fin.exists_fin_succ,mem_insert,mem_singleton]
    change (p=w ∨ q=w ∨ l=w ∨ a=w ∨ b=w ∨ c=w ∨ _) ↔ _
    simp [eq_comm]
  have cover : R=univ.image f := by
    rw [labels,←join,xlab,ylab]
    ext; simp only [mem_insert,mem_union,mem_singleton]; tauto
  have inj : Function.Injective f := by
    have h : (univ.image f).card=(univ : Finset (Fin 6)).card := by rw [←cover,six,card_univ,Fintype.card_fin]
    exact fun _ _ e => (card_image_iff.mp h) (mem_univ _) (mem_univ _) e
  apply bad (two_paths_cut G sat order mass cap uv f inj cover ?_)
  intro i j
  rw [xlab,ylab] at no
  have no00 := no p (by simp) a (by simp)
  have no01 := no p (by simp) b (by simp)
  have no02 := no p (by simp) c (by simp)
  have no10 := no q (by simp) a (by simp)
  have no11 := no q (by simp) b (by simp)
  have no12 := no q (by simp) c (by simp)
  have no20 := no l (by simp) a (by simp)
  have no21 := no l (by simp) b (by simp)
  have no22 := no l (by simp) c (by simp)
  have rev (s t : V) (h : ¬G.Adj s t) : ¬G.Adj t s := fun e => h e.symm
  fin_cases i <;> fin_cases j <;> dsimp [f]
  all_goals first
    | exact (iff_true_right (by decide)).mpr (by first | assumption | apply SimpleGraph.Adj.symm; assumption)
    | apply (iff_false_right (by decide)).mpr
  all_goals first
    | assumption
    | exact G.loopless.irrefl _
    | exact rev _ _ (by assumption)

#print axioms four_edge_no_isolate_cut

end Erdos23AdjacentNine.FourBlocks
