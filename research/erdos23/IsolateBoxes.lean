import ComponentCut
import Mathlib.Data.List.Monad
import Mathlib.Data.Nat.Dist

/-! Missing cross pairs forced by three residual vertices. The two
intersections with a fixed vertex are kept throughout the comparison. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.IsolateBoxes
open private mask mask_disjoint from AdjacentNine
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
open private SixCycleCut.nonedge_common from SixCycleCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def overlap (S T : Finset V) := (S∩T).card
private def width (S T : Finset V) := min S.card T.card

private theorem three_sets {α : Type*} [DecidableEq α] {Z X Y H : Finset α}
    (z : Z⊆H) (x : X⊆H) (y : Y⊆H) :
    Z.card+X.card+Y.card≤H.card+(Z∩X).card+(Z∩Y).card+(X∩Y).card := by
  have total := card_le_card (union_subset (union_subset z x) y)
  have first := card_union_add_card_inter Z X
  have second := card_union_add_card_inter (Z∪X) Y
  have over := card_union_le (Z∩Y) (X∩Y)
  rw [←union_inter_distrib_right] at over
  omega

-- The estimate applies to any three vertices and to any two root sets.
private theorem triple (ht : G.CliqueFree 3) (A B : Finset V) (z x y : V) :
    let L (i : V) := mask G A i
    let T (i : V) := mask G B i
    let area (i : V) := (L i).card*(T i).card
    let cut (i : V) := overlap (L z) (L i)*overlap (T z) (T i)
    area z+area x+area y ≤ (DenseThirteen.holes G A B).card +cut x+cut y+
      (if G.Adj x y then 0 else width (L x) (L y)*width (T x) (T y)) := by
  classical
  intro L T area cut
  let box (i : V) := L i ×ˢ T i
  have count := three_sets (SixIsolateCut.rect G ht A B z) (SixIsolateCut.rect G ht A B x)
    (SixIsolateCut.rect G ht A B y)
  change (box z).card+(box x).card+(box y).card≤_+(box z∩box x).card+(box z∩box y).card+(box x∩box y).card at count
  have meet (i j : V) : (box i∩box j).card=overlap (L i) (L j)*overlap (T i) (T j) := by
    simp only [box,product_inter_product,card_product,overlap]
  have bound (U W : Finset V) : overlap U W≤width U W := le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have last : (box x∩box y).card≤(if G.Adj x y then 0 else width (L x) (L y)*width (T x) (T y)) := by
    rw [meet]; split_ifs with edge
    · have zero : L x∩L y=∅ := disjoint_iff_inter_eq_empty.mp (mask_disjoint G ht A edge)
      simp [overlap,zero]
    · exact Nat.mul_le_mul (bound _ _) (bound _ _)
  dsimp only [area,cut]
  rw [meet z x,meet z y] at count
  simp only [box,card_product] at count last
  omega

/-- For adjacent roots leaving six vertices and five residual edges in
a graph of density at least 86, every residual vertex z gives a common
bound on the rectangles forced by any two vertices x and y. -/
theorem five_edge_rectangle_budget (ht : G.CliqueFree 3) (mass : 86≤G.edgeFinset.card)
    (cap : ∀ x,G.degree x≤8) {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let L (i : V) := G.neighborFinset i∩A
    let T (i : V) := G.neighborFinset i∩B
    let area (i : V) := (L i).card*(T i).card
    let meet (i j : V) := (L i∩L j).card*(T i∩T j).card
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=5 → ∀ z x y : V,
    area z+area x+area y+(∑ i∈R,(8-G.degree i)) ≤ 21+meet z x+meet z y+
      (if G.Adj x y then 0 else min (L x).card (L y).card*min (T x).card (T y).card) := by
  intro A B R L T area meet six five z x y
  have id := SixFringe.root_pair_accounting G ht cap uv
  change (∑ i∈A,(B\G.neighborFinset i).card)+(∑ i∈R,(8-G.degree i))+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at id
  rw [←SixIsolateCut.holes_sum,five,six] at id
  have bound := Nat.mul_le_mul (by simpa [A] using cap u : A.card≤8) (by simpa [B] using cap v : B.card≤8)
  have g := triple G ht A B z x y
  change area z+area x+area y≤(DenseThirteen.holes G A B).card+meet z x+meet z y+(if G.Adj x y then 0 else width (L x) (L y)*width (T x) (T y)) at g
  change _≤21+meet z x+meet z y+(if G.Adj x y then 0 else width (L x) (L y)*width (T x) (T y))
  omega

#print axioms five_edge_rectangle_budget

-- If the thin rectangle uses at least two cells of the four-by-four block,
-- a disjoint three-by-three rectangle cannot pay the remaining cost.
private theorem thin_overlap {h k r s : ℕ} (thin : k≤1) (sc : s≤3)
    (rows : h+r≤4) (need : 9≤h*k+r*s) : h*k≤1 := by
  by_contra! large
  have kp : k=1 := by
    by_contra ne
    have : k=0 := by omega
    simp [this] at large
  rw [kp,Nat.mul_one] at large need
  have ub : r*s≤r*3 := Nat.mul_le_mul_left _ sc
  omega

/-- A vertex with side counts (4,4), and vertices with counts (4,1)
and (1,4) sharing a (3,3) neighbour, force full degree throughout the
six-vertex residual. -/
theorem crossed_thin_forces_full_degree (ht : G.CliqueFree 3) (mass : 86≤G.edgeFinset.card)
    (cap : ∀ x,G.degree x≤8) {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let a (i : V) := (G.neighborFinset i∩A).card
    let b (i : V) := (G.neighborFinset i∩B).card
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=5 →
    ∀ z p q r : V, a z=4 → b z=4 → a p=4 → b p=1 → a q=1 → b q=4 → a r=3 → b r=3 →
    G.Adj p r → G.Adj q r → ∀ i∈R,G.degree i=8 := by
  classical
  intro A B R a b six five z p q r az bz ap bp aq bq ar br pr qr
  let L (i : V) := mask G A i
  let T (i : V) := mask G B i
  let h (i : V) := overlap (L z) (L i)
  let k (i : V) := overlap (T z) (T i)
  let D := ∑ i∈R,(8-G.degree i)
  suffices hd : D=0 by
    intro i im
    have hi := single_le_sum (s:=R) (f:=fun j => 8-G.degree j) (fun _ _ => Nat.zero_le _) im
    change 8-G.degree i≤D at hi
    have := cap i
    omega
  by_contra nonzero
  have small (i) : h i≤a i ∧ k i≤b i := ⟨card_le_card inter_subset_right,card_le_card inter_subset_right⟩
  have separated (S : Finset V) (i j : V) (edge : G.Adj i j) :
      overlap (mask G S z) (mask G S i)+overlap (mask G S z) (mask G S j)≤(mask G S z).card := by
    have split : Disjoint (mask G S z∩mask G S i) (mask G S z∩mask G S j) :=
      (mask_disjoint G ht S edge).mono inter_subset_right inter_subset_right
    have sub := card_le_card (union_subset inter_subset_left inter_subset_left :
      (mask G S z∩mask G S i)∪(mask G S z∩mask G S j)⊆mask G S z)
    rw [card_union_of_disjoint split] at sub
    exact sub
  have budget (i j : V) := five_edge_rectangle_budget G ht mass cap uv six five z i j
  have budget' (i j : V) : a z*b z+a i*b i+a j*b j+D≤21+h i*k i+h j*k j+
      (if G.Adj i j then 0 else min (a i) (a j)*min (b i) (b j)) := budget i j
  have left := budget' p r
  have right := budget' q r
  rw [if_pos pr,az,bz,ap,bp,ar,br] at left
  rw [if_pos qr,az,bz,aq,bq,ar,br] at right
  have hp : h p+h r≤4 := (separated A p r pr).trans_eq az
  have kq : k q+k r≤4 := (separated B q r qr).trans_eq bz
  have op := thin_overlap ((small p).2.trans_eq bp) ((small r).2.trans_eq br) hp
    (by omega : 9≤h p*k p+h r*k r)
  have swapped : 9≤k q*h q+k r*h r := by
    rw [Nat.mul_comm (k q),Nat.mul_comm (k r)]; omega
  have oq := thin_overlap ((small q).1.trans_eq aq) ((small r).1.trans_eq ar) kq swapped
  rw [Nat.mul_comm (k q)] at oq
  have both := budget' p q
  rw [az,bz,ap,bp,aq,bq] at both
  norm_num at both
  split_ifs at both <;> omega

#print axioms crossed_thin_forces_full_degree

/-- Every other residual vertex shares an external neighbour with an
isolate. For two adjacent residual vertices, their attachments on each
side fit in seven places, and their intersections with the isolate's
attachments fit disjointly inside that smaller set. -/
theorem isolate_intersections (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (cap : ∀ i,G.degree i≤8) {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let L (i : V) := G.neighborFinset i∩A
    let T (i : V) := G.neighborFinset i∩B
    ∀ z∈R, G.neighborFinset z∩R=∅ →
    (∀ x∈R,x≠z → 0<(L z∩L x).card+(T z∩T x).card) ∧
    (∀ x∈R,∀ y∈R,G.Adj x y →
      (L x).card+(L y).card≤7 ∧ (T x).card+(T y).card≤7 ∧
      (L z∩L x).card+(L z∩L y).card≤(L z).card ∧
      (T z∩T x).card+(T z∩T y).card≤(T z).card) := by
  classical
  intro A B R L T z _ iso
  have away (x) (xm : x∈R) : ¬G.Adj x u ∧ ¬G.Adj x v := by
    simpa [R,A,B,G.adj_comm u x,G.adj_comm v x] using xm
  constructor
  · intro x xm ne
    have outside (w) (zw : G.Adj z w) : w∉R := fun wr => by
      have hit : w∈G.neighborFinset z∩R := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zw,wr⟩
      rw [iso] at hit
      exact notMem_empty _ hit
    obtain ⟨w,zw,xw⟩ := SixCycleCut.nonedge_common G sat ne.symm (fun zx => outside x zx xm)
    have ww : w∈A∪B := by
      by_contra no
      exact outside w zw (mem_compl.mpr no)
    have pos (S : Finset V) (wm : w∈S) : 0<(mask G S z∩mask G S x).card := card_pos.mpr ⟨w,
      mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zw,wm⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,wm⟩⟩⟩
    rcases mem_union.mp ww with wm|wm
    · exact Nat.add_pos_left (pos A wm) _
    · exact Nat.add_pos_right _ (pos B wm)
  · intro x xm y ym xy
    have bound (S : Finset V) (r : V) (rm : r∈S) (sz : S.card≤8) (rx : ¬G.Adj x r) (ry : ¬G.Adj y r) :
        (mask G S x).card+(mask G S y).card≤7 ∧
        (mask G S z∩mask G S x).card+(mask G S z∩mask G S y).card≤(mask G S z).card := by
      have trim (i : V) (ir : ¬G.Adj i r) : mask G S i⊆S.erase r := fun w h => mem_erase.mpr
        ⟨fun eq => ir (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1),(mem_inter.mp h).2⟩
      have dij := mask_disjoint G sat.prop S xy
      have cnt := card_le_card (union_subset (trim x rx) (trim y ry))
      rw [card_union_of_disjoint dij,card_erase_of_mem rm] at cnt
      refine ⟨by omega,?_⟩
      rw [←card_union_of_disjoint (dij.mono inter_subset_right inter_subset_right)]
      exact card_le_card (union_subset inter_subset_left inter_subset_left)
    have left := bound A v ((G.mem_neighborFinset _ _).mpr uv) (by simpa [A] using cap u)
      (away x xm).2 (away y ym).2
    have right := bound B u ((G.mem_neighborFinset _ _).mpr uv.symm) (by simpa [B] using cap v)
      (away x xm).1 (away y ym).1
    exact ⟨left.1,right.1,left.2,right.2⟩

#print axioms isolate_intersections
end Erdos23AdjacentNine.IsolateBoxes

namespace Erdos23AdjacentNine.SquareLeafCertificate
-- Each row records the attachments on sides A and B, the ambient
-- degree deficit, and the two intersections with the isolate's attachments.
structure Row where
  a : ℕ
  b : ℕ
  d : ℕ
  h : ℕ
  k : ℕ
  deriving DecidableEq

-- Enumerate the degree splits and overlap sizes that pass the pivot
-- and two-rectangle bounds for one vertex of residual degree n.
def pool (D A B n : ℕ) : List Row := do
  let d ← List.range (D+1)
  let a ← List.range 6
  let b := 8-n-d-a
  guard (a+b+d+n=8 ∧ D+d+2*max a b≤10)
  let h ← List.range (min a A+1)
  let k ← List.range (min b B+1)
  guard (0<h+k ∧ A*B+a*b+D≤21+h*k)
  pure ⟨a,b,d,h,k⟩

-- Adjacent vertices have disjoint attachments on both sides. Every
-- pair, including a nonedge, must satisfy the three-rectangle bound.
def compatible (D A B : ℕ) (edge : Bool) (x y : Row) : Bool :=
  (!edge || decide (x.a+y.a≤7 ∧ x.b+y.b≤7 ∧ x.h+y.h≤A ∧ x.k+y.k≤B)) &&
    decide (A*B+x.a*x.b+y.a*y.b+D≤21+x.h*x.k+y.h*y.k+
      (if edge then 0 else min x.a y.a*min x.b y.b))

-- Traverse the leaf, its parent, and the three other square corners.
def accepts (D A B dz : ℕ) : Bool :=
  let one := pool D A B 1
  let two := pool D A B 2
  let three := pool D A B 3
  let edge := compatible D A B true
  let non := compatible D A B false
  one.any fun l => dz+l.d≤D &&
    three.any fun p => dz+l.d+p.d≤D && edge l p &&
      two.any fun q => dz+l.d+p.d+q.d≤D && edge p q && non l q &&
        two.any fun r => dz+l.d+p.d+q.d+r.d≤D && edge q r && non p r && non l r &&
          two.any fun s => dz+l.d+p.d+q.d+r.d+s.d≤D && edge p s && edge r s &&
            non q s && non l s &&
            decide (D+Nat.dist (p.a+r.a+l.b+q.b+s.b) (p.b+r.b+l.a+q.a+s.a)≤2)

set_option maxRecDepth 12000
set_option maxHeartbeats 240000
private theorem impossible_0 : accepts 0 3 5 0 = false := by decide
private theorem impossible_1 : accepts 0 4 4 0 = false := by decide
private theorem impossible_2 : accepts 0 5 3 0 = false := by decide
private theorem impossible_3 : accepts 1 4 4 0 = false := by decide
private theorem impossible_4 : accepts 1 3 4 1 = false := by decide
private theorem impossible_5 : accepts 1 4 3 1 = false := by decide
private theorem impossible_6 : accepts 2 4 4 0 = false := by decide
private theorem impossible_7 : accepts 2 3 3 2 = false := by decide
theorem numeric_exclusion (D A B dz : Nat) (du : D≤2) (paid : dz≤D)
    (sum : A+B+dz=8) (pivot : D+dz+2*max A B≤10) : accepts D A B dz=false := by
  have l := Nat.le_max_left A B
  have r := Nat.le_max_right A B
  have cases : (D=0 ∧ A=3 ∧ B=5 ∧ dz=0) ∨
      (D=0 ∧ A=4 ∧ B=4 ∧ dz=0) ∨
      (D=0 ∧ A=5 ∧ B=3 ∧ dz=0) ∨
      (D=1 ∧ A=4 ∧ B=4 ∧ dz=0) ∨
      (D=1 ∧ A=3 ∧ B=4 ∧ dz=1) ∨
      (D=1 ∧ A=4 ∧ B=3 ∧ dz=1) ∨
      (D=2 ∧ A=4 ∧ B=4 ∧ dz=0) ∨
      (D=2 ∧ A=3 ∧ B=3 ∧ dz=2) := by
    have i : D=0 ∨ D=1 ∨ D=2 := by omega
    have j : dz=0 ∨ dz=1 ∨ dz=2 := by omega
    have a : A=3 ∨ A=4 ∨ A=5 := by omega
    rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;> rcases a with rfl|rfl|rfl <;> simp_all <;> omega
  rcases cases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact impossible_0
  · exact impossible_1
  · exact impossible_2
  · exact impossible_3
  · exact impossible_4
  · exact impossible_5
  · exact impossible_6
  · exact impossible_7

theorem in_pool (D A B n : Nat) (x : Row)
    (deficit : x.d≤D) (sum : x.a+x.b+x.d+n=8) (pivot : D+x.d+2*max x.a x.b≤10)
    (hA : x.h≤A) (ha : x.h≤x.a) (kB : x.k≤B) (kb : x.k≤x.b) (pos : 0<x.h+x.k)
    (ar : A*B+x.a*x.b+D≤21+x.h*x.k) : x∈pool D A B n := by
  rcases x with ⟨a,b,d,h,k⟩
  dsimp only at *
  have la := Nat.le_max_left a b
  have dr : d∈List.range (D+1) := List.mem_range.mpr (by omega)
  have ax : a∈List.range 6 := List.mem_range.mpr (by omega)
  have hr : h∈List.range (min a A+1) := List.mem_range.mpr (by omega)
  have kr : k∈List.range (min b B+1) := List.mem_range.mpr (by omega)
  have be : 8-n-d-a=b := by omega
  unfold pool
  change _∈List.flatMap _ _
  apply List.mem_flatMap.mpr ⟨d,dr,?_⟩
  apply List.mem_flatMap.mpr ⟨a,ax,?_⟩
  dsimp only
  rw [be]
  simp only [guard,show a+b+d+n=8 ∧ D+d+2*max a b≤10 from ⟨sum,pivot⟩,and_self,if_true,pure_bind]
  apply List.mem_flatMap.mpr ⟨h,hr,?_⟩
  apply List.mem_flatMap.mpr ⟨k,kr,?_⟩
  simp only [pos,ar,and_self,if_true]
  exact List.Mem.head _

theorem accepts_of_rows (D A B dz : Nat) (l p q r s : Row)
    (leaf : l∈pool D A B 1) (hub : p∈pool D A B 3)
    (cornerQ : q∈pool D A B 2) (cornerR : r∈pool D A B 2) (cornerS : s∈pool D A B 2)
    (lp : compatible D A B true l p) (pq : compatible D A B true p q)
    (qr : compatible D A B true q r) (ps : compatible D A B true p s) (rs : compatible D A B true r s)
    (lq : compatible D A B false l q) (pr : compatible D A B false p r)
    (lr : compatible D A B false l r) (qs : compatible D A B false q s) (ls : compatible D A B false l s)
    (total : dz+l.d+p.d+q.d+r.d+s.d≤D)
    (balance : D+Nat.dist (p.a+r.a+l.b+q.b+s.b) (p.b+r.b+l.a+q.a+s.a)≤2) :
    accepts D A B dz=true := by
  unfold accepts
  apply List.any_eq_true.mpr ⟨l,leaf,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,?_⟩
  apply List.any_eq_true.mpr ⟨p,hub,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨by omega,lp⟩,?_⟩
  apply List.any_eq_true.mpr ⟨q,cornerQ,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨by omega,pq⟩,lq⟩,?_⟩
  apply List.any_eq_true.mpr ⟨r,cornerR,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨by omega,qr⟩,pr⟩,lr⟩,?_⟩
  apply List.any_eq_true.mpr ⟨s,cornerS,?_⟩
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using And.intro (And.intro (And.intro
    (And.intro (And.intro total ps) rs) qs) ls) balance
end Erdos23AdjacentNine.SquareLeafCertificate

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.IsolateBoxes
open SquareLeafCertificate
open private mask mask_add mask_disjoint FiveHighParts.induced_volume from AdjacentNine
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Index zero is isolated, 1–2–3–4 form the cycle, and 5 adjoins 1. -/
def squareLeafNeighbors : Fin 6 → Finset (Fin 6) := ![∅,{2,4,5},{1,3},{2,4},{1,3},{1}]

/-- If the common nonneighbours of adjacent roots induce a square
with a pendant edge and an isolated vertex, the full graph admits
a bipartition with at most seventeen uncut edges. -/
theorem square_leaf_isolate_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8) {u v : V} (uv : G.Adj u v)
    (f : Fin 6 → V) (inj : Function.Injective f)
    (cover : (G.neighborFinset u∪G.neighborFinset v)ᶜ=univ.image f)
    (shape : ∀ i j,G.Adj (f i) (f j) ↔ j∈squareLeafNeighbors i) :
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
  let h (i : Fin 6) := (L 0∩L i).card
  let k (i : Fin 6) := (T 0∩T i).card
  let D := ∑ x∈R,(8-G.degree x)
  change R=univ.image f at cover
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have pull (F : V → ℕ) : (∑ x∈R,F x)=∑ i,F (f i) := by
    rw [cover,sum_image (fun _ _ _ _ eq => inj eq)]
  have six : R.card=6 := by rw [cover,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have rows (i : Fin 6) : mask G R (f i)=(squareLeafNeighbors i).image f := by
    ext w
    constructor
    · intro m
      obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ (mem_inter.mp m).2)
      exact mem_image_of_mem f ((shape i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
    · intro m
      obtain ⟨j,jm,rfl⟩ := mem_image.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((shape i j).mpr jm),inside j⟩
  let n (i : Fin 6) := (squareLeafNeighbors i).card
  have count (i : Fin 6) : (mask G R (f i)).card=n i := by rw [rows,card_image_of_injective _ inj]
  have sizes : n=![0,3,2,2,2,1] := by funext i; fin_cases i <;> decide
  have total : (∑ x∈R,(mask G R x).card)=2*(G.induce (R:Set V)).edgeFinset.card :=
    FiveHighParts.induced_volume G R
  have five : (G.induce (R:Set V)).edgeFinset.card=5 := by
    rw [pull] at total
    simp only [count,sizes] at total
    have tab : (∑ i : Fin 6,(![0,3,2,2,2,1] : Fin 6 → ℕ) i)=10 := by decide
    rw [tab] at total
    omega
  have iso : G.neighborFinset (f 0)∩R=∅ := by
    change mask G R (f 0)=∅
    rw [rows]; rfl
  let side : Finset (Fin 6) := {1,3}
  let g (x : V) := decide (x∈side.image f)
  let tag (x : V) := decide (x≠f 0)
  have gf (i : Fin 6) : g (f i)=decide (i∈side) := by simp [g,inj.eq_iff]
  have tf (i : Fin 6) : tag (f i)=decide (i≠0) := by simp [tag,inj.eq_iff]
  have pattern : ∀ i j : Fin 6,j∈squareLeafNeighbors i →
      decide (i≠0)=decide (j≠0) ∧ decide (i∈side)≠decide (j∈side) := by decide
  have coloring (x) (xm : x∈R) (y) (ym : y∈R) (edge : G.Adj x y) : tag x=tag y ∧ g x≠g y := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp (cover ▸ xm)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ ym)
    simp only [gf,tf]
    exact pattern i j ((shape i j).mp edge)
  let cost (t val : Bool) := ∑ x∈R.filter (fun x => tag x=t),
    if g x=val then (mask G A x).card else (mask G B x).card
  have bound := ComponentCut.component_budget G sat.prop cap uv six bad tag g coloring
  change 2*(G.induce (R:Set V)).edgeFinset.card+D+(∑ t,Nat.dist (cost t true) (cost t false))≤12 at bound
  rw [five] at bound
  have one := single_le_sum (s:=(univ : Finset Bool)) (f:=fun t => Nat.dist (cost t true) (cost t false))
    (fun _ _ => Nat.zero_le _) (mem_univ true)
  have delta : D+Nat.dist (cost true true) (cost true false)≤2 := by omega
  have Dle : D≤2 := by omega
  have sumCost (val : Bool) : cost true val=∑ i : Fin 6,if i≠0 then
      (if decide (i∈side)=val then a i else b i) else 0 := by
    dsimp only [cost]
    rw [sum_filter,pull]
    simp only [gf,tf,decide_eq_true_eq,a,b,L,T]
  have balance : D+Nat.dist (a 1+a 3+b 5+b 2+b 4) (b 1+b 3+a 5+a 2+a 4)≤2 := by
    rw [sumCost,sumCost] at delta
    simp only [Fin.sum_univ_succ] at delta
    change D+Nat.dist (0+(a 1+(b 2+(a 3+(b 4+(b 5+0)))))) (0+(b 1+(a 2+(b 3+(a 4+(a 5+0))))))≤2 at delta
    convert delta using 3 <;> omega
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
      ⟨g,fun x xm y ym xy => (coloring x (mem_erase.mp xm).2 y (mem_erase.mp ym).2 xy).2⟩ bound)
    change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+D+d i+2*max (a i) (b i) at fail
    rw [five] at fail; omega
  have dsum : d 0+d 5+d 1+d 2+d 3+d 4=D := by
    dsimp only [D]; rw [pull]
    change _=∑ i,d i
    simp only [Fin.sum_univ_succ]
    change _=d 0+(d 1+(d 2+(d 3+(d 4+(d 5+0)))))
    omega
  have dsmall (i : Fin 6) : d i≤D := single_le_sum (s:=R) (f:=fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) (inside i)
  let box (i : Fin 6) := L i ×ˢ T i
  let H := DenseThirteen.holes G A B
  have sub (i : Fin 6) : box i⊆H := SixIsolateCut.rect G sat.prop A B (f i)
  have id := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ i∈A,(B\G.neighborFinset i).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at id
  rw [←SixIsolateCut.holes_sum,five,six] at id
  have ub := Nat.mul_le_mul (by simpa [A] using cap u : A.card≤8) (by simpa [B] using cap v : B.card≤8)
  have hole : H.card+D≤21 := by dsimp only [H]; omega
  have pair (i : Fin 6) : a 0*b 0+a i*b i+D≤21+h i*k i := by
    have cnt := card_union_add_card_inter (box 0) (box i)
    have le := card_le_card (union_subset (sub 0) (sub i))
    rw [show (box 0∩box i).card=h i*k i by simp only [box,product_inter_product,card_product,h,k]] at cnt
    have area (j : Fin 6) : (box j).card=a j*b j := card_product ..
    rw [area 0,area i] at cnt
    omega
  obtain ⟨hits,edgebound⟩ := isolate_intersections G sat cap uv (f 0) (inside 0) iso
  let row (i : Fin 6) : Row := ⟨a i,b i,d i,h i,k i⟩
  have contains (i : Fin 6) (ne : i≠0) : row i∈pool D (a 0) (b 0) (n i) := in_pool _ _ _ _ _
    (dsmall i) (exterior i) (pivot i) (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    (card_le_card inter_subset_left) (card_le_card inter_subset_right) (hits _ (inside i) (inj.ne ne)) (pair i)
  have comp (i j : Fin 6) :
      compatible D (a 0) (b 0) (decide (j∈squareLeafNeighbors i)) (row i) (row j)=true := by
    have geom := five_edge_rectangle_budget G sat.prop mass cap uv six five (f 0) (f i) (f j)
    change a 0*b 0+a i*b i+a j*b j+D≤21+h i*k i+h j*k j+
      (if G.Adj (f i) (f j) then 0 else min (a i) (a j)*min (b i) (b j)) at geom
    by_cases e : j∈squareLeafNeighbors i
    · have edge := (shape i j).mpr e
      rw [if_pos edge] at geom
      obtain ⟨w,x,y,z⟩ := edgebound _ (inside i) _ (inside j) edge
      simp only [e,decide_true,compatible,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,if_true,row]
      exact ⟨⟨w,x,y,z⟩,geom⟩
    · have no := fun h => e ((shape i j).mp h)
      rw [if_neg no] at geom
      simpa [e,compatible,row] using geom
  have numeric := numeric_exclusion D (a 0) (b 0) (d 0) Dle (dsmall 0) (by simpa [sizes] using exterior 0) (pivot 0)
  have possible := accepts_of_rows D (a 0) (b 0) (d 0) (row 5) (row 1) (row 2) (row 3) (row 4)
    (contains 5 (by decide)) (contains 1 (by decide)) (contains 2 (by decide)) (contains 3 (by decide)) (contains 4 (by decide))
    (comp 5 1) (comp 1 2) (comp 2 3) (comp 1 4) (comp 3 4) (comp 5 2) (comp 1 3) (comp 5 3) (comp 2 4) (comp 5 4)
    dsum.le balance
  rw [numeric] at possible
  contradiction

#print axioms square_leaf_isolate_cut
end Erdos23AdjacentNine.IsolateBoxes
