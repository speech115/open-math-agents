import MinFourExterior23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwentyThreeShores85
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open ExteriorRowMove85 (fiber)
open private mask Independent mask_disjoint mask_add neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private DenseExterior85.zero DenseExterior85.add_one from DenseExterior85
open private rect rect_partition rect_independent induced_rect count_holes holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Shores (B X Y : Finset V) (z : V) : Prop where
  xs : X.card=5
  ys : Y.card=5
  sep : Disjoint X Y
  out : z∉X∪Y
  cover : (X∪Y)∪{z}=B
  ix : Independent G X
  iy : Independent G Y

omit [Fintype V] in
theorem swap {B X Y : Finset V} {z} (L : Shores G B X Y z) : Shores G B Y X z :=
  ⟨L.ys,L.xs,L.sep.symm,by rw [union_comm]; exact L.out,by rw [union_comm Y X]; exact L.cover,L.iy,L.ix⟩

theorem off {B X Y : Finset V} {z} (L : Shores G B X Y z) :
    edgesOn G (B\X)=(mask G Y z).card := by
  classical
  have zx : z∉X := fun h => L.out (mem_union_left _ h)
  have zy : z∉Y := fun h => L.out (mem_union_right _ h)
  have eq : B\X=Y∪{z} := by rw [←L.cover,union_assoc]; exact union_sdiff_cancel_left (disjoint_union_right.mpr ⟨L.sep,by simpa using zx⟩)
  rw [eq,DenseExterior85.add_one G Y z zy,DenseExterior85.zero G Y L.iy,zero_add]

theorem missing_count {B X Y : Finset V} {z} (L : Shores G B X Y z) (mass : edgesOn G B=23) :
    (holes G X Y).card=2+(mask G X z).card+(mask G Y z).card := by
  have eq : rect G X Y=edgesOn G (X∪Y) := by
    have h := rect_partition G X Y L.sep (rect_independent G X L.ix) (rect_independent G Y L.iy)
    have w : rect G (X∪Y) (X∪Y)=2*edgesOn G (X∪Y) := induced_rect G _
    omega
  have tot := DenseExterior85.add_one G (X∪Y) z L.out
  rw [L.cover,mass,mask_add G z X Y L.sep,←eq] at tot
  have all := count_holes G X Y
  rw [L.xs,L.ys] at all; omega

/-- Every copy of the X row saves two undirected edges. An obstruction
forces strictly more contacts from z to Y than copies of X. -/
theorem budget {A B X Y : Finset V} {z} (F : Frame G A B) (L : Shores G B X Y z)
    (ia : Independent G A) (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=23)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (fiber G A B X).card<(mask G Y z).card ∧
    40+2*(fiber G A B X).card<(∑ x∈X,G.degree x)+2*(mask G Y z).card := by
  classical
  have sub : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  obtain ⟨c,h⟩ := ExteriorRowMove85.move G F cap ia X sub L.ix L.xs
  rw [off G L,mass] at h
  have lower : 34<lossOn G univ c := Nat.lt_of_not_ge (fun j => bad ⟨c,j⟩)
  have hi := sum_le_sum (s:=X) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,L.xs] at hi
  constructor <;> omega

/-- If z has at most two contacts on X, a vertex of Y with at most one
X-neighbour yields a cut by moving the other four vertices of Y. -/
theorem thin_column {A B X Y : Finset V} {z} (F : Frame G A B) (L : Shores G B X Y z)
    (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=23) (u : (mask G X z).card≤2)
    {y : V} (ym : y∈Y) (thin : (mask G X y).card≤1) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let P := Y.erase y
  have sub : P⊆B := L.cover ▸ subset_trans (subset_trans (erase_subset y Y) subset_union_right) subset_union_left
  have pc : P.card=4 := by rw [show P=Y.erase y from rfl,card_erase_of_mem ym,L.ys]
  have div : B\P=(X∪{z})∪{y} := by
    ext w
    have yz : z∉Y := fun h => L.out (mem_union_right _ h)
    by_cases wx : w∈X
    · have wy : w∉Y := disjoint_left.mp L.sep wx
      simp [←L.cover,P,wx,wy]
    · by_cases wz : w=z
      · subst w; simp [P,←L.cover,yz]
      · by_cases wy : w=y
        · subst w; simp [←L.cover,P,ym]
        · simp [←L.cover,P,wx,wz,wy]
  have zy : y≠z := fun eq => L.out (mem_union_right _ (eq ▸ ym))
  have zx : z∉X := fun h => L.out (mem_union_left _ h)
  have yout : y∉X∪{z} := fun h => (mem_union.mp h).elim (fun m => disjoint_left.mp L.sep m ym) (fun m => zy (mem_singleton.mp m))
  have e := DenseExterior85.add_one G (X∪{z}) y yout
  rw [DenseExterior85.add_one G X z zx,DenseExterior85.zero G X L.ix,zero_add,
    mask_add G y X {z} (disjoint_singleton_right.mpr zx)] at e
  have one : (mask G {z} y).card≤1 := (card_le_card (inter_subset_right : mask G {z} y⊆{z})).trans (by rw [card_singleton])
  have cost := TripleExteriorFrame85.shore G F cap P sub (fun i h j k => L.iy i (erase_subset _ _ h) j (erase_subset _ _ k))
  rw [mass,pc,div] at cost
  exact ⟨fun x => decide (x∈A∪P),by omega⟩

#print axioms missing_count
#print axioms budget
#print axioms thin_column
end Erdos23AdjacentNine.TwentyThreeShores85
