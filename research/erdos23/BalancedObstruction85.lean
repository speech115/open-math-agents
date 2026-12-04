import BalancedFive85
import FourteenCut85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.BalancedObstruction85
open TripleExteriorFrame85 (Frame exterior)
open BalancedHoles85 (Layout extra)
open FiveTotals16 (edgesOn)
open private N from Deficit85
open private mask Independent neighbor_independent from AdjacentNine
open private BalancedFive85.small_parameters from BalancedFive85
open private DenseExterior85.zero DenseExterior85.add_one from DenseExterior85
open private SingleTripleDense85.improve from SingleTripleDense85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem few_types (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G) (a : V)
    (cap : ∀ x,G.degree x≤8) (F : Frame G (N G a) (exterior G a)) (mass : edgesOn G (exterior G a)=24)
    {X Y : Finset V} {z : V} (L : Layout G (exterior G a) X Y z)
    (ux : 2≤(mask G X z).card) (vy : 2≤(mask G Y z).card) :
    (univ.image (N G)).card≤13 := by
  classical
  let B := exterior G a
  let U := mask G X z
  let W := mask G Y z
  let D := extra G X Y z
  have ⟨_,small,_⟩ := BalancedFive85.small_parameters U.card W.card D.card ux vy L.uxlt L.vylt L.count
  have b := BalancedRows85.exterior_rows G sat.prop L
  change (B.image (mask G B)).card≤5+2*D.card at b
  have classification (w) (sz : (mask G B w).card=5) := BalancedFive85.five G L ux vy (mask G B w)
    inter_subset_right (fun x hx y hy => neighbor_independent G sat.prop w x y (mem_inter.mp hx).1 (mem_inter.mp hy).1) sz
  have card2 : ({X,Y}:Finset (Finset V)).card≤2 := by
    simpa only [card_singleton] using card_insert_le X {Y}
  by_cases empty : D.card=0
  · let C : Finset (Finset V) := insert (U∪W) {X,Y}
    have cnt := ExteriorTypes85.count G sat a F cap mass C (by
      intro w _ sz
      change mask G B w∈C
      rcases classification w sz with h|h|⟨_,h⟩ <;> rw [h] <;> simp [C,U,W])
    have lim : C.card≤({X,Y}:Finset (Finset V)).card+1 := card_insert_le _ _
    change _≤1+(B.image (mask G B)).card+3+C.card at cnt; omega
  · have cnt := ExteriorTypes85.count G sat a F cap mass {X,Y} (by
      intro w _ sz
      change mask G B w∈({X,Y}:Finset (Finset V))
      rcases classification w sz with h|h|⟨e,_⟩
      · rw [h]; simp
      · rw [h]; simp
      · exact (empty e).elim)
    change _≤1+(B.image (mask G B)).card+3+({X,Y}:Finset (Finset V)).card at cnt; omega

/-- If z has one contact on the opposite shore, failure of a seventeen-edge
cut forces every vertex of this shore to have full degree. -/
theorem full_shore {A B X Y : Finset V} {z : V} (F : Frame G A B) (L : Layout G B X Y z)
    (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=24) (one : (mask G Y z).card=1)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ x∈X,G.degree x=8) ∧ lossOn G univ (fun x => decide (x∈A∪X))=36 := by
  classical
  have sub : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  have zx : z∉X := fun h => L.out (mem_union_left _ h)
  have zy : z∉Y := fun h => L.out (mem_union_right _ h)
  have dif : B\X=Y∪{z} := by
    rw [←L.cover,union_assoc]; exact union_sdiff_cancel_left (disjoint_union_right.mpr ⟨L.dis,by simpa using zx⟩)
  have cost := TripleExteriorFrame85.shore_exact G F X sub L.ix
  rw [mass,dif,DenseExterior85.add_one G Y z zy,DenseExterior85.zero G Y L.iy,one] at cost
  have upper := sum_le_sum (s:=X) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,L.left_size] at upper
  have lower : 34<lossOn G univ (fun x => decide (x∈A∪X)) := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
  have all : (∑ x∈X,G.degree x)=∑ _∈X,8 := by rw [sum_const,Nat.nsmul_eq_mul,L.left_size]; omega
  exact ⟨(sum_eq_sum_iff_of_le (fun x (_ : x∈X) => cap x)).mp all,by omega⟩

#print axioms few_types
#print axioms full_shore
end Erdos23AdjacentNine.BalancedObstruction85
