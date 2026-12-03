import TripleWing15
import WingCut15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.WingContact15
open TripleWing15
open private N from Deficit85
open private mask mask_disjoint neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A full residual vertex without a degree-five neighbour is isolated
inside the six residual vertices. Otherwise its two neighbours both have
degree seven and internal degree three, which supplies a cut. -/
theorem isolated (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) {a b : V} (adj : G.Adj a b)
    (left : Side G a b) (right : Side G b a) (dc : (outer G a b).card=6)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    {x : V} (xm : x∈outer G a b) (dx : G.degree x=8)
    (floor : ∀ y∈mask G (outer G a b) x,7≤G.degree y) : mask G (outer G a b) x=∅ := by
  classical
  let D := outer G a b
  let L := wing G a b
  let R := wing G b a
  have swap : outer G b a=D := by simp only [D,outer,union_comm (N G b) (N G a)]
  have lb (v) (vm : v∈D) : G.degree v≤5+(mask G L v).card := left.overlap v vm
  have rb (v) (vm : v∈D) : G.degree v≤5+(mask G R v).card := right.overlap v (swap.symm ▸ vm)
  have count (y) (ym : y∈mask G D x) :
      (mask G D x).card=2 ∧ G.degree y=7 ∧ (mask G D y).card=3 := by
    obtain ⟨xy,yd⟩ := mem_inter.mp ym
    have rel := (G.mem_neighborFinset _ _).mp xy
    have combined (U : Finset V) (uc : U.card=5) : (mask G U x).card+(mask G U y).card≤5 := by
      rw [←card_union_of_disjoint (mask_disjoint G tri U rel),←uc]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    have lsum := combined L left.size
    have rsum := combined R right.size
    have lx := lb x xm; have rx := rb x xm
    have ly := lb y yd; have ry := rb y yd
    have dy := floor y ym
    have degrees (v) (vm : v∈D) : G.degree v=(mask G L v).card+(mask G R v).card+(mask G D v).card := left.outerDegree v vm
    have ex := degrees x xm; have ey := degrees y yd
    omega
  by_contra off
  obtain ⟨y,ym⟩ := nonempty_iff_ne_empty.mpr off
  obtain ⟨s,t,st,eq⟩ := card_eq_two.mp (count y ym).1
  have sm : s∈mask G D x := eq.symm ▸ mem_insert_self s _
  have tm : t∈mask G D x := eq.symm ▸ mem_insert_of_mem (mem_singleton_self t)
  have ss := (count s sm).2
  have tt := (count t tm).2
  have ab : Disjoint (N G a) (N G b) := by simpa [mask] using mask_disjoint G tri univ adj
  exact bad (WingCut15.pair_cut G (N G a) (N G b) D ab rfl dc
    (fun i hi j hj => neighbor_independent G tri a i j hi hj)
    (fun i hi j hj => neighbor_independent G tri b i j hi hj)
    cap (mem_inter.mp sm).2 (mem_inter.mp tm).2 st
    (neighbor_independent G tri x s t (mem_inter.mp sm).1 (mem_inter.mp tm).1) ss.1 tt.1 ss.2 tt.2)

#print axioms isolated
end Erdos23AdjacentNine.WingContact15
