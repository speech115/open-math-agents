import CommonLeavesCut15
import PentagonLeafCut15
import SeparateLeavesCut15
import SixCoreOrbit16
open Finset SimpleGraph
namespace Erdos23AdjacentNine.SixEdgeFrontier15
open SixClasses15 SixTraceLabels15
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N from Deficit85

/-- Transport the physical labels used in each cut to the orbit classifier's numbering. -/
private def relabel : Fin 7 → Label → Label :=
  ![![0,1,5,2,3,4],
    ![0,1,4,2,3,5],
    ![0,4,1,2,3,5],
    ![0,1,4,2,3,5],
    ![0,1,4,2,3,5],
    ![0,1,4,5,2,3],
    ![0,1,3,5,4,2]]

private instance (i j : Label) : Decidable (IsolatedBiclique15.edge i j) := by
  unfold IsolatedBiclique15.edge
  infer_instance

private def biclique (i j : Label) := decide (IsolatedBiclique15.edge i j)

private def cycle (i j : Label) : Bool := decide (SixCycleCertificate15.linked i j)

private def named : Fin 7 → Label → Label → Bool :=
  ![CommonLeavesShape15.edge, SeparateLeaves15.edge false,
    biclique,
    SquarePathTable15.edge, SeparateLeaves15.edge true, PentagonTraceCodes15.baseEdge,
    cycle]

private theorem onto : ∀ k i,∃ j,relabel k j=i := by decide +kernel

private theorem agrees : ∀ k i j,relabel k j∈SixCoreShapes16.neighbours k (relabel k i) ↔
    named k i j=true := by decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V}

private theorem named_cut (K : Case G p) (k : Fin 7) (h : Label → V)
    (near : ∀ i,h i∈repeated G) (covers : ∀ x∈repeated G,∃ i,N G x=N G (h i))
    (marks : ∀ i j,G.Adj (h i) (h j) ↔ named k i j=true) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  fin_cases k
  · apply CommonLeavesCut15.common_leaves_cut_85 G K.sat K.order K.mass K.cap K.types p K.dp K.six h near covers
    exact marks
  · apply SeparateLeavesCut15.separate_leaves_cut_85 G false K.sat K.order K.mass K.cap K.types p K.dp K.six h near covers
    exact marks
  · apply IsolatedBiclique15.isolated_biclique_cut_85 G K.sat K.order K.mass K.cap K.types p K.dp K.six h near covers
    intro i j
    exact (marks i j).trans decide_eq_true_iff
  · apply SquarePathCut15.square_path_cut_85 G K.sat K.order K.mass K.cap K.types p K.dp K.six h near covers
    exact marks
  · apply SeparateLeavesCut15.separate_leaves_cut_85 G true K.sat K.order K.mass K.cap K.types p K.dp K.six h near covers
    exact marks
  · apply PentagonLeafCut15.pentagon_leaf_cut_85 G K.sat K.order K.mass K.cap K.types p K.dp K.six h near covers
    exact marks
  · apply HexagonCut15.hexagon_cut_85 G K.sat K.order K.mass K.cap K.types p K.dp K.six h near covers
    intro i j
    exact (marks i j).trans decide_eq_true_iff

/-- Every choice of a representative from each of the six repeated neighbourhood
classes in a counterexample has seven or eight induced (unordered) edges. -/
theorem seven_or_eight (K : Case G p) (R : Finset V) (sub : R⊆repeated G)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    edgesOn G R=7 ∨ edgesOn G R=8 := by
  classical
  obtain ⟨cnt,lo,hi⟩ := SixQuotientEdges15.edge_range G K R sub cover inj
  by_contra outside
  have sixEdges : edgesOn G R=6 := by omega
  obtain ⟨k,f,range,shape⟩ := SixCoreOrbit16.classify G R cnt sixEdges K.sat.prop
  let g (i : Label) := f (relabel k i)
  have near (i) : g i∈repeated G := sub (range ▸ mem_map.mpr ⟨_,mem_univ _,rfl⟩)
  have covers (x) (hx : x∈repeated G) : ∃ i,N G x=N G (g i) := by
    obtain ⟨v,vr,e⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) hx : N G x∈R.image (N G))
    obtain ⟨t,_,rfl⟩ := mem_map.mp (range.symm ▸ vr : v∈univ.map f)
    obtain ⟨i,eq⟩ := onto k t
    exact ⟨i,by simpa only [g,eq] using e.symm⟩
  have marks (i j) : G.Adj (g i) (g j) ↔ named k i j=true := (shape _ _).trans (agrees k i j)
  apply K.bad
  exact named_cut G K k g near covers marks

/-- In the 85-edge case, at most six edges on representatives suffice for the required cut. -/
theorem six_edge_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (R : Finset V) (sub : R⊆repeated G)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (sparse : edgesOn G R≤6) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  have h := seven_or_eight G (p:=p) ⟨sat,order,mass,cap,types,dp,six,bad⟩ R sub cover inj
  omega

#print axioms seven_or_eight
#print axioms six_edge_cut_85
end Erdos23AdjacentNine.SixEdgeFrontier15
