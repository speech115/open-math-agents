import TripleExteriorFrame85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.BipartiteExterior85
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open private Independent from AdjacentNine
open private induced_tri from DenseNeighborhoodCut
open private DenseExterior85.zero from DenseExterior85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- With 27 exterior edges the exterior is bipartite. Placing its smaller
shore with the common neighbours loses at most thirteen edges in the graph. -/
theorem thirteen (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) {A B : Finset V}
    (F : Frame G A B) (dense : 27≤edgesOn G B) : ∃ c : V → Bool,lossOn G univ c≤26 := by
  classical
  let H := G.comap (Subtype.val : B → V)
  obtain ⟨d,proper⟩ := DenseNeighborhoodCut.dense_eleven_bipartite H (induced_tri G tri B)
    (by rw [Fintype.card_coe,F.sizeB]) dense
  let c (x : V) : Bool := if h : x∈B then d ⟨x,h⟩ else false
  have valid {x y} (xb : x∈B) (yb : y∈B) (e : G.Adj x y) : c x≠c y := by
    simpa only [c,dif_pos xb,dif_pos yb] using proper ⟨x,xb⟩ ⟨y,yb⟩ e
  let X := B.filter (fun x => c x=true)
  let Y := B\X
  have xb : X⊆B := filter_subset _ _
  have yb : Y⊆B := sdiff_subset
  have dis : Disjoint X Y := disjoint_sdiff_self_right
  have cov : X∪Y=B := union_sdiff_of_subset xb
  have ix : Independent G X := fun x hx y hy e =>
    valid (xb hx) (xb hy) e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have col (x) (h : x∈Y) : c x=false := by
    cases eq : c x
    · rfl
    · exact False.elim ((mem_sdiff.mp h).2 (mem_filter.mpr ⟨yb h,eq⟩))
  have iy : Independent G Y := fun x hx y hy e => valid (yb hx) (yb hy) e ((col x hx).trans (col y hy).symm)
  have size := card_union_of_disjoint dis
  rw [cov,F.sizeB] at size
  have side (P Q : Finset V) (small : P.card≤5) (dxy : Disjoint P Q) (xy : P∪Q=B)
      (ip : Independent G P) (iq : Independent G Q) : ∃ f : V → Bool,lossOn G univ f≤26 := by
    have incl : P⊆B := xy ▸ subset_union_left
    have cost := TripleExteriorFrame85.shore G F cap P incl ip
    have eq : B\P=Q := by rw [←xy]; exact union_sdiff_cancel_left dxy
    rw [eq,DenseExterior85.zero G _ iq] at cost
    exact ⟨fun x => decide (x∈A∪P),by omega⟩
  by_cases small : X.card≤5
  · exact side X Y small dis cov ix iy
  · exact side Y X (by omega) dis.symm (by rwa [union_comm Y X]) iy ix

#print axioms thirteen
end Erdos23AdjacentNine.BipartiteExterior85
