import SevenClassify15
import DeletedMatching15
import PendantBiclique15
import EightEdgeCut15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SevenResidual15
open SixClasses15 SixTraceLabels15
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A pendant on the high-degree side of K₂,₃ and the graph obtained by deleting
two independent edges of K₃,₃ both yield the required cut in the full graph. -/
theorem two_shape_cut_85 {k : Fin 4} (choice : k=0 ∨ k=2)
    (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (g : Label → V)
    (near : ∀ i,g i∈repeated G) (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ SevenEdgeProfiles15.edge k i j=true) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  have cert : Nonempty (SevenShapeCut15.Checked k) := by
    rcases choice with rfl|rfl
    · exact PendantBiclique15.checked_shape
    · exact DeletedMatching15.checked_shape
  exact SevenShapeCut15.shape_cut_85 G cert.some sat order mass cap types p dp six g near cover shape

/-- Every transversal in a counterexample is one of the two remaining shapes. -/
theorem remaining_shapes {p : V} (K : Case G p) (R : Finset V) (sub : R⊆repeated G)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    ∃ (k : Fin 4) (f : Label ↪ V),(k=1 ∨ k=3) ∧ univ.map f=R ∧
      ∀ i j,G.Adj (f i) (f j) ↔ SevenEdgeProfiles15.edge k i j=true := by
  classical
  have cnt := (SixQuotientEdges15.edge_range G K R sub cover inj).1
  have seven := EightEdgeCut15.exactly_seven G K R sub cover inj
  obtain ⟨k,f,allv,shape⟩ := SevenClassify15.classify G R cnt seven K.sat.prop
  have near (i : Label) : f i∈repeated G := sub (allv ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have covers (x : V) (hx : x∈repeated G) : ∃ i,N G x=N G (f i) := by
    obtain ⟨v,vr,e⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) hx : N G x∈R.image (N G))
    obtain ⟨i,_,rfl⟩ := mem_map.mp (allv.symm ▸ vr : v∈univ.map f)
    exact ⟨i,e.symm⟩
  refine ⟨k,f,?_,allv,shape⟩
  by_contra other
  have choice : k=0 ∨ k=2 := by fin_cases k <;> simp_all
  exact K.bad (two_shape_cut_85 G choice K.sat K.order K.mass K.cap K.types p K.dp K.six f near covers shape)

#print axioms two_shape_cut_85
#print axioms remaining_shapes
end Erdos23AdjacentNine.SevenResidual15
