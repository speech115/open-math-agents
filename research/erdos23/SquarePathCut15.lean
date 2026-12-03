import CoveredShape15
import SquarePathTable15
import ClassTraceColumns15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SquarePathCut15
open SixClasses15 SixTraceLabels15
open PentagonTraceCodes15 (digit)
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private even_loss from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A triangle-free graph with these six labelled classes, nine singleton
vertices and degree eight on each representative has a cut losing at most
fifteen unordered edges. No counterexample assumption is needed. -/
theorem fifteen_edges (M : Labels G) (b : Label) (triangleFree : G.CliqueFree 3)
    (nine : (S G).card=9) (full : ∀ i,G.degree (M.rep i)=8)
    (shape : ∀ i,trace G M (M.rep i)=SquarePathTable15.rows b i) :
    ∃ c : V → Bool,lossOn G univ c≤30 := by
  have total := ClassTraceColumns15.columns G M (digit b)
  simp only [full,shape] at total
  obtain ⟨c,h⟩ := TraceTableLift15.lift_table G M b (SquarePathTable15.rows b)
    SquarePathTable15.alphabet 31 triangleFree nine shape total SquarePathTable15.sorted
    (SquarePathTable15.valid b) (SquarePathTable15.split b) (SquarePathTable15.palette_exists b)
  obtain ⟨k,hk⟩ := even_loss G c
  exact ⟨c,by omega⟩

/-- The six repeated classes are a four-cycle 0-1-2-3-0 with an attached
path 0-4-5. The triple class may initially have any label. -/
theorem square_path_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (g : Label → V)
    (near : ∀ i,g i∈repeated G) (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ SquarePathTable15.edge i j=true) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G p := ⟨sat,order,mass,cap,types,dp,six,bad⟩
  obtain ⟨b,M,rows⟩ := CoveredShape15.label_shape G K g near cover _ shape
  obtain ⟨c,h⟩ := fifteen_edges G M b sat.prop (counts G K).2.1
    (fun i => repeated_full G K (M.near i)) rows
  exact bad ⟨c,by omega⟩

#print axioms fifteen_edges
#print axioms square_path_cut_85
end Erdos23AdjacentNine.SquarePathCut15
