import AdjacentLeavesTable15
import OppositeLeavesTable15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SeparateLeavesCut15
open SixClasses15 SixTraceLabels15 SixTraceBound15 SeparateLeaves15
open PentagonTraceCodes15 (digit)
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private even_loss from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For nine singleton rows and six degree-eight representatives, the adjacent
attachments cost at most 16 unordered edges, and the opposite attachments at most 14. -/
theorem full_degrees_cut (M : Labels G) (o : Bool) (b : Label) (triangleFree : G.CliqueFree 3)
    (nine : (S G).card=9) (full : ∀ i,G.degree (M.rep i)=8)
    (rows : ∀ i,trace G M (M.rep i)=row o b i) :
    ∃ c : V → Bool,lossOn G univ c≤(if o then 28 else 32) := by
  have total := ClassTraceColumns15.columns G M (digit b)
  simp only [full,rows] at total
  have palettes : Group o b [] 9 (alphabet o) (columns (row o b) (digit b)) := by
    cases o
    · exact AdjacentLeavesTable15.certificate b
    · exact OppositeLeavesTable15.certificate b
  obtain ⟨c,h⟩ := TraceTableLift15.lift_table G M b (row o b) (alphabet o) (limit o)
    triangleFree nine rows total (sorted o) (valid o b) (disj o b) palettes
  obtain ⟨k,hk⟩ := even_loss G c
  refine ⟨c,?_⟩
  cases o <;> simp [limit] at h ⊢ <;> omega

/-- The bound needed in the 85-edge branch when the square's two leaves have
different parents. The triple class can be at any of the six labels. -/
theorem separate_leaves_cut_85 (o : Bool) (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (g : Label → V)
    (near : ∀ i,g i∈repeated G) (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ SeparateLeaves15.edge o i j=true) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G p := ⟨sat,order,mass,cap,types,dp,six,bad⟩
  obtain ⟨b,M,rows⟩ := CoveredShape15.label_shape G K g near cover _ shape
  obtain ⟨c,h⟩ := full_degrees_cut G M o b sat.prop (counts G K).2.1
    (fun i => repeated_full G K (M.near i)) rows
  apply bad
  exact ⟨c,h.trans (by cases o <;> decide)⟩

#print axioms full_degrees_cut
#print axioms separate_leaves_cut_85
end Erdos23AdjacentNine.SeparateLeavesCut15
