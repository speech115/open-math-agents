import CommonLeavesRows15
import CommonLeavesCentre15
import CommonLeavesOpposite15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.CommonLeavesCut15
open SixClasses15 SixTraceLabels15 SixTraceBound15 CommonLeavesShape15
open PentagonTraceCodes15 (digit code inverse)
open RepeatedLayout15 (repeated)
open private N S from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The two pendant vertices are numbered 4 and 5, and both meet 0 of the
square 0-1-2-3-0. The triple may initially be any of the six classes. -/
theorem common_leaves_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (g : Label → V) (near : ∀ i,g i∈repeated G)
    (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ CommonLeavesShape15.edge i j=true) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G p := ⟨sat,order,mass,cap,types,dp,six,bad⟩
  obtain ⟨b,M,rows⟩ := CoveredShape15.label_shape G K g near cover _ shape
  change ∀ i,trace G M (M.rep i)=row b i at rows
  obtain ⟨pos,allowed⟩ := CommonLeavesRows15.admissible G M K b rows
  have total := ClassTraceColumns15.columns G M (digit b)
  simp only [fun i => repeated_full G K (M.near i),rows] at total
  obtain ⟨L,lm,eq⟩ := ActualTraceBag15.enumerate G M b (row b) alphabet
    (counts G K).2.1 total sorted allowed
  have cert : Group b [] 9 alphabet (columns (row b) (digit b)) := by
    rcases pos with rfl|rfl
    · exact CommonLeavesCentre15.certificate
    · exact CommonLeavesOpposite15.certificate
  have good : Good b L := cert L lm
  have easy := CommonLeavesRows15.ordinary G M K b allowed L eq
  obtain ⟨C,bound⟩ := good.resolve_left (by simp [easy])
  have split (x) (xm : x∈S G) (y) (ym : y∈S G) (d : Disjoint (trace G M x) (trace G M y)) :
      code b (trace G M x) &&& code b (trace G M y)=0 :=
    (disj b _ (allowed x xm) _ (allowed y ym)).mp (by simpa only [inverse] using d)
  obtain ⟨c,h⟩ := ActualTraceBag15.lift G M b (row b) sat.prop rows L eq split C
  exact bad ⟨c,h.trans bound⟩

#print axioms common_leaves_cut_85
end Erdos23AdjacentNine.CommonLeavesCut15
