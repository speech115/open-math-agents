import SixTraceBound15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.SixCycleCertificate15
open SixTraceLabels15 SixTraceColour15 SixTraceBound15
def linked (i j : Label) : Prop := j=i+1 ∨ i=j+1
instance (i j : Label) : Decidable (linked i j) := by unfold linked; infer_instance
def neighbours (i : Label) : Trace := univ.filter (linked i)
def side (i : Label) := decide (i∈({0,2,4} : Trace))
def pick (t : Trace) := decide (pay side true t≤pay side false t)

/-- The coefficients count the two middle labels on each path most
heavily. Each of the two bipartition triples has total weight six. -/
def coefficients : Label → ℕ := ![0,2,4,4,2,0]

/-- Verified on all independent subsets of the labelled hexagon. -/
theorem row_bound : ∀ t : Trace, quiet neighbours t →
    pay side (pick t) t+weight coefficients t≤6 := by decide +kernel

theorem totals : coreLoss neighbours side=0 ∧ volume neighbours=56 ∧ columns neighbours coefficients=46 := by
  decide +kernel

theorem distinct_rows : ∀ i j : Label,(∀ k,linked i k ↔ linked j k) → i=j := by decide +kernel
theorem rotate : ∀ k i j : Label,linked (k+i) (k+j) ↔ linked i j := by decide +kernel
theorem covered : ∀ k i : Label,∃ j,k+j=i := by decide +kernel

#print axioms row_bound
#print axioms totals
end Erdos23AdjacentNine.SixCycleCertificate15
