import ThreeCandidates15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TraceMultiplicity15
open SixTraceLabels15
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)

/-- Adjacent vertices cannot share a representative in their traces. -/
theorem separate (tri : G.CliqueFree 3) {x y} (xy : G.Adj x y) : Disjoint (trace G M x) (trace G M y) := by
  apply Finset.disjoint_left.mpr; intro i ix iy
  exact neighbor_independent G tri (M.rep i) _ _
    ((G.mem_neighborFinset _ _).mpr ((seen G M x i).mp ix).symm)
    ((G.mem_neighborFinset _ _).mpr ((seen G M y i).mp iy).symm) xy

/-- If at most three singleton vertices could meet a nonempty trace, the trace
occurs on at most two singletons. Neighbourhoods of singleton vertices are unique. -/
theorem at_most_two [Nonempty V] (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (t : Trace) (nonempty : t.Nonempty)
    (few : ((S G).filter (fun u => Disjoint t (trace G M u))).card≤3) :
    ((S G).filter (fun x => trace G M x=t)).card≤2 := by
  classical
  let T := (S G).filter fun x => trace G M x=t
  let D := (S G).filter fun u => Disjoint t (trace G M u)
  apply ThreeCandidates15.at_most_two G sat T D few
  · intro x xm y ym xy
    have h := separate G M sat.prop xy
    rw [(mem_filter.mp xm).2,(mem_filter.mp ym).2] at h
    obtain ⟨i,im⟩ := nonempty
    exact Finset.disjoint_left.mp h im im
  · intro x xm y ym u outside
    by_cases us : u∈S G
    · have block {v} (vm : v∈T) : ¬G.Adj v u := by
        intro vu
        have h := separate G M sat.prop vu
        rw [(mem_filter.mp vm).2] at h
        exact outside (mem_filter.mpr ⟨us,h⟩)
      exact iff_of_false (block xm) (block ym)
    · have ur : u∈repeated G := mem_compl.mpr us
      rw [←raw_seen G M x u ur,←raw_seen G M y u ur,(mem_filter.mp xm).2,(mem_filter.mp ym).2]
  · intro x xm y ym h
    have sy : y∈S G := (mem_filter.mp ym).1
    exact (mem_filter.mp sy).2 x h

#print axioms at_most_two
end Erdos23AdjacentNine.TraceMultiplicity15
