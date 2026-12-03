import PairSplit0
import PairSplit1
import PairSplit2
namespace Erdos23AdjacentNine.PairException15
open PairWords15
def exceptions := PairSplit0.cases++PairSplit1.cases++PairSplit2.cases
theorem exceptional (L : List ℕ) (h : L∈exceptions) : Good L := by
  simp only [exceptions,List.mem_append] at h
  rcases h with (h|h)|h
  · exact PairSplit0.checked L h
  · exact PairSplit1.checked L h
  · exact PairSplit2.checked L h
#print axioms exceptional
end Erdos23AdjacentNine.PairException15
