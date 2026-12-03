import PentagonTraceCodes15
import TraceBags15
open Finset
namespace Erdos23AdjacentNine.PentagonLeafTable15
open SixTraceLabels15 SixTraceBound15 PentagonTraceCodes15

/-- A palette specifies colours for the six classes and a list of trace codes
whose singleton vertices receive colour true. Each triple position has its own list. -/
def options : Label → List Palette := ![
  [(5,[4112, 1052672, 1052688, 1114128, 1114368]), (11,[257, 65792, 1048832, 1114112, 1114368]), (9,[256, 65552, 1048832, 1052688, 1114368]), (5,[4112, 1052672, 1052688, 1114112, 1114368]), (9,[65792, 1048832, 1052688, 1114128, 1114368]), (5,[4096, 65552, 1052672, 1052688, 1114368]), (21,[16, 4097, 1052672, 1052688]), (9,[65792, 1048592, 1052688, 1114368]), (11,[257, 65792, 1048576, 1114368]), (11,[257, 65536, 1048832, 1114368]), (21,[4097, 1048592, 1052672, 1052688])],
  [(21,[4097, 4112, 1048592, 1052672, 1052688, 1114128]), (5,[4112, 65552, 1052672, 1052688, 1114128, 1114368]), (11,[65792, 1048832, 1114112, 1114128, 1114368]), (5,[65552, 1052688, 1114112, 1114368]), (5,[4112, 1052688, 1114112, 1114128, 1114368]), (11,[65792, 1048576, 1114128, 1114368]), (11,[65536, 1048832, 1114128, 1114368]), (5,[65552, 1048592, 1052672, 1052688, 1114368]), (9,[16, 65552, 1052688, 1114368]), (9,[1048592, 1052688, 1114128, 1114368]), (21,[16, 4097, 1052672, 1052688, 1114128])],
  [(11,[257, 65792, 1048832, 1114112, 1114128, 1114368]), (5,[1052672, 1052688, 1114112, 1114128, 1114368]), (11,[257, 65536, 1048832, 1114128, 1114368]), (5,[65552, 1052672, 1052688, 1114128, 1114368]), (9,[256, 1052688, 1114128, 1114368]), (9,[65552, 1048576, 1052688, 1114368]), (9,[65552, 1048592, 1052688, 1114368])],
  [(21,[4097, 4112, 1048592, 1052672, 1052688, 1114128]), (9,[1048592, 1048832, 1052688, 1114128, 1114368]), (11,[257, 1048832, 1114112, 1114128, 1114368]), (5,[4096, 1052688, 1114128, 1114368]), (9,[65552, 1048832, 1052688, 1114128, 1114368]), (5,[65552, 1048576, 1052688, 1114368]), (21,[16, 4097, 1052672, 1052688, 1114128])],
  [(11,[257, 65792, 1048832, 1114112, 1114128, 1114368]), (5,[4112, 65552, 1052672, 1052688, 1114128, 1114368]), (21,[4112, 1048592, 1052672, 1052688, 1114128]), (9,[65792, 1048592, 1048832, 1052688, 1114128, 1114368]), (9,[65552, 65792, 1048592, 1048832, 1052688, 1114368]), (11,[257, 65536, 1048832, 1114128, 1114368]), (21,[4112, 1048576, 1052688, 1114128]), (5,[65536, 65552, 1052688, 1114368]), (5,[65552, 1052688, 1114112, 1114368]), (5,[1052688, 1114112, 1114128, 1114368])],
  [(5,[4112, 1052672, 1052688, 1114128, 1114368]), (11,[65792, 1048832, 1114128, 1114368]), (5,[65552, 1052672, 1052688, 1114368]), (5,[4112, 1052688, 1114112, 1114368]), (11,[257, 1114112, 1114368]), (21,[4097, 1048592, 1052688])]]

def check (b : Label) : Bool := (TraceBags15.bags 9 alphabet (columns (row b) (digit b))).all fun L =>
  (options b).any fun C => decide (cost b L C ≤ 33)
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
private theorem check0 : check 0=true := by decide +kernel
private theorem check1 : check 1=true := by decide +kernel
private theorem check2 : check 2=true := by decide +kernel
private theorem check3 : check 3=true := by decide +kernel
private theorem check4 : check 4=true := by decide +kernel
private theorem check5 : check 5=true := by decide +kernel
theorem checked (b : Label) : check b=true := by
  fin_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

/-- Every enumerated multiset has a palette of ordered cost at most 33. -/
theorem colour (b : Label) (L : List ℕ) (mem : L ∈ TraceBags15.bags 9 alphabet (columns (row b) (digit b))) :
    ∃ C,cost b L C ≤ 33 := by
  have good := List.all_eq_true.mp (checked b) L mem
  obtain ⟨C,_,hc⟩ := List.any_eq_true.mp good
  exact ⟨C,of_decide_eq_true hc⟩

#print axioms colour
end Erdos23AdjacentNine.PentagonLeafTable15
