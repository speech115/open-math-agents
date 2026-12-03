import LastTraceTable14_0
import LastTraceTable14_1
import LastTraceTable14_2
import LastTraceTable14_3
import LastTraceTable14_4
import LastTraceTable14_5
namespace Erdos23AdjacentNine.LastTraceTables14
open LastPalettes14 (model)
theorem all_profiles (k : Fin 6) (L : List ℕ)
    (hm : L∈TraceBags15.bags 7 (model k).alphabet (model k).target) : TripleModel14.Good (model k) L := by
  fin_cases k
  · exact LastTraceTable14_0.all_profiles L hm
  · exact LastTraceTable14_1.all_profiles L hm
  · exact LastTraceTable14_2.all_profiles L hm
  · exact LastTraceTable14_3.all_profiles L hm
  · exact LastTraceTable14_4.all_profiles L hm
  · exact LastTraceTable14_5.all_profiles L hm
#print axioms all_profiles
end Erdos23AdjacentNine.LastTraceTables14
