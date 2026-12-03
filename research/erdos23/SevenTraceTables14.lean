import SevenTraceTable14_0
import SevenTraceTable14_1
import SevenTraceTable14_2
import SevenTraceTable14_3
import SevenTraceTable14_4
import SevenTraceTable14_5
import SevenTraceTable14_6
import SevenTraceTable14_7
import SevenTraceTable14_8
import SevenTraceTable14_9
import SevenTraceTable14_10
import SevenTraceTable14_11
import SevenTraceTable14_12
namespace Erdos23AdjacentNine.SevenTraceTables14
open SevenPalettes14 (model)
theorem all_profiles (k : Fin 13) (L : List ℕ)
    (hm : L∈TraceBags15.bags 7 (model k).alphabet (model k).target) : TripleModel14.Good (model k) L := by
  fin_cases k
  · exact SevenTraceTable14_0.all_profiles L hm
  · exact SevenTraceTable14_1.all_profiles L hm
  · exact SevenTraceTable14_2.all_profiles L hm
  · exact SevenTraceTable14_3.all_profiles L hm
  · exact SevenTraceTable14_4.all_profiles L hm
  · exact SevenTraceTable14_5.all_profiles L hm
  · exact SevenTraceTable14_6.all_profiles L hm
  · exact SevenTraceTable14_7.all_profiles L hm
  · exact SevenTraceTable14_8.all_profiles L hm
  · exact SevenTraceTable14_9.all_profiles L hm
  · exact SevenTraceTable14_10.all_profiles L hm
  · exact SevenTraceTable14_11.all_profiles L hm
  · exact SevenTraceTable14_12.all_profiles L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTables14
