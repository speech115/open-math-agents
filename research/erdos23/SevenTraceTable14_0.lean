import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_0
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g1 : Group (model 0) [] 7 (((model 0).alphabet).drop 0) 42082577 :=
  closeGroup (model 0) [] (by decide +kernel)
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 0).alphabet) ((model 0).target)) : Good (model 0) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_0
