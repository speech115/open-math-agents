import LastPalettes14
namespace Erdos23AdjacentNine.LastTraceTable14_1
open TripleModel14
open LastPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g2 : Group (model 1) [] 7 (((model 1).alphabet).drop 1) 71574033 :=
  closeGroup (model 1) [] (by decide +kernel)
private theorem g4 : Group (model 1) [17826048] 6 (((model 1).alphabet).drop 1) 53747985 :=
  closeGroup (model 1) [] (by decide +kernel)
private theorem g5 : Group (model 1) [17826048,17826048] 5 (((model 1).alphabet).drop 0) 35921937 :=
  closeGroup (model 1) [] (by decide +kernel)
private theorem g3 : Group (model 1) [17826048] 6 (((model 1).alphabet).drop 0) 53747985 :=
  fork (model 1) (a:=17826048) (tail:=((model 1).alphabet).drop 1) g4 g5
private theorem g1 : Group (model 1) [] 7 (((model 1).alphabet).drop 0) 71574033 :=
  fork (model 1) (a:=17826048) (tail:=((model 1).alphabet).drop 1) g2 g3
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 1).alphabet) ((model 1).target)) : Good (model 1) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.LastTraceTable14_1
