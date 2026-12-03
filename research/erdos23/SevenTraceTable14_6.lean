import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_6
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g3 : Group (model 6) [] 7 (((model 6).alphabet).drop 2) 38019857 :=
  closeGroup (model 6) [] (by decide +kernel)
private theorem g4 : Group (model 6) [17825792] 6 (((model 6).alphabet).drop 1) 20194065 :=
  closeGroup (model 6) [] (by decide +kernel)
private theorem g2 : Group (model 6) [] 7 (((model 6).alphabet).drop 1) 38019857 :=
  fork (model 6) (a:=17825792) (tail:=((model 6).alphabet).drop 2) g3 g4
private theorem g5 : Group (model 6) [17829888] 6 (((model 6).alphabet).drop 0) 20189969 :=
  closeGroup (model 6) [] (by decide +kernel)
private theorem g1 : Group (model 6) [] 7 (((model 6).alphabet).drop 0) 38019857 :=
  fork (model 6) (a:=17829888) (tail:=((model 6).alphabet).drop 1) g2 g5
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 6).alphabet) ((model 6).target)) : Good (model 6) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_6
