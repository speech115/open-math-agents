import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_3
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g2 : Group (model 3) [] 7 (((model 3).alphabet).drop 1) 39985937 :=
  closeGroup (model 3) [] (by decide +kernel)
private theorem g4 : Group (model 3) [17829888] 6 (((model 3).alphabet).drop 1) 22156049 :=
  closeGroup (model 3) [] (by decide +kernel)
private theorem g5 : Group (model 3) [17829888,17829888] 5 (((model 3).alphabet).drop 0) 4326161 :=
  closeGroup (model 3) [] (by decide +kernel)
private theorem g3 : Group (model 3) [17829888] 6 (((model 3).alphabet).drop 0) 22156049 :=
  fork (model 3) (a:=17829888) (tail:=((model 3).alphabet).drop 1) g4 g5
private theorem g1 : Group (model 3) [] 7 (((model 3).alphabet).drop 0) 39985937 :=
  fork (model 3) (a:=17829888) (tail:=((model 3).alphabet).drop 1) g2 g3
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 3).alphabet) ((model 3).target)) : Good (model 3) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_3
