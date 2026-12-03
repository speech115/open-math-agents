import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_4
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g4 : Group (model 4) [] 7 (((model 4).alphabet).drop 3) 38019857 :=
  closeGroup (model 4) [] (by decide +kernel)
private theorem g5 : Group (model 4) [16846848] 6 (((model 4).alphabet).drop 2) 21173009 :=
  closeGroup (model 4) [] (by decide +kernel)
private theorem g3 : Group (model 4) [] 7 (((model 4).alphabet).drop 2) 38019857 :=
  fork (model 4) (a:=16846848) (tail:=((model 4).alphabet).drop 3) g4 g5
private theorem g6 : Group (model 4) [17825792] 6 (((model 4).alphabet).drop 1) 20194065 :=
  closeGroup (model 4) [(231224,28,11),(149304,7,15)] (by decide +kernel)
private theorem g2 : Group (model 4) [] 7 (((model 4).alphabet).drop 1) 38019857 :=
  fork (model 4) (a:=17825792) (tail:=((model 4).alphabet).drop 2) g3 g6
private theorem g8 : Group (model 4) [17891328] 6 (((model 4).alphabet).drop 1) 20128529 :=
  closeGroup (model 4) [(259840,92,14),(259840,92,14),(247584,7,15),(247584,7,55),(247584,7,55),(247584,92,14),(247584,7,55),(223024,7,31)] (by decide +kernel)
private theorem g9 : Group (model 4) [17891328,17891328] 5 (((model 4).alphabet).drop 0) 2237201 :=
  closeGroup (model 4) [(259104,7,15),(259104,7,59),(259104,7,59),(259104,92,12),(259104,92,12),(259104,92,12),(259104,92,12),(255536,7,31),(255536,7,31),(255536,7,31),(255536,7,15),(255536,7,23),(259896,7,15)] (by decide +kernel)
private theorem g7 : Group (model 4) [17891328] 6 (((model 4).alphabet).drop 0) 20128529 :=
  fork (model 4) (a:=17891328) (tail:=((model 4).alphabet).drop 1) g8 g9
private theorem g1 : Group (model 4) [] 7 (((model 4).alphabet).drop 0) 38019857 :=
  fork (model 4) (a:=17891328) (tail:=((model 4).alphabet).drop 1) g2 g7
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 4).alphabet) ((model 4).target)) : Good (model 4) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_4
