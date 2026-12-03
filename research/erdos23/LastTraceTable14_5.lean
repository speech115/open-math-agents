import LastPalettes14
namespace Erdos23AdjacentNine.LastTraceTable14_5
open TripleModel14
open LastPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g2 : Group (model 5) [] 7 (((model 5).alphabet).drop 1) 71442993 :=
  closeGroup (model 5) [] (by decide +kernel)
private theorem g5 : Group (model 5) [17891328] 6 (((model 5).alphabet).drop 2) 53551665 :=
  closeGroup (model 5) [(259840,51,14)] (by decide +kernel)
private theorem g6 : Group (model 5) [17891328,17825792] 5 (((model 5).alphabet).drop 1) 35725873 :=
  closeGroup (model 5) [(128032,14,23),(255536,14,31)] (by decide +kernel)
private theorem g4 : Group (model 5) [17891328] 6 (((model 5).alphabet).drop 1) 53551665 :=
  fork (model 5) (a:=17825792) (tail:=((model 5).alphabet).drop 2) g5 g6
private theorem g7 : Group (model 5) [17891328,17891328] 5 (((model 5).alphabet).drop 0) 35660337 :=
  closeGroup (model 5) [(111648,76,51),(242720,76,51),(242720,76,51),(242720,76,51),(259104,35,15),(259104,35,15),(255536,14,31),(190000,14,31),(190000,14,31),(190000,14,15),(58928,14,23),(190000,14,23),(259896,14,15)] (by decide +kernel)
private theorem g3 : Group (model 5) [17891328] 6 (((model 5).alphabet).drop 0) 53551665 :=
  fork (model 5) (a:=17891328) (tail:=((model 5).alphabet).drop 1) g4 g7
private theorem g1 : Group (model 5) [] 7 (((model 5).alphabet).drop 0) 71442993 :=
  fork (model 5) (a:=17891328) (tail:=((model 5).alphabet).drop 1) g2 g3
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 5).alphabet) ((model 5).target)) : Good (model 5) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.LastTraceTable14_5
