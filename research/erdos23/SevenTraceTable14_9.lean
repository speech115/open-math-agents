import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_9
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group (model 9) [] 7 (((model 9).alphabet).drop 4) 38011697 :=
  closeGroup (model 9) [] (by decide +kernel)
private theorem g6 : Group (model 9) [16781312] 6 (((model 9).alphabet).drop 3) 21230385 :=
  closeGroup (model 9) [] (by decide +kernel)
private theorem g4 : Group (model 9) [] 7 (((model 9).alphabet).drop 3) 38011697 :=
  fork (model 9) (a:=16781312) (tail:=((model 9).alphabet).drop 4) g5 g6
private theorem g8 : Group (model 9) [16842752] 6 (((model 9).alphabet).drop 3) 21168945 :=
  closeGroup (model 9) [] (by decide +kernel)
private theorem g9 : Group (model 9) [16842752,16842752] 5 (((model 9).alphabet).drop 2) 4326193 :=
  closeGroup (model 9) [] (by decide +kernel)
private theorem g7 : Group (model 9) [16842752] 6 (((model 9).alphabet).drop 2) 21168945 :=
  fork (model 9) (a:=16842752) (tail:=((model 9).alphabet).drop 3) g8 g9
private theorem g3 : Group (model 9) [] 7 (((model 9).alphabet).drop 2) 38011697 :=
  fork (model 9) (a:=16842752) (tail:=((model 9).alphabet).drop 3) g4 g7
private theorem g12 : Group (model 9) [16846848] 6 (((model 9).alphabet).drop 3) 21164849 :=
  closeGroup (model 9) [] (by decide +kernel)
private theorem g13 : Group (model 9) [16846848,16842752] 5 (((model 9).alphabet).drop 2) 4322097 :=
  closeGroup (model 9) [] (by decide +kernel)
private theorem g11 : Group (model 9) [16846848] 6 (((model 9).alphabet).drop 2) 21164849 :=
  fork (model 9) (a:=16842752) (tail:=((model 9).alphabet).drop 3) g12 g13
private theorem g14 : Group (model 9) [16846848,16846848] 5 (((model 9).alphabet).drop 1) 4318001 :=
  closeGroup (model 9) [] (by decide +kernel)
private theorem g10 : Group (model 9) [16846848] 6 (((model 9).alphabet).drop 1) 21164849 :=
  fork (model 9) (a:=16846848) (tail:=((model 9).alphabet).drop 2) g11 g14
private theorem g2 : Group (model 9) [] 7 (((model 9).alphabet).drop 1) 38011697 :=
  fork (model 9) (a:=16846848) (tail:=((model 9).alphabet).drop 2) g3 g10
private theorem g15 : Group (model 9) [17825792] 6 (((model 9).alphabet).drop 0) 20185905 :=
  closeGroup (model 9) [] (by decide +kernel)
private theorem g1 : Group (model 9) [] 7 (((model 9).alphabet).drop 0) 38011697 :=
  fork (model 9) (a:=17825792) (tail:=((model 9).alphabet).drop 1) g2 g15
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 9).alphabet) ((model 9).target)) : Good (model 9) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_9
