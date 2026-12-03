import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_5
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group (model 5) [] 7 (((model 5).alphabet).drop 4) 37889297 :=
  closeGroup (model 5) [] (by decide +kernel)
private theorem g6 : Group (model 5) [16781312] 6 (((model 5).alphabet).drop 3) 21107985 :=
  closeGroup (model 5) [] (by decide +kernel)
private theorem g4 : Group (model 5) [] 7 (((model 5).alphabet).drop 3) 37889297 :=
  fork (model 5) (a:=16781312) (tail:=((model 5).alphabet).drop 4) g5 g6
private theorem g8 : Group (model 5) [16842752] 6 (((model 5).alphabet).drop 3) 21046545 :=
  closeGroup (model 5) [(990,88,60),(990,88,60)] (by decide +kernel)
private theorem g9 : Group (model 5) [16842752,16842752] 5 (((model 5).alphabet).drop 2) 4203793 :=
  closeGroup (model 5) [] (by decide +kernel)
private theorem g7 : Group (model 5) [16842752] 6 (((model 5).alphabet).drop 2) 21046545 :=
  fork (model 5) (a:=16842752) (tail:=((model 5).alphabet).drop 3) g8 g9
private theorem g3 : Group (model 5) [] 7 (((model 5).alphabet).drop 2) 37889297 :=
  fork (model 5) (a:=16842752) (tail:=((model 5).alphabet).drop 3) g4 g7
private theorem g13 : Group (model 5) [16846848] 6 (((model 5).alphabet).drop 4) 21042449 :=
  closeGroup (model 5) [(2014,88,60),(2014,88,60)] (by decide +kernel)
private theorem g14 : Group (model 5) [16846848,16781312] 5 (((model 5).alphabet).drop 3) 4261137 :=
  closeGroup (model 5) [(2014,39,3),(2014,39,3)] (by decide +kernel)
private theorem g12 : Group (model 5) [16846848] 6 (((model 5).alphabet).drop 3) 21042449 :=
  fork (model 5) (a:=16781312) (tail:=((model 5).alphabet).drop 4) g13 g14
private theorem g15 : Group (model 5) [16846848,16842752] 5 (((model 5).alphabet).drop 2) 4199697 :=
  closeGroup (model 5) [(2014,39,3),(2014,39,3)] (by decide +kernel)
private theorem g11 : Group (model 5) [16846848] 6 (((model 5).alphabet).drop 2) 21042449 :=
  fork (model 5) (a:=16842752) (tail:=((model 5).alphabet).drop 3) g12 g15
private theorem g16 : Group (model 5) [16846848,16846848] 5 (((model 5).alphabet).drop 1) 4195601 :=
  closeGroup (model 5) [(2046,39,3),(2046,39,3),(2046,39,3),(2046,39,3),(2046,39,3)] (by decide +kernel)
private theorem g10 : Group (model 5) [16846848] 6 (((model 5).alphabet).drop 1) 21042449 :=
  fork (model 5) (a:=16846848) (tail:=((model 5).alphabet).drop 2) g11 g16
private theorem g2 : Group (model 5) [] 7 (((model 5).alphabet).drop 1) 37889297 :=
  fork (model 5) (a:=16846848) (tail:=((model 5).alphabet).drop 2) g3 g10
private theorem g20 : Group (model 5) [17825792] 6 (((model 5).alphabet).drop 3) 20063505 :=
  closeGroup (model 5) [(2032,88,29),(2032,88,29),(1520,39,35),(1520,39,35)] (by decide +kernel)
private theorem g21 : Group (model 5) [17825792,16842752] 5 (((model 5).alphabet).drop 2) 3220753 :=
  closeGroup (model 5) [(1520,39,35),(1520,39,35)] (by decide +kernel)
private theorem g19 : Group (model 5) [17825792] 6 (((model 5).alphabet).drop 2) 20063505 :=
  fork (model 5) (a:=16842752) (tail:=((model 5).alphabet).drop 3) g20 g21
private theorem g22 : Group (model 5) [17825792,16846848] 5 (((model 5).alphabet).drop 1) 3216657 :=
  closeGroup (model 5) [(1520,39,35),(1520,39,35),(1520,39,35),(496,39,3),(1520,39,35),(496,39,3),(1520,39,35)] (by decide +kernel)
private theorem g18 : Group (model 5) [17825792] 6 (((model 5).alphabet).drop 1) 20063505 :=
  fork (model 5) (a:=16846848) (tail:=((model 5).alphabet).drop 2) g19 g22
private theorem g23 : Group (model 5) [17825792,17825792] 5 (((model 5).alphabet).drop 0) 2237713 :=
  closeGroup (model 5) [(1848,39,3),(1848,39,3),(1848,39,3),(1848,39,3),(1848,39,3),(1848,39,3),(1848,39,3)] (by decide +kernel)
private theorem g17 : Group (model 5) [17825792] 6 (((model 5).alphabet).drop 0) 20063505 :=
  fork (model 5) (a:=17825792) (tail:=((model 5).alphabet).drop 1) g18 g23
private theorem g1 : Group (model 5) [] 7 (((model 5).alphabet).drop 0) 37889297 :=
  fork (model 5) (a:=17825792) (tail:=((model 5).alphabet).drop 1) g2 g17
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 5).alphabet) ((model 5).target)) : Good (model 5) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_5
