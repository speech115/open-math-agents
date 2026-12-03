import LastPalettes14
namespace Erdos23AdjacentNine.LastTraceTable14_2
open TripleModel14
open LastPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g2 : Group (model 2) [] 7 (((model 2).alphabet).drop 1) 71574033 :=
  closeGroup (model 2) [] (by decide +kernel)
private theorem g5 : Group (model 2) [17891328] 6 (((model 2).alphabet).drop 2) 53682705 :=
  closeGroup (model 2) [(259072,51,14),(259072,51,14),(259072,51,14),(259072,51,14)] (by decide +kernel)
private theorem g6 : Group (model 2) [17891328,17825792] 5 (((model 2).alphabet).drop 1) 35856913 :=
  closeGroup (model 2) [(1688608,11,63)] (by decide +kernel)
private theorem g4 : Group (model 2) [17891328] 6 (((model 2).alphabet).drop 1) 53682705 :=
  fork (model 2) (a:=17825792) (tail:=((model 2).alphabet).drop 2) g5 g6
private theorem g10 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 3) 35791377 :=
  closeGroup (model 2) [(1815584,76,51),(1290240,92,48),(1290240,92,48),(1306624,51,12),(1306624,51,12),(1831968,35,15),(1306624,51,12),(1831968,35,15),(1696800,76,51),(1696800,76,51)] (by decide +kernel)
private theorem g11 : Group (model 2) [17891328,17891328,16843008] 4 (((model 2).alphabet).drop 2) 18948369 :=
  closeGroup (model 2) [(1680416,76,51),(1680416,76,51),(1696800,11,31),(1696800,76,51),(1696800,35,15),(1696800,76,51)] (by decide +kernel)
private theorem g9 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 2) 35791377 :=
  fork (model 2) (a:=16843008) (tail:=((model 2).alphabet).drop 3) g10 g11
private theorem g12 : Group (model 2) [17891328,17891328,17825792] 4 (((model 2).alphabet).drop 1) 17965585 :=
  closeGroup (model 2) [(1631264,11,63),(943664,11,31)] (by decide +kernel)
private theorem g8 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 1) 35791377 :=
  fork (model 2) (a:=17825792) (tail:=((model 2).alphabet).drop 2) g9 g12
private theorem g13 : Group (model 2) [17891328,17891328,17891328] 4 (((model 2).alphabet).drop 0) 17900049 :=
  closeGroup (model 2) [(976432,11,31),(902176,92,16),(1885216,11,47),(1950752,76,55),(1950752,76,55),(1885216,11,47),(2025008,11,31),(1893936,14,23),(2025008,14,23),(1041968,14,31),(976432,11,31),(976432,11,15),(1832760,11,15)] (by decide +kernel)
private theorem g7 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 0) 35791377 :=
  fork (model 2) (a:=17891328) (tail:=((model 2).alphabet).drop 1) g8 g13
private theorem g3 : Group (model 2) [17891328] 6 (((model 2).alphabet).drop 0) 53682705 :=
  fork (model 2) (a:=17891328) (tail:=((model 2).alphabet).drop 1) g4 g7
private theorem g1 : Group (model 2) [] 7 (((model 2).alphabet).drop 0) 71574033 :=
  fork (model 2) (a:=17891328) (tail:=((model 2).alphabet).drop 1) g2 g3
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 2).alphabet) ((model 2).target)) : Good (model 2) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.LastTraceTable14_2
