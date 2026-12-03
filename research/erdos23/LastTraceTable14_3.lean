import LastPalettes14
namespace Erdos23AdjacentNine.LastTraceTable14_3
open TripleModel14
open LastPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g3 : Group (model 3) [] 7 (((model 3).alphabet).drop 2) 71573553 :=
  closeGroup (model 3) [] (by decide +kernel)
private theorem g5 : Group (model 3) [17825792] 6 (((model 3).alphabet).drop 2) 53747761 :=
  closeGroup (model 3) [(258048,51,15)] (by decide +kernel)
private theorem g6 : Group (model 3) [17825792,17825792] 5 (((model 3).alphabet).drop 1) 35921969 :=
  closeGroup (model 3) [] (by decide +kernel)
private theorem g4 : Group (model 3) [17825792] 6 (((model 3).alphabet).drop 1) 53747761 :=
  fork (model 3) (a:=17825792) (tail:=((model 3).alphabet).drop 2) g5 g6
private theorem g2 : Group (model 3) [] 7 (((model 3).alphabet).drop 1) 71573553 :=
  fork (model 3) (a:=17825792) (tail:=((model 3).alphabet).drop 2) g3 g4
private theorem g9 : Group (model 3) [17891328] 6 (((model 3).alphabet).drop 2) 53682225 :=
  closeGroup (model 3) [(259840,51,14),(259072,51,14),(259072,51,14)] (by decide +kernel)
private theorem g10 : Group (model 3) [17891328,17825792] 5 (((model 3).alphabet).drop 1) 35856433 :=
  closeGroup (model 3) [(259072,51,14),(259072,51,14),(115744,51,14)] (by decide +kernel)
private theorem g8 : Group (model 3) [17891328] 6 (((model 3).alphabet).drop 1) 53682225 :=
  fork (model 3) (a:=17825792) (tail:=((model 3).alphabet).drop 2) g9 g10
private theorem g13 : Group (model 3) [17891328,17891328] 5 (((model 3).alphabet).drop 2) 35790897 :=
  closeGroup (model 3) [(242720,76,51),(258048,51,12),(258048,51,12),(259104,51,12),(258048,51,12),(259104,51,12),(123936,76,51),(123936,76,51)] (by decide +kernel)
private theorem g14 : Group (model 3) [17891328,17891328,17825792] 4 (((model 3).alphabet).drop 1) 17965105 :=
  closeGroup (model 3) [(123936,76,51),(123936,76,51),(222768,14,31)] (by decide +kernel)
private theorem g12 : Group (model 3) [17891328,17891328] 5 (((model 3).alphabet).drop 1) 35790897 :=
  fork (model 3) (a:=17825792) (tail:=((model 3).alphabet).drop 2) g13 g14
private theorem g15 : Group (model 3) [17891328,17891328,17891328] 4 (((model 3).alphabet).drop 0) 17899569 :=
  closeGroup (model 3) [(255536,14,31),(115744,76,55),(115744,76,55),(190000,51,15),(190000,51,15),(255536,14,31),(255536,14,31),(259896,11,15)] (by decide +kernel)
private theorem g11 : Group (model 3) [17891328,17891328] 5 (((model 3).alphabet).drop 0) 35790897 :=
  fork (model 3) (a:=17891328) (tail:=((model 3).alphabet).drop 1) g12 g15
private theorem g7 : Group (model 3) [17891328] 6 (((model 3).alphabet).drop 0) 53682225 :=
  fork (model 3) (a:=17891328) (tail:=((model 3).alphabet).drop 1) g8 g11
private theorem g1 : Group (model 3) [] 7 (((model 3).alphabet).drop 0) 71573553 :=
  fork (model 3) (a:=17891328) (tail:=((model 3).alphabet).drop 1) g2 g7
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 3).alphabet) ((model 3).target)) : Good (model 3) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.LastTraceTable14_3
