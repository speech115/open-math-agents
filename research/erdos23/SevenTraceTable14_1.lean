import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_1
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g4 : Group (model 1) [] 7 (((model 1).alphabet).drop 3) 40116497 :=
  closeGroup (model 1) [(1049632,7,31),(1721376,7,63)] (by decide +kernel)
private theorem g5 : Group (model 1) [17829888] 6 (((model 1).alphabet).drop 2) 22286609 :=
  closeGroup (model 1) [(1049632,7,31),(1721376,7,63),(1049632,7,31),(1721376,7,63)] (by decide +kernel)
private theorem g3 : Group (model 1) [] 7 (((model 1).alphabet).drop 2) 40116497 :=
  fork (model 1) (a:=17829888) (tail:=((model 1).alphabet).drop 3) g4 g5
private theorem g8 : Group (model 1) [17891328] 6 (((model 1).alphabet).drop 3) 22225169 :=
  closeGroup (model 1) [(1573888,7,31),(1721376,7,63),(1573888,7,63),(1573888,7,47),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,31)] (by decide +kernel)
private theorem g9 : Group (model 1) [17891328,17829888] 5 (((model 1).alphabet).drop 2) 4395281 :=
  closeGroup (model 1) [(1573888,7,31),(1721376,7,63),(1573888,7,63),(1573888,7,47),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,31)] (by decide +kernel)
private theorem g7 : Group (model 1) [17891328] 6 (((model 1).alphabet).drop 2) 22225169 :=
  fork (model 1) (a:=17829888) (tail:=((model 1).alphabet).drop 3) g8 g9
private theorem g10 : Group (model 1) [17891328,17891328] 5 (((model 1).alphabet).drop 1) 4333841 :=
  closeGroup (model 1) [(1703936,7,31),(1721376,7,63),(1703936,7,63),(1703936,7,47),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,31),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,47)] (by decide +kernel)
private theorem g6 : Group (model 1) [17891328] 6 (((model 1).alphabet).drop 1) 22225169 :=
  fork (model 1) (a:=17891328) (tail:=((model 1).alphabet).drop 2) g7 g10
private theorem g2 : Group (model 1) [] 7 (((model 1).alphabet).drop 1) 40116497 :=
  fork (model 1) (a:=17891328) (tail:=((model 1).alphabet).drop 2) g3 g6
private theorem g13 : Group (model 1) [17895424] 6 (((model 1).alphabet).drop 2) 22221073 :=
  closeGroup (model 1) [(1573888,7,31),(1721376,7,63),(1573888,7,63),(1573888,7,47),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,31),(1573888,7,63),(1573888,7,47),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,31)] (by decide +kernel)
private theorem g14 : Group (model 1) [17895424,17891328] 5 (((model 1).alphabet).drop 1) 4329745 :=
  closeGroup (model 1) [(1703936,7,63),(1703936,7,47),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,31),(1703936,7,63),(1703936,7,55),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,47)] (by decide +kernel)
private theorem g12 : Group (model 1) [17895424] 6 (((model 1).alphabet).drop 1) 22221073 :=
  fork (model 1) (a:=17891328) (tail:=((model 1).alphabet).drop 2) g13 g14
private theorem g15 : Group (model 1) [17895424,17895424] 5 (((model 1).alphabet).drop 0) 4325649 :=
  closeGroup (model 1) [(1703936,7,63),(1703936,7,55),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,7,47)] (by decide +kernel)
private theorem g11 : Group (model 1) [17895424] 6 (((model 1).alphabet).drop 0) 22221073 :=
  fork (model 1) (a:=17895424) (tail:=((model 1).alphabet).drop 1) g12 g15
private theorem g1 : Group (model 1) [] 7 (((model 1).alphabet).drop 0) 40116497 :=
  fork (model 1) (a:=17895424) (tail:=((model 1).alphabet).drop 1) g2 g11
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 1).alphabet) ((model 1).target)) : Good (model 1) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_1
