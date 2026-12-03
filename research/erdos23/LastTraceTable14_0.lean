import LastPalettes14
namespace Erdos23AdjacentNine.LastTraceTable14_0
open TripleModel14
open LastPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g2 : Group (model 0) [] 7 (((model 0).alphabet).drop 1) 73670673 :=
  closeGroup (model 0) [(0,51,15),(0,51,15)] (by decide +kernel)
private theorem g5 : Group (model 0) [17891328] 6 (((model 0).alphabet).drop 2) 55779345 :=
  closeGroup (model 0) [] (by decide +kernel)
private theorem g7 : Group (model 0) [17891328,17829888] 5 (((model 0).alphabet).drop 2) 37949457 :=
  closeGroup (model 0) [(229376,51,14),(229376,51,14),(131072,51,14),(131072,51,14)] (by decide +kernel)
private theorem g8 : Group (model 0) [17891328,17829888,17829888] 4 (((model 0).alphabet).drop 1) 20119569 :=
  closeGroup (model 0) [(229376,51,14),(229376,51,14),(131072,51,14),(131072,51,14),(131072,51,14),(131072,51,14),(131072,51,14),(148480,51,14),(148480,51,14),(148480,51,14),(148480,51,14),(148480,51,14)] (by decide +kernel)
private theorem g6 : Group (model 0) [17891328,17829888] 5 (((model 0).alphabet).drop 1) 37949457 :=
  fork (model 0) (a:=17829888) (tail:=((model 0).alphabet).drop 2) g7 g8
private theorem g4 : Group (model 0) [17891328] 6 (((model 0).alphabet).drop 1) 55779345 :=
  fork (model 0) (a:=17829888) (tail:=((model 0).alphabet).drop 2) g5 g6
private theorem g11 : Group (model 0) [17891328,17891328] 5 (((model 0).alphabet).drop 2) 37888017 :=
  closeGroup (model 0) [(98304,51,12),(98304,51,12),(196608,108,24)] (by decide +kernel)
private theorem g14 : Group (model 0) [17891328,17891328,17829888] 4 (((model 0).alphabet).drop 3) 20058129 :=
  closeGroup (model 0) [(229376,51,12),(229376,51,12),(229376,51,12),(229376,51,12),(229376,51,12),(229376,51,12),(229376,51,12),(196608,51,12),(196608,51,12),(196608,51,12),(196608,51,12)] (by decide +kernel)
private theorem g15 : Group (model 0) [17891328,17891328,17829888,17825792] 3 (((model 0).alphabet).drop 2) 2232337 :=
  closeGroup (model 0) [(1196032,19,47),(1196032,19,47),(1196032,19,47),(1704992,76,51),(1196032,19,47),(1704992,76,51)] (by decide +kernel)
private theorem g13 : Group (model 0) [17891328,17891328,17829888] 4 (((model 0).alphabet).drop 2) 20058129 :=
  fork (model 0) (a:=17825792) (tail:=((model 0).alphabet).drop 3) g14 g15
private theorem g16 : Group (model 0) [17891328,17891328,17829888,17829888] 3 (((model 0).alphabet).drop 1) 2228241 :=
  closeGroup (model 0) [(1196032,19,47),(1196032,51,12),(1196032,51,12),(1196032,51,12),(1721376,3,63),(1196032,19,47),(1196032,51,12),(1721376,19,47),(1196032,19,47),(1196032,51,12),(1721376,19,47),(1721376,76,51),(1196032,19,47),(1721376,76,51)] (by decide +kernel)
private theorem g12 : Group (model 0) [17891328,17891328,17829888] 4 (((model 0).alphabet).drop 1) 20058129 :=
  fork (model 0) (a:=17829888) (tail:=((model 0).alphabet).drop 2) g13 g16
private theorem g10 : Group (model 0) [17891328,17891328] 5 (((model 0).alphabet).drop 1) 37888017 :=
  fork (model 0) (a:=17829888) (tail:=((model 0).alphabet).drop 2) g11 g12
private theorem g19 : Group (model 0) [17891328,17891328,17891328] 4 (((model 0).alphabet).drop 2) 19996689 :=
  closeGroup (model 0) [(229376,51,8),(163840,51,8),(163840,51,8),(163840,51,8),(163840,51,8),(229376,51,8),(1703936,19,63),(672800,12,31)] (by decide +kernel)
private theorem g20 : Group (model 0) [17891328,17891328,17891328,17829888] 3 (((model 0).alphabet).drop 1) 2166801 :=
  closeGroup (model 0) [(1703936,19,63),(1703936,19,63),(1703936,19,63),(1703936,19,31),(1590304,76,55),(1721376,3,63),(1590304,76,55),(1721376,19,47),(1590304,76,55),(1721376,19,47),(1590304,76,55),(1721376,19,47)] (by decide +kernel)
private theorem g18 : Group (model 0) [17891328,17891328,17891328] 4 (((model 0).alphabet).drop 1) 19996689 :=
  fork (model 0) (a:=17829888) (tail:=((model 0).alphabet).drop 2) g19 g20
private theorem g21 : Group (model 0) [17891328,17891328,17891328,17891328] 3 (((model 0).alphabet).drop 0) 2105361 :=
  closeGroup (model 0) [(1197088,12,47),(1721376,3,63)] (by decide +kernel)
private theorem g17 : Group (model 0) [17891328,17891328,17891328] 4 (((model 0).alphabet).drop 0) 19996689 :=
  fork (model 0) (a:=17891328) (tail:=((model 0).alphabet).drop 1) g18 g21
private theorem g9 : Group (model 0) [17891328,17891328] 5 (((model 0).alphabet).drop 0) 37888017 :=
  fork (model 0) (a:=17891328) (tail:=((model 0).alphabet).drop 1) g10 g17
private theorem g3 : Group (model 0) [17891328] 6 (((model 0).alphabet).drop 0) 55779345 :=
  fork (model 0) (a:=17891328) (tail:=((model 0).alphabet).drop 1) g4 g9
private theorem g1 : Group (model 0) [] 7 (((model 0).alphabet).drop 0) 73670673 :=
  fork (model 0) (a:=17891328) (tail:=((model 0).alphabet).drop 1) g2 g3
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 0).alphabet) ((model 0).target)) : Good (model 0) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.LastTraceTable14_0
