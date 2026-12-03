import LastPalettes14
namespace Erdos23AdjacentNine.LastTraceTable14_4
open TripleModel14
open LastPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g3 : Group (model 4) [] 7 (((model 4).alphabet).drop 2) 71451153 :=
  closeGroup (model 4) [] (by decide +kernel)
private theorem g5 : Group (model 4) [17829888] 6 (((model 4).alphabet).drop 2) 53621265 :=
  closeGroup (model 4) [(1684480,78,48),(1684480,78,48),(582656,14,23)] (by decide +kernel)
private theorem g7 : Group (model 4) [17829888,17829888] 5 (((model 4).alphabet).drop 2) 35791377 :=
  closeGroup (model 4) [(1683456,78,48),(1814528,78,48),(1814528,78,48),(1815584,78,48),(1831968,19,15),(1831968,19,15),(647168,14,31),(1695744,78,48),(1695744,78,48),(1631264,7,63),(1696272,78,48),(1696272,78,48),(1007616,14,31)] (by decide +kernel)
private theorem g8 : Group (model 4) [17829888,17829888,17829888] 4 (((model 4).alphabet).drop 1) 17961489 :=
  closeGroup (model 4) [(1679888,78,48),(1679888,78,48),(1697328,7,31),(1697328,19,15),(1000480,7,31),(1000480,7,31)] (by decide +kernel)
private theorem g6 : Group (model 4) [17829888,17829888] 5 (((model 4).alphabet).drop 1) 35791377 :=
  fork (model 4) (a:=17829888) (tail:=((model 4).alphabet).drop 2) g7 g8
private theorem g4 : Group (model 4) [17829888] 6 (((model 4).alphabet).drop 1) 53621265 :=
  fork (model 4) (a:=17829888) (tail:=((model 4).alphabet).drop 2) g5 g6
private theorem g2 : Group (model 4) [] 7 (((model 4).alphabet).drop 1) 71451153 :=
  fork (model 4) (a:=17829888) (tail:=((model 4).alphabet).drop 2) g3 g4
private theorem g11 : Group (model 4) [17891328] 6 (((model 4).alphabet).drop 2) 53559825 :=
  closeGroup (model 4) [(562208,14,19),(562208,14,19)] (by decide +kernel)
private theorem g14 : Group (model 4) [17891328,17829888] 5 (((model 4).alphabet).drop 3) 35729937 :=
  closeGroup (model 4) [(626720,78,49),(757792,14,27),(757792,78,49),(1683488,78,49),(1683488,78,49),(1741856,7,63),(1683488,78,49),(1758240,19,47),(1683488,78,49),(1758240,19,47),(1142816,14,39)] (by decide +kernel)
private theorem g15 : Group (model 4) [17891328,17829888,17825792] 4 (((model 4).alphabet).drop 2) 17904145 :=
  closeGroup (model 4) [(843824,14,23),(1401376,108,32),(843824,14,23),(843824,14,23)] (by decide +kernel)
private theorem g13 : Group (model 4) [17891328,17829888] 5 (((model 4).alphabet).drop 2) 35729937 :=
  fork (model 4) (a:=17825792) (tail:=((model 4).alphabet).drop 3) g14 g15
private theorem g20 : Group (model 4) [17891328,17829888,17829888] 4 (((model 4).alphabet).drop 5) 17900049 :=
  closeGroup (model 4) [(1015856,14,31),(1417760,108,32),(950320,14,31),(950320,14,31),(967728,7,31),(967728,7,31)] (by decide +kernel)
private theorem g21 : Group (model 4) [17891328,17829888,17829888,16781568] 3 (((model 4).alphabet).drop 4) 1118481 :=
  closeGroup (model 4) [(1942048,78,49),(1942048,78,49),(1926688,7,31),(2016304,7,31),(2016304,7,31),(1885232,14,23),(1885232,14,23),(2016304,19,47),(2016304,14,23)] (by decide +kernel)
private theorem g19 : Group (model 4) [17891328,17829888,17829888] 4 (((model 4).alphabet).drop 4) 17900049 :=
  fork (model 4) (a:=16781568) (tail:=((model 4).alphabet).drop 5) g20 g21
private theorem g22 : Group (model 4) [17891328,17829888,17829888,16842752] 3 (((model 4).alphabet).drop 3) 1057297 :=
  closeGroup (model 4) [(1015856,14,31)] (by decide +kernel)
private theorem g18 : Group (model 4) [17891328,17829888,17829888] 4 (((model 4).alphabet).drop 3) 17900049 :=
  fork (model 4) (a:=16842752) (tail:=((model 4).alphabet).drop 4) g19 g22
private theorem g23 : Group (model 4) [17891328,17829888,17829888,17825792] 3 (((model 4).alphabet).drop 2) 74257 :=
  closeGroup (model 4) [(1020208,14,31)] (by decide +kernel)
private theorem g17 : Group (model 4) [17891328,17829888,17829888] 4 (((model 4).alphabet).drop 2) 17900049 :=
  fork (model 4) (a:=17825792) (tail:=((model 4).alphabet).drop 3) g18 g23
private theorem g24 : Group (model 4) [17891328,17829888,17829888,17829888] 3 (((model 4).alphabet).drop 1) 70161 :=
  closeGroup (model 4) [(972080,7,15),(972080,7,15)] (by decide +kernel)
private theorem g16 : Group (model 4) [17891328,17829888,17829888] 4 (((model 4).alphabet).drop 1) 17900049 :=
  fork (model 4) (a:=17829888) (tail:=((model 4).alphabet).drop 2) g17 g24
private theorem g12 : Group (model 4) [17891328,17829888] 5 (((model 4).alphabet).drop 1) 35729937 :=
  fork (model 4) (a:=17829888) (tail:=((model 4).alphabet).drop 2) g13 g16
private theorem g10 : Group (model 4) [17891328] 6 (((model 4).alphabet).drop 1) 53559825 :=
  fork (model 4) (a:=17829888) (tail:=((model 4).alphabet).drop 2) g11 g12
private theorem g25 : Group (model 4) [17891328,17891328] 5 (((model 4).alphabet).drop 0) 35668497 :=
  closeGroup (model 4) [(1123360,14,35),(1123360,14,35),(1721376,3,63),(820784,14,23),(820784,14,23),(820784,14,23),(1721904,7,31),(1721904,7,31),(1722168,7,15),(1722168,7,15)] (by decide +kernel)
private theorem g9 : Group (model 4) [17891328] 6 (((model 4).alphabet).drop 0) 53559825 :=
  fork (model 4) (a:=17891328) (tail:=((model 4).alphabet).drop 1) g10 g25
private theorem g1 : Group (model 4) [] 7 (((model 4).alphabet).drop 0) 71451153 :=
  fork (model 4) (a:=17891328) (tail:=((model 4).alphabet).drop 1) g2 g9
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 4).alphabet) ((model 4).target)) : Good (model 4) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.LastTraceTable14_4
