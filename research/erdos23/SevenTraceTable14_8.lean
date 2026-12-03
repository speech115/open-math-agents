import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_8
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group (model 8) [] 7 (((model 8).alphabet).drop 4) 37896977 :=
  closeGroup (model 8) [] (by decide +kernel)
private theorem g6 : Group (model 8) [16842752] 6 (((model 8).alphabet).drop 3) 21054225 :=
  closeGroup (model 8) [(1721886,82,60),(1721886,82,60),(1574910,39,3),(1722366,82,60)] (by decide +kernel)
private theorem g4 : Group (model 8) [] 7 (((model 8).alphabet).drop 3) 37896977 :=
  fork (model 8) (a:=16842752) (tail:=((model 8).alphabet).drop 4) g5 g6
private theorem g8 : Group (model 8) [16846848] 6 (((model 8).alphabet).drop 3) 21050129 :=
  closeGroup (model 8) [(1722320,82,60),(1722320,82,60),(1722136,88,60),(1722136,88,60),(1722136,88,60),(657392,7,31),(657392,7,31),(1574896,39,3),(1574896,39,3),(1722352,7,31),(1722352,7,31),(1722352,39,3),(1722352,39,3)] (by decide +kernel)
private theorem g9 : Group (model 8) [16846848,16846848] 5 (((model 8).alphabet).drop 2) 4203281 :=
  closeGroup (model 8) [(149304,7,15),(149304,7,15),(1181496,39,11),(1181496,39,11),(1722168,39,11),(1181496,39,11),(1722168,39,11),(1574712,39,3),(1574712,39,3),(1722168,39,3),(1722168,39,3),(1722168,39,3)] (by decide +kernel)
private theorem g7 : Group (model 8) [16846848] 6 (((model 8).alphabet).drop 2) 21050129 :=
  fork (model 8) (a:=16846848) (tail:=((model 8).alphabet).drop 3) g8 g9
private theorem g3 : Group (model 8) [] 7 (((model 8).alphabet).drop 2) 37896977 :=
  fork (model 8) (a:=16846848) (tail:=((model 8).alphabet).drop 3) g4 g7
private theorem g12 : Group (model 8) [17825792] 6 (((model 8).alphabet).drop 3) 20071185 :=
  closeGroup (model 8) [(935216,7,47),(1574384,7,63),(1721840,7,63)] (by decide +kernel)
private theorem g13 : Group (model 8) [17825792,16846848] 5 (((model 8).alphabet).drop 2) 3224337 :=
  closeGroup (model 8) [(1443120,7,47),(1384752,7,15),(1443120,7,47),(1836336,7,63),(1909040,7,31),(1836336,7,47),(1983792,7,47),(1909040,88,29),(1983792,7,47),(1909808,7,31),(1909808,7,31),(2057264,7,31),(2057264,7,31)] (by decide +kernel)
private theorem g11 : Group (model 8) [17825792] 6 (((model 8).alphabet).drop 2) 20071185 :=
  fork (model 8) (a:=16846848) (tail:=((model 8).alphabet).drop 3) g12 g13
private theorem g14 : Group (model 8) [17825792,17825792] 5 (((model 8).alphabet).drop 1) 2245393 :=
  closeGroup (model 8) [(1574712,7,63)] (by decide +kernel)
private theorem g10 : Group (model 8) [17825792] 6 (((model 8).alphabet).drop 1) 20071185 :=
  fork (model 8) (a:=17825792) (tail:=((model 8).alphabet).drop 2) g11 g14
private theorem g2 : Group (model 8) [] 7 (((model 8).alphabet).drop 1) 37896977 :=
  fork (model 8) (a:=17825792) (tail:=((model 8).alphabet).drop 2) g3 g10
private theorem g19 : Group (model 8) [17829888] 6 (((model 8).alphabet).drop 4) 20067089 :=
  closeGroup (model 8) [(935904,88,28),(1000864,88,28),(1009456,19,31)] (by decide +kernel)
private theorem g20 : Group (model 8) [17829888,16842752] 5 (((model 8).alphabet).drop 3) 3224337 :=
  closeGroup (model 8) [(1443296,7,47),(1385936,45,34),(1443296,7,47),(1836512,39,35),(1910224,45,34),(1836512,39,35),(1983968,7,47),(1910224,45,34),(1983968,7,47),(1910256,7,31),(1910256,7,31),(2057712,19,29),(2057712,19,29)] (by decide +kernel)
private theorem g18 : Group (model 8) [17829888] 6 (((model 8).alphabet).drop 3) 20067089 :=
  fork (model 8) (a:=16842752) (tail:=((model 8).alphabet).drop 4) g19 g20
private theorem g26 : Group (model 8) [17829888,16846848] 5 (((model 8).alphabet).drop 7) 3220241 :=
  closeGroup (model 8) [(1394080,7,39),(1384848,39,35),(1394080,7,39)] (by decide +kernel)
private theorem g28 : Group (model 8) [17829888,16846848,1052928] 4 (((model 8).alphabet).drop 7) 2167313 :=
  closeGroup (model 8) [(1901984,39,35),(1909136,39,35),(1901984,39,35),(2049440,39,35),(1909136,39,35),(1901984,39,35),(2040208,88,28),(2049440,39,35),(1516848,7,47),(1516848,7,15),(1516848,7,47),(1516848,7,15)] (by decide +kernel)
private theorem g29 : Group (model 8) [17829888,16846848,1052928,1052928] 3 (((model 8).alphabet).drop 6) 1114385 :=
  closeGroup (model 8) [(1910064,7,31),(1910064,7,31),(1910064,39,35),(1910064,7,31),(2057520,7,31),(2057520,7,31),(2057520,7,47),(2057520,7,15)] (by decide +kernel)
private theorem g27 : Group (model 8) [17829888,16846848,1052928] 4 (((model 8).alphabet).drop 6) 2167313 :=
  fork (model 8) (a:=1052928) (tail:=((model 8).alphabet).drop 7) g28 g29
private theorem g25 : Group (model 8) [17829888,16846848] 5 (((model 8).alphabet).drop 6) 3220241 :=
  fork (model 8) (a:=1052928) (tail:=((model 8).alphabet).drop 7) g26 g27
private theorem g24 : Group (model 8) [17829888,16846848] 5 (((model 8).alphabet).drop 5) 3220241 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 8).alphabet).drop 6) 3220241 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g25 L m
private theorem g23 : Group (model 8) [17829888,16846848] 5 (((model 8).alphabet).drop 4) 3220241 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 8).alphabet).drop 5) 3220241 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g24 L m
private theorem g22 : Group (model 8) [17829888,16846848] 5 (((model 8).alphabet).drop 3) 3220241 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 8).alphabet).drop 4) 3220241 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g23 L m
private theorem g21 : Group (model 8) [17829888,16846848] 5 (((model 8).alphabet).drop 2) 3220241 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 8).alphabet).drop 3) 3220241 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g22 L m
private theorem g17 : Group (model 8) [17829888] 6 (((model 8).alphabet).drop 2) 20067089 :=
  fork (model 8) (a:=16846848) (tail:=((model 8).alphabet).drop 3) g18 g21
private theorem g30 : Group (model 8) [17829888,17825792] 5 (((model 8).alphabet).drop 1) 2241297 :=
  closeGroup (model 8) [(1672992,7,55),(1156880,7,23),(1672992,7,55),(1648432,7,31),(1648432,7,31)] (by decide +kernel)
private theorem g16 : Group (model 8) [17829888] 6 (((model 8).alphabet).drop 1) 20067089 :=
  fork (model 8) (a:=17825792) (tail:=((model 8).alphabet).drop 2) g17 g30
private theorem g31 : Group (model 8) [17829888,17829888] 5 (((model 8).alphabet).drop 0) 2237201 :=
  closeGroup (model 8) [(1684512,7,51),(1159696,7,51),(1684512,7,51),(1680944,7,55),(1680944,7,23),(1684248,108,48),(1680944,7,55),(1680944,7,23),(1685304,7,15),(1685304,7,15)] (by decide +kernel)
private theorem g15 : Group (model 8) [17829888] 6 (((model 8).alphabet).drop 0) 20067089 :=
  fork (model 8) (a:=17829888) (tail:=((model 8).alphabet).drop 1) g16 g31
private theorem g1 : Group (model 8) [] 7 (((model 8).alphabet).drop 0) 37896977 :=
  fork (model 8) (a:=17829888) (tail:=((model 8).alphabet).drop 1) g2 g15
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 8).alphabet) ((model 8).target)) : Good (model 8) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_8
