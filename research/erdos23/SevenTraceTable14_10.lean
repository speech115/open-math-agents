import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_10
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group (model 10) [] 7 (((model 10).alphabet).drop 4) 37888817 :=
  closeGroup (model 10) [] (by decide +kernel)
private theorem g6 : Group (model 10) [16781312] 6 (((model 10).alphabet).drop 3) 21107505 :=
  closeGroup (model 10) [] (by decide +kernel)
private theorem g4 : Group (model 10) [] 7 (((model 10).alphabet).drop 3) 37888817 :=
  fork (model 10) (a:=16781312) (tail:=((model 10).alphabet).drop 4) g5 g6
private theorem g8 : Group (model 10) [16842752] 6 (((model 10).alphabet).drop 3) 21046065 :=
  closeGroup (model 10) [(1721310,88,60),(1721310,88,60),(1721310,88,60),(1721310,88,60),(1721310,88,60)] (by decide +kernel)
private theorem g9 : Group (model 10) [16842752,16842752] 5 (((model 10).alphabet).drop 2) 4203313 :=
  closeGroup (model 10) [] (by decide +kernel)
private theorem g7 : Group (model 10) [16842752] 6 (((model 10).alphabet).drop 2) 21046065 :=
  fork (model 10) (a:=16842752) (tail:=((model 10).alphabet).drop 3) g8 g9
private theorem g3 : Group (model 10) [] 7 (((model 10).alphabet).drop 2) 37888817 :=
  fork (model 10) (a:=16842752) (tail:=((model 10).alphabet).drop 3) g4 g7
private theorem g13 : Group (model 10) [16846848] 6 (((model 10).alphabet).drop 4) 21041969 :=
  closeGroup (model 10) [(1722334,88,60),(1722334,88,60),(1722334,88,60),(1722334,88,60),(1722334,88,60)] (by decide +kernel)
private theorem g14 : Group (model 10) [16846848,16781312] 5 (((model 10).alphabet).drop 3) 4260657 :=
  closeGroup (model 10) [(657374,88,60),(657374,88,60),(1574878,88,60),(1722334,88,60),(1574878,88,60),(1722334,88,60),(1722334,88,60),(657374,88,60),(1574878,88,60),(1722334,88,60),(1722334,88,60)] (by decide +kernel)
private theorem g12 : Group (model 10) [16846848] 6 (((model 10).alphabet).drop 3) 21041969 :=
  fork (model 10) (a:=16781312) (tail:=((model 10).alphabet).drop 4) g13 g14
private theorem g15 : Group (model 10) [16846848,16842752] 5 (((model 10).alphabet).drop 2) 4199217 :=
  closeGroup (model 10) [(1574878,88,60),(1574878,88,60),(1574878,88,60),(1574878,88,60),(1722334,88,60),(1722334,88,60),(1722334,88,60),(1574878,88,60),(1574878,88,60),(1722334,88,60),(1722334,88,60)] (by decide +kernel)
private theorem g11 : Group (model 10) [16846848] 6 (((model 10).alphabet).drop 2) 21041969 :=
  fork (model 10) (a:=16842752) (tail:=((model 10).alphabet).drop 3) g12 g15
private theorem g22 : Group (model 10) [16846848,16846848] 5 (((model 10).alphabet).drop 7) 4195121 :=
  closeGroup (model 10) [(2046,39,3),(2046,39,3),(2046,39,3)] (by decide +kernel)
private theorem g24 : Group (model 10) [16846848,16846848,1048848] 4 (((model 10).alphabet).drop 7) 3146273 :=
  closeGroup (model 10) [(1050622,39,3),(1050622,39,3),(1574910,39,3),(1050622,39,3),(1574910,39,3),(657406,39,3),(657406,39,3),(1050622,39,3),(1574910,39,3),(657406,39,3)] (by decide +kernel)
private theorem g25 : Group (model 10) [16846848,16846848,1048848,1048848] 3 (((model 10).alphabet).drop 6) 2097425 :=
  closeGroup (model 10) [(1574910,39,3),(1574910,39,3),(1574910,39,3),(1574910,39,3),(1574910,39,3),(1574910,39,3),(1574910,39,3),(1722366,39,3),(1722366,88,60),(1574910,39,3),(1722366,88,60),(1722366,39,3),(1722366,88,60)] (by decide +kernel)
private theorem g23 : Group (model 10) [16846848,16846848,1048848] 4 (((model 10).alphabet).drop 6) 3146273 :=
  fork (model 10) (a:=1048848) (tail:=((model 10).alphabet).drop 7) g24 g25
private theorem g21 : Group (model 10) [16846848,16846848] 5 (((model 10).alphabet).drop 6) 4195121 :=
  fork (model 10) (a:=1048848) (tail:=((model 10).alphabet).drop 7) g22 g23
private theorem g26 : Group (model 10) [16846848,16846848,1048849] 4 (((model 10).alphabet).drop 5) 3146272 :=
  closeGroup (model 10) [(1050622,39,3),(1574910,39,3),(657406,39,3),(1574910,39,3),(1574910,39,3),(1574910,39,3),(1722366,88,60),(1722366,88,60)] (by decide +kernel)
private theorem g20 : Group (model 10) [16846848,16846848] 5 (((model 10).alphabet).drop 5) 4195121 :=
  fork (model 10) (a:=1048849) (tail:=((model 10).alphabet).drop 6) g21 g26
private theorem g19 : Group (model 10) [16846848,16846848] 5 (((model 10).alphabet).drop 4) 4195121 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 10).alphabet).drop 5) 4195121 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g20 L m
private theorem g18 : Group (model 10) [16846848,16846848] 5 (((model 10).alphabet).drop 3) 4195121 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 10).alphabet).drop 4) 4195121 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g19 L m
private theorem g17 : Group (model 10) [16846848,16846848] 5 (((model 10).alphabet).drop 2) 4195121 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 10).alphabet).drop 3) 4195121 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g18 L m
private theorem g16 : Group (model 10) [16846848,16846848] 5 (((model 10).alphabet).drop 1) 4195121 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 10).alphabet).drop 2) 4195121 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g17 L m
private theorem g10 : Group (model 10) [16846848] 6 (((model 10).alphabet).drop 1) 21041969 :=
  fork (model 10) (a:=16846848) (tail:=((model 10).alphabet).drop 2) g11 g16
private theorem g2 : Group (model 10) [] 7 (((model 10).alphabet).drop 1) 37888817 :=
  fork (model 10) (a:=16846848) (tail:=((model 10).alphabet).drop 2) g3 g10
private theorem g29 : Group (model 10) [17825792] 6 (((model 10).alphabet).drop 2) 20063025 :=
  closeGroup (model 10) [(1009648,88,29),(861680,39,35),(861680,39,35),(1009136,88,29),(861680,39,35),(861680,39,35),(1009136,88,29)] (by decide +kernel)
private theorem g36 : Group (model 10) [17825792,16846848] 5 (((model 10).alphabet).drop 7) 3216177 :=
  closeGroup (model 10) [] (by decide +kernel)
private theorem g38 : Group (model 10) [17825792,16846848,1048848] 4 (((model 10).alphabet).drop 7) 2167329 :=
  closeGroup (model 10) [(1385968,39,35),(1638896,39,35),(1385968,39,35),(1638896,39,35),(1385968,39,35)] (by decide +kernel)
private theorem g39 : Group (model 10) [17825792,16846848,1048848,1048848] 3 (((model 10).alphabet).drop 6) 1118481 :=
  closeGroup (model 10) [(1910256,39,35),(1835504,39,35),(1910256,39,35),(1910256,39,35),(1909232,39,35),(1910256,39,35),(1910256,39,35),(1982960,88,29),(1910256,39,35),(2057712,39,35)] (by decide +kernel)
private theorem g37 : Group (model 10) [17825792,16846848,1048848] 4 (((model 10).alphabet).drop 6) 2167329 :=
  fork (model 10) (a:=1048848) (tail:=((model 10).alphabet).drop 7) g38 g39
private theorem g35 : Group (model 10) [17825792,16846848] 5 (((model 10).alphabet).drop 6) 3216177 :=
  fork (model 10) (a:=1048848) (tail:=((model 10).alphabet).drop 7) g36 g37
private theorem g40 : Group (model 10) [17825792,16846848,1048849] 4 (((model 10).alphabet).drop 5) 2167328 :=
  closeGroup (model 10) [(1638896,39,35),(1385968,39,35),(1835504,39,35),(1910256,39,35),(1909232,39,35),(1910256,39,35),(1982960,88,29),(1910256,39,35),(2056688,88,29),(2057712,88,29)] (by decide +kernel)
private theorem g34 : Group (model 10) [17825792,16846848] 5 (((model 10).alphabet).drop 5) 3216177 :=
  fork (model 10) (a:=1048849) (tail:=((model 10).alphabet).drop 6) g35 g40
private theorem g33 : Group (model 10) [17825792,16846848] 5 (((model 10).alphabet).drop 4) 3216177 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 10).alphabet).drop 5) 3216177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g34 L m
private theorem g32 : Group (model 10) [17825792,16846848] 5 (((model 10).alphabet).drop 3) 3216177 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 10).alphabet).drop 4) 3216177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g33 L m
private theorem g31 : Group (model 10) [17825792,16846848] 5 (((model 10).alphabet).drop 2) 3216177 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 10).alphabet).drop 3) 3216177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g32 L m
private theorem g30 : Group (model 10) [17825792,16846848] 5 (((model 10).alphabet).drop 1) 3216177 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 10).alphabet).drop 2) 3216177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g31 L m
private theorem g28 : Group (model 10) [17825792] 6 (((model 10).alphabet).drop 1) 20063025 :=
  fork (model 10) (a:=16846848) (tail:=((model 10).alphabet).drop 2) g29 g30
private theorem g41 : Group (model 10) [17825792,17825792] 5 (((model 10).alphabet).drop 0) 2237233 :=
  closeGroup (model 10) [(1685304,39,48),(1087288,39,19),(1685304,39,48)] (by decide +kernel)
private theorem g27 : Group (model 10) [17825792] 6 (((model 10).alphabet).drop 0) 20063025 :=
  fork (model 10) (a:=17825792) (tail:=((model 10).alphabet).drop 1) g28 g41
private theorem g1 : Group (model 10) [] 7 (((model 10).alphabet).drop 0) 37888817 :=
  fork (model 10) (a:=17825792) (tail:=((model 10).alphabet).drop 1) g2 g27
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 10).alphabet) ((model 10).target)) : Good (model 10) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_10
