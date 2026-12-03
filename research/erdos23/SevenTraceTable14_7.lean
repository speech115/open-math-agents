import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_7
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g6 : Group (model 7) [] 7 (((model 7).alphabet).drop 5) 38027537 :=
  closeGroup (model 7) [(1722366,7,60),(1722352,7,61),(1722168,7,63),(1722352,7,61),(1721648,7,63),(1721904,7,63),(1721904,7,31),(1722168,7,63)] (by decide +kernel)
private theorem g7 : Group (model 7) [16846848] 6 (((model 7).alphabet).drop 4) 21180689 :=
  closeGroup (model 7) [(1722336,7,61),(1722352,7,61),(1722352,7,31),(1721760,7,63),(1722160,7,63),(1722160,7,31),(1722144,7,63),(1722160,7,63),(1722160,7,31),(1721376,7,63),(1721904,7,63),(1721904,7,31),(1722168,7,63),(1722168,7,47)] (by decide +kernel)
private theorem g5 : Group (model 7) [] 7 (((model 7).alphabet).drop 4) 38027537 :=
  fork (model 7) (a:=16846848) (tail:=((model 7).alphabet).drop 5) g6 g7
private theorem g10 : Group (model 7) [17825792] 6 (((model 7).alphabet).drop 5) 20201745 :=
  closeGroup (model 7) [(1722352,7,61),(1721648,7,63),(1721904,7,63),(1721904,7,31),(1721648,7,63),(1721904,7,63),(1721904,7,31)] (by decide +kernel)
private theorem g11 : Group (model 7) [17825792,16846848] 5 (((model 7).alphabet).drop 4) 3354897 :=
  closeGroup (model 7) [(1721392,7,63),(1983792,7,63),(1835312,7,31),(1983792,7,47),(1983536,7,63),(1983536,7,31),(1983536,7,63),(1983536,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g9 : Group (model 7) [17825792] 6 (((model 7).alphabet).drop 4) 20201745 :=
  fork (model 7) (a:=16846848) (tail:=((model 7).alphabet).drop 5) g10 g11
private theorem g12 : Group (model 7) [17825792,17825792] 5 (((model 7).alphabet).drop 3) 2375953 :=
  closeGroup (model 7) [(1722168,7,63)] (by decide +kernel)
private theorem g8 : Group (model 7) [17825792] 6 (((model 7).alphabet).drop 3) 20201745 :=
  fork (model 7) (a:=17825792) (tail:=((model 7).alphabet).drop 4) g9 g12
private theorem g4 : Group (model 7) [] 7 (((model 7).alphabet).drop 3) 38027537 :=
  fork (model 7) (a:=17825792) (tail:=((model 7).alphabet).drop 4) g5 g8
private theorem g17 : Group (model 7) [17829888] 6 (((model 7).alphabet).drop 6) 20197649 :=
  closeGroup (model 7) [(1722336,7,61),(1722352,7,61),(1722352,7,31),(1721760,7,63),(1722160,7,63),(1722160,7,31)] (by decide +kernel)
private theorem g18 : Group (model 7) [17829888,16842752] 5 (((model 7).alphabet).drop 5) 3354897 :=
  closeGroup (model 7) [(1721632,7,63),(1983776,7,63),(1836304,7,31),(1983776,7,47),(1983792,7,63),(1983792,7,31),(1984032,7,63),(1984032,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g16 : Group (model 7) [17829888] 6 (((model 7).alphabet).drop 5) 20197649 :=
  fork (model 7) (a:=16842752) (tail:=((model 7).alphabet).drop 6) g17 g18
private theorem g24 : Group (model 7) [17829888,16846848] 5 (((model 7).alphabet).drop 9) 3350801 :=
  closeGroup (model 7) [(1721376,7,63)] (by decide +kernel)
private theorem g26 : Group (model 7) [17829888,16846848,1118208] 4 (((model 7).alphabet).drop 9) 2232593 :=
  closeGroup (model 7) [(1983776,7,63),(1966352,7,31),(1983776,7,47),(1983536,7,63),(1983536,7,31),(2049056,7,63),(2049056,7,31)] (by decide +kernel)
private theorem g27 : Group (model 7) [17829888,16846848,1118208,1118208] 3 (((model 7).alphabet).drop 8) 1114385 :=
  closeGroup (model 7) [(1983792,7,63),(1983792,7,31),(1983792,7,47),(1983792,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g25 : Group (model 7) [17829888,16846848,1118208] 4 (((model 7).alphabet).drop 8) 2232593 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g26 g27
private theorem g23 : Group (model 7) [17829888,16846848] 5 (((model 7).alphabet).drop 8) 3350801 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g24 g25
private theorem g22 : Group (model 7) [17829888,16846848] 5 (((model 7).alphabet).drop 7) 3350801 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 3350801 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g23 L m
private theorem g21 : Group (model 7) [17829888,16846848] 5 (((model 7).alphabet).drop 6) 3350801 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 3350801 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g22 L m
private theorem g20 : Group (model 7) [17829888,16846848] 5 (((model 7).alphabet).drop 5) 3350801 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 7).alphabet).drop 6) 3350801 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g21 L m
private theorem g19 : Group (model 7) [17829888,16846848] 5 (((model 7).alphabet).drop 4) 3350801 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 7).alphabet).drop 5) 3350801 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g20 L m
private theorem g15 : Group (model 7) [17829888] 6 (((model 7).alphabet).drop 4) 20197649 :=
  fork (model 7) (a:=16846848) (tail:=((model 7).alphabet).drop 5) g16 g19
private theorem g28 : Group (model 7) [17829888,17825792] 5 (((model 7).alphabet).drop 3) 2371857 :=
  closeGroup (model 7) [(1722144,7,63),(1722160,7,63),(1722160,7,31)] (by decide +kernel)
private theorem g14 : Group (model 7) [17829888] 6 (((model 7).alphabet).drop 3) 20197649 :=
  fork (model 7) (a:=17825792) (tail:=((model 7).alphabet).drop 4) g15 g28
private theorem g29 : Group (model 7) [17829888,17829888] 5 (((model 7).alphabet).drop 2) 2367761 :=
  closeGroup (model 7) [(1721376,7,63),(1721904,7,63),(1721904,7,31),(1722168,7,63),(1722168,7,47)] (by decide +kernel)
private theorem g13 : Group (model 7) [17829888] 6 (((model 7).alphabet).drop 2) 20197649 :=
  fork (model 7) (a:=17829888) (tail:=((model 7).alphabet).drop 3) g14 g29
private theorem g3 : Group (model 7) [] 7 (((model 7).alphabet).drop 2) 38027537 :=
  fork (model 7) (a:=17829888) (tail:=((model 7).alphabet).drop 3) g4 g13
private theorem g36 : Group (model 7) [17891328] 6 (((model 7).alphabet).drop 7) 20136209 :=
  closeGroup (model 7) [(1722336,7,61),(1722352,7,61),(1722352,7,31)] (by decide +kernel)
private theorem g37 : Group (model 7) [17891328,16781312] 5 (((model 7).alphabet).drop 6) 3354897 :=
  closeGroup (model 7) [(1721504,7,63),(1983776,7,63),(1835808,7,31),(1983776,7,47),(1984032,7,63),(1984032,7,31),(1983792,7,63),(1983792,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g35 : Group (model 7) [17891328] 6 (((model 7).alphabet).drop 6) 20136209 :=
  fork (model 7) (a:=16781312) (tail:=((model 7).alphabet).drop 7) g36 g37
private theorem g38 : Group (model 7) [17891328,16842752] 5 (((model 7).alphabet).drop 5) 3293457 :=
  closeGroup (model 7) [(1721760,7,63),(1722160,7,63),(1722160,7,31)] (by decide +kernel)
private theorem g34 : Group (model 7) [17891328] 6 (((model 7).alphabet).drop 5) 20136209 :=
  fork (model 7) (a:=16842752) (tail:=((model 7).alphabet).drop 6) g35 g38
private theorem g44 : Group (model 7) [17891328,16846848] 5 (((model 7).alphabet).drop 9) 3289361 :=
  closeGroup (model 7) [(1721376,7,63)] (by decide +kernel)
private theorem g46 : Group (model 7) [17891328,16846848,1118208] 4 (((model 7).alphabet).drop 9) 2171153 :=
  closeGroup (model 7) [(1983776,7,63),(1900832,7,31),(1983776,7,47),(2049056,7,63),(2049056,7,31),(1786928,7,63),(1786928,7,31)] (by decide +kernel)
private theorem g47 : Group (model 7) [17891328,16846848,1118208,1118208] 3 (((model 7).alphabet).drop 8) 1052945 :=
  closeGroup (model 7) [(1983792,7,63),(1983792,7,31),(1983792,7,47),(1983792,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g45 : Group (model 7) [17891328,16846848,1118208] 4 (((model 7).alphabet).drop 8) 2171153 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g46 g47
private theorem g43 : Group (model 7) [17891328,16846848] 5 (((model 7).alphabet).drop 8) 3289361 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g44 g45
private theorem g42 : Group (model 7) [17891328,16846848] 5 (((model 7).alphabet).drop 7) 3289361 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 3289361 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g43 L m
private theorem g41 : Group (model 7) [17891328,16846848] 5 (((model 7).alphabet).drop 6) 3289361 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 3289361 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g42 L m
private theorem g40 : Group (model 7) [17891328,16846848] 5 (((model 7).alphabet).drop 5) 3289361 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 7).alphabet).drop 6) 3289361 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g41 L m
private theorem g39 : Group (model 7) [17891328,16846848] 5 (((model 7).alphabet).drop 4) 3289361 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 7).alphabet).drop 5) 3289361 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g40 L m
private theorem g33 : Group (model 7) [17891328] 6 (((model 7).alphabet).drop 4) 20136209 :=
  fork (model 7) (a:=16846848) (tail:=((model 7).alphabet).drop 5) g34 g39
private theorem g48 : Group (model 7) [17891328,17825792] 5 (((model 7).alphabet).drop 3) 2310417 :=
  closeGroup (model 7) [(1722144,7,63),(1722160,7,63),(1722160,7,31)] (by decide +kernel)
private theorem g32 : Group (model 7) [17891328] 6 (((model 7).alphabet).drop 3) 20136209 :=
  fork (model 7) (a:=17825792) (tail:=((model 7).alphabet).drop 4) g33 g48
private theorem g56 : Group (model 7) [17891328,17829888] 5 (((model 7).alphabet).drop 9) 2306321 :=
  closeGroup (model 7) [(1721376,7,63)] (by decide +kernel)
private theorem g58 : Group (model 7) [17891328,17829888,1118208] 4 (((model 7).alphabet).drop 9) 1188113 :=
  closeGroup (model 7) [(1819680,7,63),(1278496,7,31),(1819680,7,55),(1787424,7,63),(1787424,7,31),(1786928,7,63),(1786928,7,31)] (by decide +kernel)
private theorem g59 : Group (model 7) [17891328,17829888,1118208,1118208] 3 (((model 7).alphabet).drop 8) 69905 :=
  closeGroup (model 7) [(1983792,7,63),(1983792,7,31),(1983792,7,47),(1983792,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g57 : Group (model 7) [17891328,17829888,1118208] 4 (((model 7).alphabet).drop 8) 1188113 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g58 g59
private theorem g55 : Group (model 7) [17891328,17829888] 5 (((model 7).alphabet).drop 8) 2306321 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g56 g57
private theorem g54 : Group (model 7) [17891328,17829888] 5 (((model 7).alphabet).drop 7) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g55 L m
private theorem g53 : Group (model 7) [17891328,17829888] 5 (((model 7).alphabet).drop 6) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g54 L m
private theorem g52 : Group (model 7) [17891328,17829888] 5 (((model 7).alphabet).drop 5) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 7).alphabet).drop 6) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g53 L m
private theorem g51 : Group (model 7) [17891328,17829888] 5 (((model 7).alphabet).drop 4) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 7).alphabet).drop 5) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g52 L m
private theorem g50 : Group (model 7) [17891328,17829888] 5 (((model 7).alphabet).drop 3) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::((model 7).alphabet).drop 4) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g51 L m
private theorem g49 : Group (model 7) [17891328,17829888] 5 (((model 7).alphabet).drop 2) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (17829888::((model 7).alphabet).drop 3) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g50 L m
private theorem g31 : Group (model 7) [17891328] 6 (((model 7).alphabet).drop 2) 20136209 :=
  fork (model 7) (a:=17829888) (tail:=((model 7).alphabet).drop 3) g32 g49
private theorem g60 : Group (model 7) [17891328,17891328] 5 (((model 7).alphabet).drop 1) 2244881 :=
  closeGroup (model 7) [(1721376,7,63),(1721904,7,63),(1721904,7,31),(1722168,7,63),(1722168,7,47)] (by decide +kernel)
private theorem g30 : Group (model 7) [17891328] 6 (((model 7).alphabet).drop 1) 20136209 :=
  fork (model 7) (a:=17891328) (tail:=((model 7).alphabet).drop 2) g31 g60
private theorem g2 : Group (model 7) [] 7 (((model 7).alphabet).drop 1) 38027537 :=
  fork (model 7) (a:=17891328) (tail:=((model 7).alphabet).drop 2) g3 g30
private theorem g68 : Group (model 7) [17895424] 6 (((model 7).alphabet).drop 7) 20132113 :=
  closeGroup (model 7) [(1722336,7,61),(1984480,7,61),(1836992,7,31),(1984480,7,47),(1984480,7,61),(1984480,7,31),(1984480,7,61),(1984480,7,31),(2058224,7,31),(2058224,7,31),(2058224,7,31),(2058224,7,31)] (by decide +kernel)
private theorem g72 : Group (model 7) [17895424,16781312] 5 (((model 7).alphabet).drop 9) 3350801 :=
  closeGroup (model 7) [(1721568,7,63)] (by decide +kernel)
private theorem g74 : Group (model 7) [17895424,16781312,1118208] 4 (((model 7).alphabet).drop 9) 2232593 :=
  closeGroup (model 7) [(1983904,7,63),(1966976,7,31),(1983904,7,47),(1984160,7,63),(1984160,7,31),(2049440,7,63),(2049440,7,31)] (by decide +kernel)
private theorem g75 : Group (model 7) [17895424,16781312,1118208,1118208] 3 (((model 7).alphabet).drop 8) 1114385 :=
  closeGroup (model 7) [(1984288,7,63),(1984288,7,31),(1984288,7,47),(1984288,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31)] (by decide +kernel)
private theorem g73 : Group (model 7) [17895424,16781312,1118208] 4 (((model 7).alphabet).drop 8) 2232593 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g74 g75
private theorem g71 : Group (model 7) [17895424,16781312] 5 (((model 7).alphabet).drop 8) 3350801 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g72 g73
private theorem g70 : Group (model 7) [17895424,16781312] 5 (((model 7).alphabet).drop 7) 3350801 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 3350801 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g71 L m
private theorem g69 : Group (model 7) [17895424,16781312] 5 (((model 7).alphabet).drop 6) 3350801 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 3350801 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g70 L m
private theorem g67 : Group (model 7) [17895424] 6 (((model 7).alphabet).drop 6) 20132113 :=
  fork (model 7) (a:=16781312) (tail:=((model 7).alphabet).drop 7) g68 g69
private theorem g80 : Group (model 7) [17895424,16842752] 5 (((model 7).alphabet).drop 9) 3289361 :=
  closeGroup (model 7) [(1721760,7,63)] (by decide +kernel)
private theorem g82 : Group (model 7) [17895424,16842752,1118208] 4 (((model 7).alphabet).drop 9) 2171153 :=
  closeGroup (model 7) [(1983904,7,63),(1901952,7,31),(1983904,7,47),(2049440,7,63),(2049440,7,31),(1787680,7,63),(1787680,7,31)] (by decide +kernel)
private theorem g83 : Group (model 7) [17895424,16842752,1118208,1118208] 3 (((model 7).alphabet).drop 8) 1052945 :=
  closeGroup (model 7) [(1984288,7,63),(1984288,7,31),(1984288,7,47),(1984288,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31)] (by decide +kernel)
private theorem g81 : Group (model 7) [17895424,16842752,1118208] 4 (((model 7).alphabet).drop 8) 2171153 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g82 g83
private theorem g79 : Group (model 7) [17895424,16842752] 5 (((model 7).alphabet).drop 8) 3289361 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g80 g81
private theorem g78 : Group (model 7) [17895424,16842752] 5 (((model 7).alphabet).drop 7) 3289361 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 3289361 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g79 L m
private theorem g77 : Group (model 7) [17895424,16842752] 5 (((model 7).alphabet).drop 6) 3289361 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 3289361 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g78 L m
private theorem g76 : Group (model 7) [17895424,16842752] 5 (((model 7).alphabet).drop 5) 3289361 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 7).alphabet).drop 6) 3289361 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g77 L m
private theorem g66 : Group (model 7) [17895424] 6 (((model 7).alphabet).drop 5) 20132113 :=
  fork (model 7) (a:=16842752) (tail:=((model 7).alphabet).drop 6) g67 g76
private theorem g89 : Group (model 7) [17895424,16846848] 5 (((model 7).alphabet).drop 9) 3285265 :=
  closeGroup (model 7) [(1983776,7,63),(1917184,7,31),(1983776,7,47),(2049056,7,63),(2049056,7,31),(1795104,7,63),(1795104,7,31)] (by decide +kernel)
private theorem g92 : Group (model 7) [17895424,16846848,1118208] 4 (((model 7).alphabet).drop 10) 2167057 :=
  closeGroup (model 7) [(2049440,7,63),(2032000,7,31),(2049440,7,55),(2049312,7,63),(2049312,7,31),(2049312,7,47),(2049312,7,31)] (by decide +kernel)
private theorem g93 : Group (model 7) [17895424,16846848,1118208,1114112] 3 (((model 7).alphabet).drop 9) 1052945 :=
  closeGroup (model 7) [(2049312,7,63),(2049312,7,31),(2049312,7,47),(2049312,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g91 : Group (model 7) [17895424,16846848,1118208] 4 (((model 7).alphabet).drop 9) 2167057 :=
  fork (model 7) (a:=1114112) (tail:=((model 7).alphabet).drop 10) g92 g93
private theorem g94 : Group (model 7) [17895424,16846848,1118208,1118208] 3 (((model 7).alphabet).drop 8) 1048849 :=
  closeGroup (model 7) [(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31)] (by decide +kernel)
private theorem g90 : Group (model 7) [17895424,16846848,1118208] 4 (((model 7).alphabet).drop 8) 2167057 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g91 g94
private theorem g88 : Group (model 7) [17895424,16846848] 5 (((model 7).alphabet).drop 8) 3285265 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g89 g90
private theorem g87 : Group (model 7) [17895424,16846848] 5 (((model 7).alphabet).drop 7) 3285265 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 3285265 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g88 L m
private theorem g86 : Group (model 7) [17895424,16846848] 5 (((model 7).alphabet).drop 6) 3285265 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 3285265 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g87 L m
private theorem g85 : Group (model 7) [17895424,16846848] 5 (((model 7).alphabet).drop 5) 3285265 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 7).alphabet).drop 6) 3285265 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g86 L m
private theorem g84 : Group (model 7) [17895424,16846848] 5 (((model 7).alphabet).drop 4) 3285265 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 7).alphabet).drop 5) 3285265 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g85 L m
private theorem g65 : Group (model 7) [17895424] 6 (((model 7).alphabet).drop 4) 20132113 :=
  fork (model 7) (a:=16846848) (tail:=((model 7).alphabet).drop 5) g66 g84
private theorem g101 : Group (model 7) [17895424,17825792] 5 (((model 7).alphabet).drop 9) 2306321 :=
  closeGroup (model 7) [(1722144,7,63)] (by decide +kernel)
private theorem g103 : Group (model 7) [17895424,17825792,1118208] 4 (((model 7).alphabet).drop 9) 1188113 :=
  closeGroup (model 7) [(1820448,7,63),(1279744,7,31),(1820448,7,55),(1787680,7,63),(1787680,7,31),(1787680,7,63),(1787680,7,31)] (by decide +kernel)
private theorem g104 : Group (model 7) [17895424,17825792,1118208,1118208] 3 (((model 7).alphabet).drop 8) 69905 :=
  closeGroup (model 7) [(1984288,7,63),(1984288,7,31),(1984288,7,47),(1984288,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31)] (by decide +kernel)
private theorem g102 : Group (model 7) [17895424,17825792,1118208] 4 (((model 7).alphabet).drop 8) 1188113 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g103 g104
private theorem g100 : Group (model 7) [17895424,17825792] 5 (((model 7).alphabet).drop 8) 2306321 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g101 g102
private theorem g99 : Group (model 7) [17895424,17825792] 5 (((model 7).alphabet).drop 7) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g100 L m
private theorem g98 : Group (model 7) [17895424,17825792] 5 (((model 7).alphabet).drop 6) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g99 L m
private theorem g97 : Group (model 7) [17895424,17825792] 5 (((model 7).alphabet).drop 5) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 7).alphabet).drop 6) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g98 L m
private theorem g96 : Group (model 7) [17895424,17825792] 5 (((model 7).alphabet).drop 4) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 7).alphabet).drop 5) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g97 L m
private theorem g95 : Group (model 7) [17895424,17825792] 5 (((model 7).alphabet).drop 3) 2306321 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::((model 7).alphabet).drop 4) 2306321 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g96 L m
private theorem g64 : Group (model 7) [17895424] 6 (((model 7).alphabet).drop 3) 20132113 :=
  fork (model 7) (a:=17825792) (tail:=((model 7).alphabet).drop 4) g65 g95
private theorem g112 : Group (model 7) [17895424,17829888] 5 (((model 7).alphabet).drop 9) 2302225 :=
  closeGroup (model 7) [(1819680,7,63),(1294848,7,31),(1819680,7,55),(1787424,7,63),(1787424,7,31),(1795104,7,63),(1795104,7,31)] (by decide +kernel)
private theorem g115 : Group (model 7) [17895424,17829888,1118208] 4 (((model 7).alphabet).drop 10) 1184017 :=
  closeGroup (model 7) [(1820192,7,63),(1820192,7,31),(1803008,7,47),(1820192,7,55),(1820192,7,31),(1820448,7,63),(1820448,7,47)] (by decide +kernel)
private theorem g116 : Group (model 7) [17895424,17829888,1118208,1114112] 3 (((model 7).alphabet).drop 9) 69905 :=
  closeGroup (model 7) [(2049312,7,63),(2049312,7,31),(2049312,7,47),(2049312,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g114 : Group (model 7) [17895424,17829888,1118208] 4 (((model 7).alphabet).drop 9) 1184017 :=
  fork (model 7) (a:=1114112) (tail:=((model 7).alphabet).drop 10) g115 g116
private theorem g117 : Group (model 7) [17895424,17829888,1118208,1118208] 3 (((model 7).alphabet).drop 8) 65809 :=
  closeGroup (model 7) [(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31)] (by decide +kernel)
private theorem g113 : Group (model 7) [17895424,17829888,1118208] 4 (((model 7).alphabet).drop 8) 1184017 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g114 g117
private theorem g111 : Group (model 7) [17895424,17829888] 5 (((model 7).alphabet).drop 8) 2302225 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g112 g113
private theorem g110 : Group (model 7) [17895424,17829888] 5 (((model 7).alphabet).drop 7) 2302225 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 2302225 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g111 L m
private theorem g109 : Group (model 7) [17895424,17829888] 5 (((model 7).alphabet).drop 6) 2302225 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 2302225 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g110 L m
private theorem g108 : Group (model 7) [17895424,17829888] 5 (((model 7).alphabet).drop 5) 2302225 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 7).alphabet).drop 6) 2302225 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g109 L m
private theorem g107 : Group (model 7) [17895424,17829888] 5 (((model 7).alphabet).drop 4) 2302225 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 7).alphabet).drop 5) 2302225 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g108 L m
private theorem g106 : Group (model 7) [17895424,17829888] 5 (((model 7).alphabet).drop 3) 2302225 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::((model 7).alphabet).drop 4) 2302225 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g107 L m
private theorem g105 : Group (model 7) [17895424,17829888] 5 (((model 7).alphabet).drop 2) 2302225 := by
  intro L m; change L∈TraceBags15.bags 5 (17829888::((model 7).alphabet).drop 3) 2302225 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g106 L m
private theorem g63 : Group (model 7) [17895424] 6 (((model 7).alphabet).drop 2) 20132113 :=
  fork (model 7) (a:=17829888) (tail:=((model 7).alphabet).drop 3) g64 g105
private theorem g126 : Group (model 7) [17895424,17891328] 5 (((model 7).alphabet).drop 9) 2240785 :=
  closeGroup (model 7) [(1819680,7,63),(1287168,7,31),(1819680,7,55),(1795104,7,63),(1795104,7,31),(1730080,7,63),(1730080,7,31)] (by decide +kernel)
private theorem g129 : Group (model 7) [17895424,17891328,1118208] 4 (((model 7).alphabet).drop 10) 1122577 :=
  closeGroup (model 7) [(1820192,7,63),(1820192,7,31),(1017344,7,31),(1820192,7,55),(1820192,7,31),(2016800,7,63),(2016800,7,31),(2016800,7,47),(2016800,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g130 : Group (model 7) [17895424,17891328,1118208,1114112] 3 (((model 7).alphabet).drop 9) 8465 :=
  closeGroup (model 7) [(1820448,7,63),(1820448,7,47)] (by decide +kernel)
private theorem g128 : Group (model 7) [17895424,17891328,1118208] 4 (((model 7).alphabet).drop 9) 1122577 :=
  fork (model 7) (a:=1114112) (tail:=((model 7).alphabet).drop 10) g129 g130
private theorem g131 : Group (model 7) [17895424,17891328,1118208,1118208] 3 (((model 7).alphabet).drop 8) 4369 :=
  closeGroup (model 7) [(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31),(2058032,7,31)] (by decide +kernel)
private theorem g127 : Group (model 7) [17895424,17891328,1118208] 4 (((model 7).alphabet).drop 8) 1122577 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g128 g131
private theorem g125 : Group (model 7) [17895424,17891328] 5 (((model 7).alphabet).drop 8) 2240785 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g126 g127
private theorem g124 : Group (model 7) [17895424,17891328] 5 (((model 7).alphabet).drop 7) 2240785 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 2240785 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g125 L m
private theorem g123 : Group (model 7) [17895424,17891328] 5 (((model 7).alphabet).drop 6) 2240785 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 2240785 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g124 L m
private theorem g122 : Group (model 7) [17895424,17891328] 5 (((model 7).alphabet).drop 5) 2240785 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 7).alphabet).drop 6) 2240785 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g123 L m
private theorem g121 : Group (model 7) [17895424,17891328] 5 (((model 7).alphabet).drop 4) 2240785 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 7).alphabet).drop 5) 2240785 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g122 L m
private theorem g120 : Group (model 7) [17895424,17891328] 5 (((model 7).alphabet).drop 3) 2240785 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::((model 7).alphabet).drop 4) 2240785 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g121 L m
private theorem g119 : Group (model 7) [17895424,17891328] 5 (((model 7).alphabet).drop 2) 2240785 := by
  intro L m; change L∈TraceBags15.bags 5 (17829888::((model 7).alphabet).drop 3) 2240785 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g120 L m
private theorem g118 : Group (model 7) [17895424,17891328] 5 (((model 7).alphabet).drop 1) 2240785 := by
  intro L m; change L∈TraceBags15.bags 5 (17891328::((model 7).alphabet).drop 2) 2240785 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g119 L m
private theorem g62 : Group (model 7) [17895424] 6 (((model 7).alphabet).drop 1) 20132113 :=
  fork (model 7) (a:=17891328) (tail:=((model 7).alphabet).drop 2) g63 g118
private theorem g142 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 10) 2236689 :=
  closeGroup (model 7) [(1831968,7,63),(1306624,7,31),(1831968,7,59),(1827872,7,63),(1827872,7,31),(1814528,7,47),(1827872,7,55),(1827872,7,31),(1831968,7,63),(1831968,7,47)] (by decide +kernel)
private theorem g144 : Group (model 7) [17895424,17895424,1114112] 4 (((model 7).alphabet).drop 10) 1122577 :=
  closeGroup (model 7) [(1827872,7,63),(1827872,7,31),(1040384,7,31),(1827872,7,55),(1827872,7,31),(2024480,7,63),(2024480,7,31),(2024480,7,47),(2024480,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31),(2057776,7,31)] (by decide +kernel)
private theorem g145 : Group (model 7) [17895424,17895424,1114112,1114112] 3 (((model 7).alphabet).drop 9) 8465 :=
  closeGroup (model 7) [(1831968,7,63),(1831968,7,47)] (by decide +kernel)
private theorem g143 : Group (model 7) [17895424,17895424,1114112] 4 (((model 7).alphabet).drop 9) 1122577 :=
  fork (model 7) (a:=1114112) (tail:=((model 7).alphabet).drop 10) g144 g145
private theorem g141 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 9) 2236689 :=
  fork (model 7) (a:=1114112) (tail:=((model 7).alphabet).drop 10) g142 g143
private theorem g149 : Group (model 7) [17895424,17895424,1118208] 4 (((model 7).alphabet).drop 11) 1118481 :=
  closeGroup (model 7) [(2081824,7,63),(2081824,7,31),(2081824,7,47),(2081824,7,31),(2090544,7,31),(2090544,7,31),(2090544,7,31),(2090544,7,31),(2081824,7,55),(2081824,7,31),(2081824,7,47),(2081824,7,31),(2090544,7,31),(2090544,7,31)] (by decide +kernel)
private theorem g150 : Group (model 7) [17895424,17895424,1118208,1052672] 3 (((model 7).alphabet).drop 10) 65809 :=
  closeGroup (model 7) [(2090544,7,31),(2090544,7,31),(2090544,7,31),(2090544,7,31),(2090544,7,31),(2090544,7,31)] (by decide +kernel)
private theorem g148 : Group (model 7) [17895424,17895424,1118208] 4 (((model 7).alphabet).drop 10) 1118481 :=
  fork (model 7) (a:=1052672) (tail:=((model 7).alphabet).drop 11) g149 g150
private theorem g151 : Group (model 7) [17895424,17895424,1118208,1114112] 3 (((model 7).alphabet).drop 9) 4369 :=
  closeGroup (model 7) [(2090544,7,31),(2090544,7,31),(2090544,7,31),(2090544,7,31),(2090544,7,31),(2090544,7,31)] (by decide +kernel)
private theorem g147 : Group (model 7) [17895424,17895424,1118208] 4 (((model 7).alphabet).drop 9) 1118481 :=
  fork (model 7) (a:=1114112) (tail:=((model 7).alphabet).drop 10) g148 g151
private theorem g152 : Group (model 7) [17895424,17895424,1118208,1118208] 3 (((model 7).alphabet).drop 8) 273 :=
  closeGroup (model 7) [(2094904,7,15),(2094904,7,15),(2094904,7,15),(2094904,7,15),(2094904,7,15)] (by decide +kernel)
private theorem g146 : Group (model 7) [17895424,17895424,1118208] 4 (((model 7).alphabet).drop 8) 1118481 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g147 g152
private theorem g140 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 8) 2236689 :=
  fork (model 7) (a:=1118208) (tail:=((model 7).alphabet).drop 9) g141 g146
private theorem g139 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 7) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 7).alphabet).drop 8) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g140 L m
private theorem g138 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 6) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 7).alphabet).drop 7) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g139 L m
private theorem g137 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 5) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 7).alphabet).drop 6) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g138 L m
private theorem g136 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 4) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 7).alphabet).drop 5) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g137 L m
private theorem g135 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 3) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::((model 7).alphabet).drop 4) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g136 L m
private theorem g134 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 2) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (17829888::((model 7).alphabet).drop 3) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g135 L m
private theorem g133 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 1) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (17891328::((model 7).alphabet).drop 2) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g134 L m
private theorem g132 : Group (model 7) [17895424,17895424] 5 (((model 7).alphabet).drop 0) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (17895424::((model 7).alphabet).drop 1) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g133 L m
private theorem g61 : Group (model 7) [17895424] 6 (((model 7).alphabet).drop 0) 20132113 :=
  fork (model 7) (a:=17895424) (tail:=((model 7).alphabet).drop 1) g62 g132
private theorem g1 : Group (model 7) [] 7 (((model 7).alphabet).drop 0) 38027537 :=
  fork (model 7) (a:=17895424) (tail:=((model 7).alphabet).drop 1) g2 g61
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 7).alphabet) ((model 7).target)) : Good (model 7) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_7
