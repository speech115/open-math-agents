import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_12
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group (model 12) [] 7 (((model 12).alphabet).drop 4) 33833777 :=
  closeGroup (model 12) [(2046,30,3),(1050622,30,3),(1574910,30,3),(657406,30,3),(1574910,30,3),(1574910,30,3),(1574910,30,3),(1722366,97,60),(1722366,97,60)] (by decide +kernel)
private theorem g8 : Group (model 12) [16781312] 6 (((model 12).alphabet).drop 5) 17052465 :=
  closeGroup (model 12) [] (by decide +kernel)
private theorem g13 : Group (model 12) [16781312,16777216] 5 (((model 12).alphabet).drop 8) 275249 :=
  closeGroup (model 12) [(526320,30,3),(2032,30,3),(657392,30,3),(2032,30,3),(149488,30,3)] (by decide +kernel)
private theorem g15 : Group (model 12) [16781312,16777216,69904] 4 (((model 12).alphabet).drop 8) 205345 :=
  closeGroup (model 12) [(657392,30,3),(526320,30,3),(657392,30,3),(657392,30,3),(526320,30,3),(657392,30,3),(1050608,30,3),(1574896,30,3),(1181680,30,3),(1722352,97,60),(657392,30,3)] (by decide +kernel)
private theorem g16 : Group (model 12) [16781312,16777216,69904,69904] 3 (((model 12).alphabet).drop 7) 135441 :=
  closeGroup (model 12) [(1574896,30,3),(1574896,30,3),(1574896,30,3),(1722352,97,60),(1574896,30,3),(1722352,97,60),(1574896,30,3),(1722352,97,60),(1722352,97,60)] (by decide +kernel)
private theorem g14 : Group (model 12) [16781312,16777216,69904] 4 (((model 12).alphabet).drop 7) 205345 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g15 g16
private theorem g12 : Group (model 12) [16781312,16777216] 5 (((model 12).alphabet).drop 7) 275249 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g13 g14
private theorem g11 : Group (model 12) [16781312,16777216] 5 (((model 12).alphabet).drop 6) 275249 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::((model 12).alphabet).drop 7) 275249 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g12 L m
private theorem g10 : Group (model 12) [16781312,16777216] 5 (((model 12).alphabet).drop 5) 275249 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::((model 12).alphabet).drop 6) 275249 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g11 L m
private theorem g9 : Group (model 12) [16781312,16777216] 5 (((model 12).alphabet).drop 4) 275249 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 12).alphabet).drop 5) 275249 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g10 L m
private theorem g7 : Group (model 12) [16781312] 6 (((model 12).alphabet).drop 4) 17052465 :=
  fork (model 12) (a:=16777216) (tail:=((model 12).alphabet).drop 5) g8 g9
private theorem g22 : Group (model 12) [16781312,16781312] 5 (((model 12).alphabet).drop 8) 271153 :=
  closeGroup (model 12) [(149304,7,15),(132920,23,11),(149304,23,11),(1848,23,3),(149304,23,3),(132920,23,11),(149304,23,11),(1848,23,3),(1050424,23,3),(1181496,23,3),(1066808,23,3),(1722168,97,60),(1848,23,3),(149304,23,3)] (by decide +kernel)
private theorem g25 : Group (model 12) [16781312,16781312,69904] 4 (((model 12).alphabet).drop 9) 201249 :=
  closeGroup (model 12) [(132920,23,11),(1181496,23,11),(1181496,23,11),(1181496,23,11),(1722168,97,60),(1050424,23,3),(1181496,23,3),(1574712,23,3),(1181496,23,3),(1722168,97,60)] (by decide +kernel)
private theorem g26 : Group (model 12) [16781312,16781312,69904,69888] 3 (((model 12).alphabet).drop 8) 131361 :=
  closeGroup (model 12) [(1050424,23,3),(1574712,23,3),(657208,23,3),(1181496,23,3),(1722168,97,60)] (by decide +kernel)
private theorem g24 : Group (model 12) [16781312,16781312,69904] 4 (((model 12).alphabet).drop 8) 201249 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g25 g26
private theorem g27 : Group (model 12) [16781312,16781312,69904,69904] 3 (((model 12).alphabet).drop 7) 131345 :=
  closeGroup (model 12) [(1574712,23,3),(1574712,23,3),(1574712,23,3),(1722168,97,60),(1722168,97,60)] (by decide +kernel)
private theorem g23 : Group (model 12) [16781312,16781312,69904] 4 (((model 12).alphabet).drop 7) 201249 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g24 g27
private theorem g21 : Group (model 12) [16781312,16781312] 5 (((model 12).alphabet).drop 7) 271153 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g22 g23
private theorem g20 : Group (model 12) [16781312,16781312] 5 (((model 12).alphabet).drop 6) 271153 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::((model 12).alphabet).drop 7) 271153 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g21 L m
private theorem g19 : Group (model 12) [16781312,16781312] 5 (((model 12).alphabet).drop 5) 271153 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::((model 12).alphabet).drop 6) 271153 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g20 L m
private theorem g18 : Group (model 12) [16781312,16781312] 5 (((model 12).alphabet).drop 4) 271153 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 12).alphabet).drop 5) 271153 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g19 L m
private theorem g17 : Group (model 12) [16781312,16781312] 5 (((model 12).alphabet).drop 3) 271153 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 12).alphabet).drop 4) 271153 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g18 L m
private theorem g6 : Group (model 12) [16781312] 6 (((model 12).alphabet).drop 3) 17052465 :=
  fork (model 12) (a:=16781312) (tail:=((model 12).alphabet).drop 4) g7 g17
private theorem g4 : Group (model 12) [] 7 (((model 12).alphabet).drop 3) 33833777 :=
  fork (model 12) (a:=16781312) (tail:=((model 12).alphabet).drop 4) g5 g6
private theorem g31 : Group (model 12) [16842752] 6 (((model 12).alphabet).drop 5) 16991025 :=
  closeGroup (model 12) [] (by decide +kernel)
private theorem g36 : Group (model 12) [16842752,16777216] 5 (((model 12).alphabet).drop 8) 213809 :=
  closeGroup (model 12) [(526320,30,3),(2032,30,3),(657392,30,3),(2032,30,3),(149488,30,3)] (by decide +kernel)
private theorem g38 : Group (model 12) [16842752,16777216,69904] 4 (((model 12).alphabet).drop 8) 143905 :=
  closeGroup (model 12) [(657392,30,3),(526320,30,3),(657392,30,3),(657392,30,3),(526320,30,3),(657392,30,3),(1050608,30,3),(1574896,30,3),(1181680,30,3),(1722352,97,60),(657392,30,3)] (by decide +kernel)
private theorem g39 : Group (model 12) [16842752,16777216,69904,69904] 3 (((model 12).alphabet).drop 7) 74001 :=
  closeGroup (model 12) [(1574896,30,3),(1574896,30,3),(1574896,30,3),(1722352,97,60),(1574896,30,3),(1722352,97,60),(1574896,30,3),(1722352,97,60),(1722352,97,60)] (by decide +kernel)
private theorem g37 : Group (model 12) [16842752,16777216,69904] 4 (((model 12).alphabet).drop 7) 143905 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g38 g39
private theorem g35 : Group (model 12) [16842752,16777216] 5 (((model 12).alphabet).drop 7) 213809 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g36 g37
private theorem g34 : Group (model 12) [16842752,16777216] 5 (((model 12).alphabet).drop 6) 213809 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::((model 12).alphabet).drop 7) 213809 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g35 L m
private theorem g33 : Group (model 12) [16842752,16777216] 5 (((model 12).alphabet).drop 5) 213809 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::((model 12).alphabet).drop 6) 213809 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g34 L m
private theorem g32 : Group (model 12) [16842752,16777216] 5 (((model 12).alphabet).drop 4) 213809 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 12).alphabet).drop 5) 213809 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g33 L m
private theorem g30 : Group (model 12) [16842752] 6 (((model 12).alphabet).drop 4) 16991025 :=
  fork (model 12) (a:=16777216) (tail:=((model 12).alphabet).drop 5) g31 g32
private theorem g46 : Group (model 12) [16842752,16781312] 5 (((model 12).alphabet).drop 9) 209713 :=
  closeGroup (model 12) [(148784,7,15),(132400,30,3),(132400,30,3),(148784,7,15),(1328,30,3),(148784,30,3),(148784,30,3)] (by decide +kernel)
private theorem g49 : Group (model 12) [16842752,16781312,69888] 4 (((model 12).alphabet).drop 10) 139825 :=
  closeGroup (model 12) [(132400,30,3),(132400,30,3),(148784,7,15)] (by decide +kernel)
private theorem g50 : Group (model 12) [16842752,16781312,69888,69648] 3 (((model 12).alphabet).drop 9) 70177 :=
  closeGroup (model 12) [(787760,30,3),(263472,30,3),(656688,30,3),(263472,30,3),(542000,30,3),(1312048,30,3),(1180976,30,3),(1066288,30,3),(1721648,97,60),(788016,7,31),(656944,7,31),(656944,7,31)] (by decide +kernel)
private theorem g48 : Group (model 12) [16842752,16781312,69888] 4 (((model 12).alphabet).drop 9) 139825 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g49 g50
private theorem g51 : Group (model 12) [16842752,16781312,69888,69888] 3 (((model 12).alphabet).drop 8) 69937 :=
  closeGroup (model 12) [(1328,30,3),(148784,30,3),(148784,30,3),(149040,7,31),(149040,7,31)] (by decide +kernel)
private theorem g47 : Group (model 12) [16842752,16781312,69888] 4 (((model 12).alphabet).drop 8) 139825 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g48 g51
private theorem g45 : Group (model 12) [16842752,16781312] 5 (((model 12).alphabet).drop 8) 209713 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g46 g47
private theorem g55 : Group (model 12) [16842752,16781312,69904] 4 (((model 12).alphabet).drop 10) 139809 :=
  closeGroup (model 12) [(918832,7,27),(394544,30,3),(656688,30,3),(394544,30,3),(656688,30,3),(1443120,7,43),(1180976,30,3),(1180976,30,3),(1721648,97,60),(984624,7,27)] (by decide +kernel)
private theorem g56 : Group (model 12) [16842752,16781312,69904,69648] 3 (((model 12).alphabet).drop 9) 70161 :=
  closeGroup (model 12) [(787760,30,3),(918832,30,3),(918832,30,3),(1312048,30,3),(1443120,30,3),(1574192,30,3),(1721648,97,60),(1443120,30,3),(1721648,97,60),(919088,7,27),(919088,7,27),(984624,37,31)] (by decide +kernel)
private theorem g54 : Group (model 12) [16842752,16781312,69904] 4 (((model 12).alphabet).drop 9) 139809 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g55 g56
private theorem g59 : Group (model 12) [16842752,16781312,69904,69888] 3 (((model 12).alphabet).drop 10) 69921 :=
  closeGroup (model 12) [(787760,30,3),(918832,30,3),(1312048,30,3),(1574192,30,3),(1443120,30,3),(1721648,97,60),(918832,30,3),(1443120,30,3),(1721648,97,60),(919088,7,27),(919088,7,27)] (by decide +kernel)
private theorem g60 : Group (model 12) [16842752,16781312,69904,69888,69648] 2 (((model 12).alphabet).drop 9) 273 :=
  closeGroup (model 12) [(1443376,30,3),(1443376,30,3),(1721904,97,60),(1721904,96,60)] (by decide +kernel)
private theorem g58 : Group (model 12) [16842752,16781312,69904,69888] 3 (((model 12).alphabet).drop 9) 69921 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g59 g60
private theorem g61 : Group (model 12) [16842752,16781312,69904,69888,69888] 2 (((model 12).alphabet).drop 8) 33 :=
  closeGroup (model 12) [(984624,35,31)] (by decide +kernel)
private theorem g57 : Group (model 12) [16842752,16781312,69904,69888] 3 (((model 12).alphabet).drop 8) 69921 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g58 g61
private theorem g53 : Group (model 12) [16842752,16781312,69904] 4 (((model 12).alphabet).drop 8) 139809 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g54 g57
private theorem g65 : Group (model 12) [16842752,16781312,69904,69904] 3 (((model 12).alphabet).drop 10) 69905 :=
  closeGroup (model 12) [(1836336,30,3),(1836336,30,3),(1836336,30,3),(1983792,97,60),(1836336,30,3),(1983792,97,60),(1836336,30,3),(1983792,97,60),(1983792,97,60),(1836592,30,3),(1836592,30,3),(1984048,97,60),(1984048,96,60)] (by decide +kernel)
private theorem g66 : Group (model 12) [16842752,16781312,69904,69904,69648] 2 (((model 12).alphabet).drop 9) 257 :=
  closeGroup (model 12) [(1984048,97,60),(1984048,33,31)] (by decide +kernel)
private theorem g64 : Group (model 12) [16842752,16781312,69904,69904] 3 (((model 12).alphabet).drop 9) 69905 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g65 g66
private theorem g67 : Group (model 12) [16842752,16781312,69904,69904,69888] 2 (((model 12).alphabet).drop 8) 17 :=
  closeGroup (model 12) [(1984048,97,60),(1984048,33,31)] (by decide +kernel)
private theorem g63 : Group (model 12) [16842752,16781312,69904,69904] 3 (((model 12).alphabet).drop 8) 69905 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g64 g67
private theorem g68 : Group (model 12) [16842752,16781312,69904,69904,69904] 2 (((model 12).alphabet).drop 7) 1 :=
  closeGroup (model 12) [(2057776,33,31)] (by decide +kernel)
private theorem g62 : Group (model 12) [16842752,16781312,69904,69904] 3 (((model 12).alphabet).drop 7) 69905 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g63 g68
private theorem g52 : Group (model 12) [16842752,16781312,69904] 4 (((model 12).alphabet).drop 7) 139809 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g53 g62
private theorem g44 : Group (model 12) [16842752,16781312] 5 (((model 12).alphabet).drop 7) 209713 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g45 g52
private theorem g43 : Group (model 12) [16842752,16781312] 5 (((model 12).alphabet).drop 6) 209713 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::((model 12).alphabet).drop 7) 209713 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g44 L m
private theorem g42 : Group (model 12) [16842752,16781312] 5 (((model 12).alphabet).drop 5) 209713 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::((model 12).alphabet).drop 6) 209713 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g43 L m
private theorem g41 : Group (model 12) [16842752,16781312] 5 (((model 12).alphabet).drop 4) 209713 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 12).alphabet).drop 5) 209713 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g42 L m
private theorem g40 : Group (model 12) [16842752,16781312] 5 (((model 12).alphabet).drop 3) 209713 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 12).alphabet).drop 4) 209713 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g41 L m
private theorem g29 : Group (model 12) [16842752] 6 (((model 12).alphabet).drop 3) 16991025 :=
  fork (model 12) (a:=16781312) (tail:=((model 12).alphabet).drop 4) g30 g40
private theorem g75 : Group (model 12) [16842752,16842752] 5 (((model 12).alphabet).drop 8) 148273 :=
  closeGroup (model 12) [(149304,7,15),(132920,15,11),(149304,15,11),(1848,15,3),(149304,15,3),(132920,15,11),(149304,15,11),(1848,15,3),(1050424,15,3),(1181496,15,3),(1066808,15,3),(1722168,97,60),(1848,15,3),(149304,15,3)] (by decide +kernel)
private theorem g78 : Group (model 12) [16842752,16842752,69904] 4 (((model 12).alphabet).drop 9) 78369 :=
  closeGroup (model 12) [(132920,15,11),(1181496,15,11),(1181496,15,11),(1181496,15,11),(1722168,97,60),(1050424,15,3),(1181496,15,3),(1574712,15,3),(1181496,15,3),(1722168,97,60)] (by decide +kernel)
private theorem g79 : Group (model 12) [16842752,16842752,69904,69888] 3 (((model 12).alphabet).drop 8) 8481 :=
  closeGroup (model 12) [(1050424,15,3),(1574712,15,3),(657208,15,3),(1181496,15,3),(1722168,97,60)] (by decide +kernel)
private theorem g77 : Group (model 12) [16842752,16842752,69904] 4 (((model 12).alphabet).drop 8) 78369 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g78 g79
private theorem g80 : Group (model 12) [16842752,16842752,69904,69904] 3 (((model 12).alphabet).drop 7) 8465 :=
  closeGroup (model 12) [(1574712,15,3),(1574712,15,3),(1574712,15,3),(1722168,97,60),(1722168,97,60)] (by decide +kernel)
private theorem g76 : Group (model 12) [16842752,16842752,69904] 4 (((model 12).alphabet).drop 7) 78369 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g77 g80
private theorem g74 : Group (model 12) [16842752,16842752] 5 (((model 12).alphabet).drop 7) 148273 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g75 g76
private theorem g73 : Group (model 12) [16842752,16842752] 5 (((model 12).alphabet).drop 6) 148273 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::((model 12).alphabet).drop 7) 148273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g74 L m
private theorem g72 : Group (model 12) [16842752,16842752] 5 (((model 12).alphabet).drop 5) 148273 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::((model 12).alphabet).drop 6) 148273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g73 L m
private theorem g71 : Group (model 12) [16842752,16842752] 5 (((model 12).alphabet).drop 4) 148273 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 12).alphabet).drop 5) 148273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g72 L m
private theorem g70 : Group (model 12) [16842752,16842752] 5 (((model 12).alphabet).drop 3) 148273 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 12).alphabet).drop 4) 148273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g71 L m
private theorem g69 : Group (model 12) [16842752,16842752] 5 (((model 12).alphabet).drop 2) 148273 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 12).alphabet).drop 3) 148273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g70 L m
private theorem g28 : Group (model 12) [16842752] 6 (((model 12).alphabet).drop 2) 16991025 :=
  fork (model 12) (a:=16842752) (tail:=((model 12).alphabet).drop 3) g29 g69
private theorem g3 : Group (model 12) [] 7 (((model 12).alphabet).drop 2) 33833777 :=
  fork (model 12) (a:=16842752) (tail:=((model 12).alphabet).drop 3) g4 g28
private theorem g85 : Group (model 12) [16846848] 6 (((model 12).alphabet).drop 5) 16986929 :=
  closeGroup (model 12) [] (by decide +kernel)
private theorem g91 : Group (model 12) [16846848,16777216] 5 (((model 12).alphabet).drop 9) 209713 :=
  closeGroup (model 12) [(149472,7,15),(133088,30,2),(133088,30,2),(149472,97,61),(2016,30,2),(149472,97,61),(149472,97,61)] (by decide +kernel)
private theorem g94 : Group (model 12) [16846848,16777216,69888] 4 (((model 12).alphabet).drop 10) 139825 :=
  closeGroup (model 12) [(133088,30,2),(133088,30,2),(149472,97,61)] (by decide +kernel)
private theorem g95 : Group (model 12) [16846848,16777216,69888,69648] 3 (((model 12).alphabet).drop 9) 70177 :=
  closeGroup (model 12) [(788448,30,2),(264160,30,2),(657376,97,61),(264160,30,2),(542688,97,61),(1312736,30,2),(1181664,97,61),(1066976,97,61),(1722336,97,61),(788464,30,3),(657392,97,61),(657392,30,3)] (by decide +kernel)
private theorem g93 : Group (model 12) [16846848,16777216,69888] 4 (((model 12).alphabet).drop 9) 139825 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g94 g95
private theorem g96 : Group (model 12) [16846848,16777216,69888,69888] 3 (((model 12).alphabet).drop 8) 69937 :=
  closeGroup (model 12) [(2016,30,2),(149472,97,61),(149472,97,61),(149488,97,61),(149488,30,3)] (by decide +kernel)
private theorem g92 : Group (model 12) [16846848,16777216,69888] 4 (((model 12).alphabet).drop 8) 139825 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g93 g96
private theorem g90 : Group (model 12) [16846848,16777216] 5 (((model 12).alphabet).drop 8) 209713 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g91 g92
private theorem g100 : Group (model 12) [16846848,16777216,69904] 4 (((model 12).alphabet).drop 10) 139809 :=
  closeGroup (model 12) [(919520,30,2),(395232,30,2),(657376,97,61),(395232,30,2),(657376,97,61),(1443808,30,2),(1181664,97,61),(1181664,97,61),(1722336,97,61),(985072,7,27)] (by decide +kernel)
private theorem g101 : Group (model 12) [16846848,16777216,69904,69648] 3 (((model 12).alphabet).drop 9) 70161 :=
  closeGroup (model 12) [(788448,30,2),(919520,97,61),(919520,97,61),(1312736,30,2),(1443808,97,61),(1574880,97,61),(1722336,97,61),(1443808,97,61),(1722336,97,61),(919536,97,61),(919536,30,3),(985072,30,34)] (by decide +kernel)
private theorem g99 : Group (model 12) [16846848,16777216,69904] 4 (((model 12).alphabet).drop 9) 139809 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g100 g101
private theorem g104 : Group (model 12) [16846848,16777216,69904,69888] 3 (((model 12).alphabet).drop 10) 69921 :=
  closeGroup (model 12) [(788448,30,2),(919520,97,61),(1312736,30,2),(1574880,97,61),(1443808,97,61),(1722336,97,61),(919520,97,61),(1443808,97,61),(1722336,97,61),(919536,97,61),(919536,30,3)] (by decide +kernel)
private theorem g105 : Group (model 12) [16846848,16777216,69904,69888,69648] 2 (((model 12).alphabet).drop 9) 273 :=
  closeGroup (model 12) [(1443824,97,61),(1443824,30,34),(1722352,97,61),(1722352,96,61)] (by decide +kernel)
private theorem g103 : Group (model 12) [16846848,16777216,69904,69888] 3 (((model 12).alphabet).drop 9) 69921 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g104 g105
private theorem g106 : Group (model 12) [16846848,16777216,69904,69888,69888] 2 (((model 12).alphabet).drop 8) 33 :=
  closeGroup (model 12) [(985072,30,34)] (by decide +kernel)
private theorem g102 : Group (model 12) [16846848,16777216,69904,69888] 3 (((model 12).alphabet).drop 8) 69921 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g103 g106
private theorem g98 : Group (model 12) [16846848,16777216,69904] 4 (((model 12).alphabet).drop 8) 139809 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g99 g102
private theorem g110 : Group (model 12) [16846848,16777216,69904,69904] 3 (((model 12).alphabet).drop 10) 69905 :=
  closeGroup (model 12) [(1837024,30,2),(1837024,97,61),(1837024,97,61),(1984480,97,61),(1837024,97,61),(1984480,97,61),(1837024,97,61),(1984480,97,61),(1984480,97,61),(1837040,97,61),(1837040,30,34),(1984496,97,61),(1984496,96,61)] (by decide +kernel)
private theorem g111 : Group (model 12) [16846848,16777216,69904,69904,69648] 2 (((model 12).alphabet).drop 9) 257 :=
  closeGroup (model 12) [(1984496,97,61),(1984496,96,61)] (by decide +kernel)
private theorem g109 : Group (model 12) [16846848,16777216,69904,69904] 3 (((model 12).alphabet).drop 9) 69905 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g110 g111
private theorem g112 : Group (model 12) [16846848,16777216,69904,69904,69888] 2 (((model 12).alphabet).drop 8) 17 :=
  closeGroup (model 12) [(1984496,97,61),(1984496,96,61)] (by decide +kernel)
private theorem g108 : Group (model 12) [16846848,16777216,69904,69904] 3 (((model 12).alphabet).drop 8) 69905 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g109 g112
private theorem g113 : Group (model 12) [16846848,16777216,69904,69904,69904] 2 (((model 12).alphabet).drop 7) 1 :=
  closeGroup (model 12) [(2058224,97,29)] (by decide +kernel)
private theorem g107 : Group (model 12) [16846848,16777216,69904,69904] 3 (((model 12).alphabet).drop 7) 69905 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g108 g113
private theorem g97 : Group (model 12) [16846848,16777216,69904] 4 (((model 12).alphabet).drop 7) 139809 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g98 g107
private theorem g89 : Group (model 12) [16846848,16777216] 5 (((model 12).alphabet).drop 7) 209713 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g90 g97
private theorem g88 : Group (model 12) [16846848,16777216] 5 (((model 12).alphabet).drop 6) 209713 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::((model 12).alphabet).drop 7) 209713 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g89 L m
private theorem g87 : Group (model 12) [16846848,16777216] 5 (((model 12).alphabet).drop 5) 209713 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::((model 12).alphabet).drop 6) 209713 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g88 L m
private theorem g86 : Group (model 12) [16846848,16777216] 5 (((model 12).alphabet).drop 4) 209713 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 12).alphabet).drop 5) 209713 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g87 L m
private theorem g84 : Group (model 12) [16846848] 6 (((model 12).alphabet).drop 4) 16986929 :=
  fork (model 12) (a:=16777216) (tail:=((model 12).alphabet).drop 5) g85 g86
private theorem g121 : Group (model 12) [16846848,16781312] 5 (((model 12).alphabet).drop 10) 205617 :=
  closeGroup (model 12) [(17824,7,7),(804256,7,23),(279968,7,39),(542112,97,61),(279968,7,39),(542112,97,61),(1394080,7,39),(1066400,7,39),(1066400,7,39),(1721760,97,61),(223024,7,15)] (by decide +kernel)
private theorem g124 : Group (model 12) [16846848,16781312,69648] 4 (((model 12).alphabet).drop 11) 135969 :=
  closeGroup (model 12) [(787872,7,23),(263584,23,35),(542112,97,61),(329120,23,35),(656800,97,61),(787872,7,23),(804256,7,23),(804256,97,61),(1377696,23,35),(1328544,23,35),(1574304,97,61),(1721760,97,61),(1394080,23,35),(1721760,97,61)] (by decide +kernel)
private theorem g125 : Group (model 12) [16846848,16781312,69648,69632] 3 (((model 12).alphabet).drop 10) 66337 :=
  closeGroup (model 12) [(198448,7,15),(214832,7,15),(214832,7,15)] (by decide +kernel)
private theorem g123 : Group (model 12) [16846848,16781312,69648] 4 (((model 12).alphabet).drop 10) 135969 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g124 g125
private theorem g126 : Group (model 12) [16846848,16781312,69648,69648] 3 (((model 12).alphabet).drop 9) 66321 :=
  closeGroup (model 12) [(149296,7,15),(149296,7,15),(223024,37,31)] (by decide +kernel)
private theorem g122 : Group (model 12) [16846848,16781312,69648] 4 (((model 12).alphabet).drop 9) 135969 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g123 g126
private theorem g120 : Group (model 12) [16846848,16781312] 5 (((model 12).alphabet).drop 9) 205617 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g121 g122
private theorem g130 : Group (model 12) [16846848,16781312,69888] 4 (((model 12).alphabet).drop 11) 135729 :=
  closeGroup (model 12) [(787872,7,23),(329120,23,35),(656800,97,61),(66976,23,35),(148896,97,61),(787872,7,23),(804256,7,23),(1377696,23,35),(1574304,97,61),(1328544,23,35),(1721760,97,61),(804256,97,61),(1394080,23,35),(1721760,97,61)] (by decide +kernel)
private theorem g131 : Group (model 12) [16846848,16781312,69888,69632] 3 (((model 12).alphabet).drop 10) 66097 :=
  closeGroup (model 12) [(198448,7,15),(214832,7,15),(214832,7,15)] (by decide +kernel)
private theorem g129 : Group (model 12) [16846848,16781312,69888] 4 (((model 12).alphabet).drop 10) 135729 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g130 g131
private theorem g132 : Group (model 12) [16846848,16781312,69888,69648] 3 (((model 12).alphabet).drop 9) 66081 :=
  closeGroup (model 12) [(788272,7,31),(657200,7,15),(657200,7,15),(542512,7,15),(542512,7,15),(1132336,7,15),(1132336,7,15),(1722160,97,61),(1722160,96,61)] (by decide +kernel)
private theorem g128 : Group (model 12) [16846848,16781312,69888] 4 (((model 12).alphabet).drop 9) 135729 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g129 g132
private theorem g133 : Group (model 12) [16846848,16781312,69888,69888] 3 (((model 12).alphabet).drop 8) 65841 :=
  closeGroup (model 12) [(149296,7,15),(149296,7,15),(223024,35,31)] (by decide +kernel)
private theorem g127 : Group (model 12) [16846848,16781312,69888] 4 (((model 12).alphabet).drop 8) 135729 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g128 g133
private theorem g119 : Group (model 12) [16846848,16781312] 5 (((model 12).alphabet).drop 8) 205617 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g120 g127
private theorem g139 : Group (model 12) [16846848,16781312,69904] 4 (((model 12).alphabet).drop 12) 135713 :=
  closeGroup (model 12) [(984480,7,27),(853408,23,35),(918944,97,61),(984480,23,35),(853408,23,35),(918944,97,61),(1377696,23,35),(1639840,23,35),(1443232,23,35),(1721760,97,61),(984480,23,35)] (by decide +kernel)
private theorem g140 : Group (model 12) [16846848,16781312,69904,65808] 3 (((model 12).alphabet).drop 11) 69905 :=
  closeGroup (model 12) [(1901984,23,35),(1836448,23,35),(1836448,23,35),(1983904,97,61),(1901984,23,35),(1983904,97,61),(1901984,23,35),(1983904,97,61),(2049440,97,61)] (by decide +kernel)
private theorem g138 : Group (model 12) [16846848,16781312,69904] 4 (((model 12).alphabet).drop 11) 135713 :=
  fork (model 12) (a:=65808) (tail:=((model 12).alphabet).drop 12) g139 g140
private theorem g141 : Group (model 12) [16846848,16781312,69904,69632] 3 (((model 12).alphabet).drop 10) 66081 :=
  closeGroup (model 12) [(984880,7,27),(722736,7,11),(722736,7,11),(722736,7,11),(722736,7,11),(1247024,7,11),(1247024,7,11),(1787696,97,61),(1787696,7,15)] (by decide +kernel)
private theorem g137 : Group (model 12) [16846848,16781312,69904] 4 (((model 12).alphabet).drop 10) 135713 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g138 g141
private theorem g142 : Group (model 12) [16846848,16781312,69904,69648] 3 (((model 12).alphabet).drop 9) 66065 :=
  closeGroup (model 12) [(919344,7,27),(919344,7,27),(984880,37,31),(1640240,97,61),(1640240,30,34),(1722160,97,61),(1722160,96,61),(1787696,97,61),(1787696,33,31)] (by decide +kernel)
private theorem g136 : Group (model 12) [16846848,16781312,69904] 4 (((model 12).alphabet).drop 9) 135713 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g137 g142
private theorem g143 : Group (model 12) [16846848,16781312,69904,69888] 3 (((model 12).alphabet).drop 8) 65825 :=
  closeGroup (model 12) [(919344,7,27),(919344,7,27),(1443632,35,47),(1443632,30,34),(1722160,97,61),(1722160,96,61),(984880,35,31),(1787696,97,61),(1787696,33,31)] (by decide +kernel)
private theorem g135 : Group (model 12) [16846848,16781312,69904] 4 (((model 12).alphabet).drop 8) 135713 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g136 g143
private theorem g144 : Group (model 12) [16846848,16781312,69904,69904] 3 (((model 12).alphabet).drop 7) 65809 :=
  closeGroup (model 12) [(1836848,97,61),(1836848,30,34),(1984304,97,61),(1984304,96,61),(1984304,97,61),(1984304,33,31),(1984304,97,61),(1984304,33,31),(2058032,33,31)] (by decide +kernel)
private theorem g134 : Group (model 12) [16846848,16781312,69904] 4 (((model 12).alphabet).drop 7) 135713 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g135 g144
private theorem g118 : Group (model 12) [16846848,16781312] 5 (((model 12).alphabet).drop 7) 205617 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g119 g134
private theorem g117 : Group (model 12) [16846848,16781312] 5 (((model 12).alphabet).drop 6) 205617 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::((model 12).alphabet).drop 7) 205617 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g118 L m
private theorem g116 : Group (model 12) [16846848,16781312] 5 (((model 12).alphabet).drop 5) 205617 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::((model 12).alphabet).drop 6) 205617 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g117 L m
private theorem g115 : Group (model 12) [16846848,16781312] 5 (((model 12).alphabet).drop 4) 205617 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 12).alphabet).drop 5) 205617 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g116 L m
private theorem g114 : Group (model 12) [16846848,16781312] 5 (((model 12).alphabet).drop 3) 205617 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 12).alphabet).drop 4) 205617 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g115 L m
private theorem g83 : Group (model 12) [16846848] 6 (((model 12).alphabet).drop 3) 16986929 :=
  fork (model 12) (a:=16781312) (tail:=((model 12).alphabet).drop 4) g84 g114
private theorem g153 : Group (model 12) [16846848,16842752] 5 (((model 12).alphabet).drop 10) 144177 :=
  closeGroup (model 12) [(247584,7,15),(83744,7,15),(149280,7,15),(83744,7,15),(149280,7,15),(18208,7,7),(1132320,7,39),(1066784,97,61),(1066784,97,61),(1722144,97,61),(223024,7,15)] (by decide +kernel)
private theorem g156 : Group (model 12) [16846848,16842752,69648] 4 (((model 12).alphabet).drop 11) 74529 :=
  closeGroup (model 12) [(231200,15,11),(247584,15,11),(100128,15,11),(214816,15,11),(67360,15,11),(1115936,7,39),(1132320,97,61),(1181472,97,61),(1722144,97,61),(1115936,7,39),(1066784,97,61),(1574688,97,61),(1132320,7,39),(1722144,97,61)] (by decide +kernel)
private theorem g157 : Group (model 12) [16846848,16842752,69648,69632] 3 (((model 12).alphabet).drop 10) 4897 :=
  closeGroup (model 12) [(198448,7,15),(214832,7,15),(214832,7,15)] (by decide +kernel)
private theorem g155 : Group (model 12) [16846848,16842752,69648] 4 (((model 12).alphabet).drop 10) 74529 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g156 g157
private theorem g158 : Group (model 12) [16846848,16842752,69648,69648] 3 (((model 12).alphabet).drop 9) 4881 :=
  closeGroup (model 12) [(149296,7,15),(149296,7,15),(223024,37,31)] (by decide +kernel)
private theorem g154 : Group (model 12) [16846848,16842752,69648] 4 (((model 12).alphabet).drop 9) 74529 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g155 g158
private theorem g152 : Group (model 12) [16846848,16842752] 5 (((model 12).alphabet).drop 9) 144177 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g153 g154
private theorem g162 : Group (model 12) [16846848,16842752,69888] 4 (((model 12).alphabet).drop 11) 74289 :=
  closeGroup (model 12) [(231200,15,11),(247584,15,11),(34592,15,11),(1115936,7,39),(1181472,97,61),(1132320,97,61),(1722144,97,61),(100128,15,11),(214816,15,11),(1115936,7,39),(1574688,97,61),(542496,97,61),(1132320,7,39),(1722144,97,61)] (by decide +kernel)
private theorem g163 : Group (model 12) [16846848,16842752,69888,69632] 3 (((model 12).alphabet).drop 10) 4657 :=
  closeGroup (model 12) [(198448,7,15),(214832,7,15),(214832,7,15)] (by decide +kernel)
private theorem g161 : Group (model 12) [16846848,16842752,69888] 4 (((model 12).alphabet).drop 10) 74289 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g162 g163
private theorem g164 : Group (model 12) [16846848,16842752,69888,69648] 3 (((model 12).alphabet).drop 9) 4641 :=
  closeGroup (model 12) [(788272,7,31),(657200,7,15),(657200,7,15),(542512,7,15),(542512,7,15),(1132336,7,15),(1132336,7,15),(1722160,97,61),(1722160,96,61)] (by decide +kernel)
private theorem g160 : Group (model 12) [16846848,16842752,69888] 4 (((model 12).alphabet).drop 9) 74289 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g161 g164
private theorem g165 : Group (model 12) [16846848,16842752,69888,69888] 3 (((model 12).alphabet).drop 8) 4401 :=
  closeGroup (model 12) [(149296,7,15),(149296,7,15),(223024,35,31)] (by decide +kernel)
private theorem g159 : Group (model 12) [16846848,16842752,69888] 4 (((model 12).alphabet).drop 8) 74289 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g160 g165
private theorem g151 : Group (model 12) [16846848,16842752] 5 (((model 12).alphabet).drop 8) 144177 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g152 g159
private theorem g172 : Group (model 12) [16846848,16842752,69904] 4 (((model 12).alphabet).drop 13) 74273 :=
  closeGroup (model 12) [(231200,15,11),(1279776,15,11),(1279776,15,11),(1279776,15,11),(1820448,97,61),(1148704,15,11),(1214240,15,11),(1672992,15,11),(1247008,15,11),(1787680,97,61)] (by decide +kernel)
private theorem g173 : Group (model 12) [16846848,16842752,69904,65792] 3 (((model 12).alphabet).drop 12) 8481 :=
  closeGroup (model 12) [(1148704,15,11),(1672992,15,11),(722720,15,11),(1247008,15,11),(1787680,97,61)] (by decide +kernel)
private theorem g171 : Group (model 12) [16846848,16842752,69904] 4 (((model 12).alphabet).drop 12) 74273 :=
  fork (model 12) (a:=65792) (tail:=((model 12).alphabet).drop 13) g172 g173
private theorem g174 : Group (model 12) [16846848,16842752,69904,65808] 3 (((model 12).alphabet).drop 11) 8465 :=
  closeGroup (model 12) [(1672992,7,51),(1640224,97,61),(1640224,97,61),(1722144,97,61),(1787680,97,61)] (by decide +kernel)
private theorem g170 : Group (model 12) [16846848,16842752,69904] 4 (((model 12).alphabet).drop 11) 74273 :=
  fork (model 12) (a:=65808) (tail:=((model 12).alphabet).drop 12) g171 g174
private theorem g175 : Group (model 12) [16846848,16842752,69904,69632] 3 (((model 12).alphabet).drop 10) 4641 :=
  closeGroup (model 12) [(984880,7,27),(722736,7,11),(722736,7,11),(722736,7,11),(722736,7,11),(1247024,7,11),(1247024,7,11),(1787696,97,61),(1787696,7,15)] (by decide +kernel)
private theorem g169 : Group (model 12) [16846848,16842752,69904] 4 (((model 12).alphabet).drop 10) 74273 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g170 g175
private theorem g176 : Group (model 12) [16846848,16842752,69904,69648] 3 (((model 12).alphabet).drop 9) 4625 :=
  closeGroup (model 12) [(919344,7,27),(919344,7,27),(984880,37,31),(1640240,97,61),(1640240,30,34),(1722160,97,61),(1722160,96,61),(1787696,97,61),(1787696,33,31)] (by decide +kernel)
private theorem g168 : Group (model 12) [16846848,16842752,69904] 4 (((model 12).alphabet).drop 9) 74273 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g169 g176
private theorem g177 : Group (model 12) [16846848,16842752,69904,69888] 3 (((model 12).alphabet).drop 8) 4385 :=
  closeGroup (model 12) [(919344,7,27),(919344,7,27),(1443632,35,47),(1443632,30,34),(1722160,97,61),(1722160,96,61),(984880,35,31),(1787696,97,61),(1787696,33,31)] (by decide +kernel)
private theorem g167 : Group (model 12) [16846848,16842752,69904] 4 (((model 12).alphabet).drop 8) 74273 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g168 g177
private theorem g178 : Group (model 12) [16846848,16842752,69904,69904] 3 (((model 12).alphabet).drop 7) 4369 :=
  closeGroup (model 12) [(1836848,97,61),(1836848,30,34),(1984304,97,61),(1984304,96,61),(1984304,97,61),(1984304,33,31),(1984304,97,61),(1984304,33,31),(2058032,33,31)] (by decide +kernel)
private theorem g166 : Group (model 12) [16846848,16842752,69904] 4 (((model 12).alphabet).drop 7) 74273 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g167 g178
private theorem g150 : Group (model 12) [16846848,16842752] 5 (((model 12).alphabet).drop 7) 144177 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g151 g166
private theorem g149 : Group (model 12) [16846848,16842752] 5 (((model 12).alphabet).drop 6) 144177 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::((model 12).alphabet).drop 7) 144177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g150 L m
private theorem g148 : Group (model 12) [16846848,16842752] 5 (((model 12).alphabet).drop 5) 144177 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::((model 12).alphabet).drop 6) 144177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g149 L m
private theorem g147 : Group (model 12) [16846848,16842752] 5 (((model 12).alphabet).drop 4) 144177 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 12).alphabet).drop 5) 144177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g148 L m
private theorem g146 : Group (model 12) [16846848,16842752] 5 (((model 12).alphabet).drop 3) 144177 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 12).alphabet).drop 4) 144177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g147 L m
private theorem g145 : Group (model 12) [16846848,16842752] 5 (((model 12).alphabet).drop 2) 144177 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 12).alphabet).drop 3) 144177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g146 L m
private theorem g82 : Group (model 12) [16846848] 6 (((model 12).alphabet).drop 2) 16986929 :=
  fork (model 12) (a:=16842752) (tail:=((model 12).alphabet).drop 3) g83 g145
private theorem g190 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 12) 140081 :=
  closeGroup (model 12) [(259104,7,15),(238624,7,15),(246816,7,15),(111648,7,15),(222240,37,31),(238624,7,15),(246816,7,15),(42016,7,15),(1123360,7,35),(1188896,37,59),(1131552,35,55),(1721376,33,63),(111648,7,15),(222240,35,31)] (by decide +kernel)
private theorem g193 : Group (model 12) [16846848,16846848,65808] 4 (((model 12).alphabet).drop 13) 74273 :=
  closeGroup (model 12) [(230432,7,11),(1287200,7,43),(1279008,7,11),(1279008,7,11),(1819680,33,63),(1156128,7,51),(1213472,37,47),(1672224,35,55),(1254432,7,35),(1786912,33,63)] (by decide +kernel)
private theorem g194 : Group (model 12) [16846848,16846848,65808,65792] 3 (((model 12).alphabet).drop 12) 8481 :=
  closeGroup (model 12) [(1156128,7,51),(1672224,37,55),(721952,35,31),(1254432,7,35),(1786912,33,63)] (by decide +kernel)
private theorem g192 : Group (model 12) [16846848,16846848,65808] 4 (((model 12).alphabet).drop 12) 74273 :=
  fork (model 12) (a:=65792) (tail:=((model 12).alphabet).drop 13) g193 g194
private theorem g195 : Group (model 12) [16846848,16846848,65808,65808] 3 (((model 12).alphabet).drop 11) 8465 :=
  closeGroup (model 12) [(1684512,7,51),(1647648,7,51),(1647648,7,51),(1721376,33,63),(1795104,33,63)] (by decide +kernel)
private theorem g191 : Group (model 12) [16846848,16846848,65808] 4 (((model 12).alphabet).drop 11) 74273 :=
  fork (model 12) (a:=65808) (tail:=((model 12).alphabet).drop 12) g192 g195
private theorem g189 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 11) 140081 :=
  fork (model 12) (a:=65808) (tail:=((model 12).alphabet).drop 12) g190 g191
private theorem g198 : Group (model 12) [16846848,16846848,69632] 4 (((model 12).alphabet).drop 12) 70449 :=
  closeGroup (model 12) [(255536,7,15),(58928,7,15),(157232,7,15),(157232,7,15),(58928,7,15),(157232,7,15),(157232,7,15)] (by decide +kernel)
private theorem g199 : Group (model 12) [16846848,16846848,69632,65808] 3 (((model 12).alphabet).drop 11) 4641 :=
  closeGroup (model 12) [(845360,7,23),(550448,7,23),(550448,7,23),(550448,7,23),(550448,7,23),(1074736,7,7),(1074736,7,7),(1730096,7,7),(1730096,7,7)] (by decide +kernel)
private theorem g197 : Group (model 12) [16846848,16846848,69632] 4 (((model 12).alphabet).drop 11) 70449 :=
  fork (model 12) (a:=65808) (tail:=((model 12).alphabet).drop 12) g198 g199
private theorem g200 : Group (model 12) [16846848,16846848,69632,69632] 3 (((model 12).alphabet).drop 10) 817 :=
  closeGroup (model 12) [(259896,7,15)] (by decide +kernel)
private theorem g196 : Group (model 12) [16846848,16846848,69632] 4 (((model 12).alphabet).drop 10) 70449 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g197 g200
private theorem g188 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 10) 140081 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g189 g196
private theorem g205 : Group (model 12) [16846848,16846848,69648] 4 (((model 12).alphabet).drop 13) 70433 :=
  closeGroup (model 12) [(230960,7,15),(247344,7,15),(247344,7,15),(181808,7,15),(181808,7,15),(222768,37,31)] (by decide +kernel)
private theorem g206 : Group (model 12) [16846848,16846848,69648,65792] 3 (((model 12).alphabet).drop 12) 4641 :=
  closeGroup (model 12) [(820784,7,23),(575024,7,23),(575024,7,23),(656944,7,31),(656944,7,31),(1189424,7,15),(1189424,7,15),(1721904,33,63),(1721904,7,15)] (by decide +kernel)
private theorem g204 : Group (model 12) [16846848,16846848,69648] 4 (((model 12).alphabet).drop 12) 70433 :=
  fork (model 12) (a:=65792) (tail:=((model 12).alphabet).drop 13) g205 g206
private theorem g207 : Group (model 12) [16846848,16846848,69648,65808] 3 (((model 12).alphabet).drop 11) 4625 :=
  closeGroup (model 12) [(837168,7,23),(837168,7,23),(812592,37,31),(1582640,7,23),(1582640,7,23),(1721904,33,63),(1721904,7,23),(1730096,33,31),(1730096,33,31)] (by decide +kernel)
private theorem g203 : Group (model 12) [16846848,16846848,69648] 4 (((model 12).alphabet).drop 11) 70433 :=
  fork (model 12) (a:=65808) (tail:=((model 12).alphabet).drop 12) g204 g207
private theorem g208 : Group (model 12) [16846848,16846848,69648,69632] 3 (((model 12).alphabet).drop 10) 801 :=
  closeGroup (model 12) [(247608,7,15),(247608,7,15)] (by decide +kernel)
private theorem g202 : Group (model 12) [16846848,16846848,69648] 4 (((model 12).alphabet).drop 10) 70433 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g203 g208
private theorem g209 : Group (model 12) [16846848,16846848,69648,69648] 3 (((model 12).alphabet).drop 9) 785 :=
  closeGroup (model 12) [(223032,7,15),(223032,7,15)] (by decide +kernel)
private theorem g201 : Group (model 12) [16846848,16846848,69648] 4 (((model 12).alphabet).drop 9) 70433 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g202 g209
private theorem g187 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 9) 140081 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g188 g201
private theorem g215 : Group (model 12) [16846848,16846848,69888] 4 (((model 12).alphabet).drop 13) 70193 :=
  closeGroup (model 12) [(230960,7,15),(247344,7,15),(247344,7,15),(820784,7,23),(656944,7,31),(656944,7,31),(575024,7,23),(575024,7,23),(1132080,7,15),(1132080,7,15),(1721904,33,63),(1721904,7,15)] (by decide +kernel)
private theorem g216 : Group (model 12) [16846848,16846848,69888,65792] 3 (((model 12).alphabet).drop 12) 4401 :=
  closeGroup (model 12) [(181808,7,15),(181808,7,15),(222768,35,31)] (by decide +kernel)
private theorem g214 : Group (model 12) [16846848,16846848,69888] 4 (((model 12).alphabet).drop 12) 70193 :=
  fork (model 12) (a:=65792) (tail:=((model 12).alphabet).drop 13) g215 g216
private theorem g217 : Group (model 12) [16846848,16846848,69888,65808] 3 (((model 12).alphabet).drop 11) 4385 :=
  closeGroup (model 12) [(837168,7,23),(837168,7,23),(1328688,7,23),(1328688,7,23),(1721904,33,63),(1721904,7,23),(812592,35,31),(1730096,33,31),(1730096,33,31)] (by decide +kernel)
private theorem g213 : Group (model 12) [16846848,16846848,69888] 4 (((model 12).alphabet).drop 11) 70193 :=
  fork (model 12) (a:=65808) (tail:=((model 12).alphabet).drop 12) g214 g217
private theorem g218 : Group (model 12) [16846848,16846848,69888,69632] 3 (((model 12).alphabet).drop 10) 561 :=
  closeGroup (model 12) [(247608,7,15),(247608,7,15)] (by decide +kernel)
private theorem g212 : Group (model 12) [16846848,16846848,69888] 4 (((model 12).alphabet).drop 10) 70193 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g213 g218
private theorem g219 : Group (model 12) [16846848,16846848,69888,69648] 3 (((model 12).alphabet).drop 9) 545 :=
  closeGroup (model 12) [(1132344,7,15),(1132344,7,15),(1722168,7,15),(1132344,7,15),(1722168,7,15)] (by decide +kernel)
private theorem g211 : Group (model 12) [16846848,16846848,69888] 4 (((model 12).alphabet).drop 9) 70193 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g212 g219
private theorem g220 : Group (model 12) [16846848,16846848,69888,69888] 3 (((model 12).alphabet).drop 8) 305 :=
  closeGroup (model 12) [(223032,7,15),(223032,7,15)] (by decide +kernel)
private theorem g210 : Group (model 12) [16846848,16846848,69888] 4 (((model 12).alphabet).drop 8) 70193 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g211 g220
private theorem g186 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 8) 140081 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g187 g210
private theorem g228 : Group (model 12) [16846848,16846848,69904] 4 (((model 12).alphabet).drop 14) 70177 :=
  closeGroup (model 12) [(1017392,7,27),(755248,7,11),(755248,7,11),(755248,7,11),(755248,7,11),(1279536,7,11),(1279536,7,11),(1820208,7,15),(1820208,7,15)] (by decide +kernel)
private theorem g229 : Group (model 12) [16846848,16846848,69904,65552] 3 (((model 12).alphabet).drop 13) 4625 :=
  closeGroup (model 12) [(951856,7,19),(951856,7,19),(984624,37,31),(1672752,35,55),(1672752,90,48),(1754672,33,63),(1754672,33,63),(1787440,33,31),(1787440,33,31)] (by decide +kernel)
private theorem g227 : Group (model 12) [16846848,16846848,69904] 4 (((model 12).alphabet).drop 13) 70177 :=
  fork (model 12) (a:=65552) (tail:=((model 12).alphabet).drop 14) g228 g229
private theorem g230 : Group (model 12) [16846848,16846848,69904,65792] 3 (((model 12).alphabet).drop 12) 4385 :=
  closeGroup (model 12) [(951856,7,19),(951856,7,19),(1476144,35,47),(1476144,90,40),(1754672,33,63),(1754672,33,63),(984624,35,31),(1787440,33,31),(1787440,33,31)] (by decide +kernel)
private theorem g226 : Group (model 12) [16846848,16846848,69904] 4 (((model 12).alphabet).drop 12) 70177 :=
  fork (model 12) (a:=65792) (tail:=((model 12).alphabet).drop 13) g227 g230
private theorem g231 : Group (model 12) [16846848,16846848,69904,65808] 3 (((model 12).alphabet).drop 11) 4369 :=
  closeGroup (model 12) [(1869360,7,19),(1869360,7,19),(2016816,7,23),(2016816,7,23),(1984048,33,31),(1984048,33,31),(1984048,33,31),(1984048,33,31),(2057776,33,31)] (by decide +kernel)
private theorem g225 : Group (model 12) [16846848,16846848,69904] 4 (((model 12).alphabet).drop 11) 70177 :=
  fork (model 12) (a:=65808) (tail:=((model 12).alphabet).drop 12) g226 g231
private theorem g232 : Group (model 12) [16846848,16846848,69904,69632] 3 (((model 12).alphabet).drop 10) 545 :=
  closeGroup (model 12) [(1279800,7,11),(1279800,7,11),(1820472,7,15),(1279800,7,11),(1820472,7,15)] (by decide +kernel)
private theorem g224 : Group (model 12) [16846848,16846848,69904] 4 (((model 12).alphabet).drop 10) 70177 :=
  fork (model 12) (a:=69632) (tail:=((model 12).alphabet).drop 11) g225 g232
private theorem g233 : Group (model 12) [16846848,16846848,69904,69648] 3 (((model 12).alphabet).drop 9) 529 :=
  closeGroup (model 12) [(1673016,7,11),(1673016,90,48),(1787704,7,15),(1787704,7,15),(1787704,7,15)] (by decide +kernel)
private theorem g223 : Group (model 12) [16846848,16846848,69904] 4 (((model 12).alphabet).drop 9) 70177 :=
  fork (model 12) (a:=69648) (tail:=((model 12).alphabet).drop 10) g224 g233
private theorem g234 : Group (model 12) [16846848,16846848,69904,69888] 3 (((model 12).alphabet).drop 8) 289 :=
  closeGroup (model 12) [(984888,35,31),(984888,7,11),(1787704,7,15),(1787704,7,15),(1787704,7,15)] (by decide +kernel)
private theorem g222 : Group (model 12) [16846848,16846848,69904] 4 (((model 12).alphabet).drop 8) 70177 :=
  fork (model 12) (a:=69888) (tail:=((model 12).alphabet).drop 9) g223 g234
private theorem g235 : Group (model 12) [16846848,16846848,69904,69904] 3 (((model 12).alphabet).drop 7) 273 :=
  closeGroup (model 12) [(1984312,33,31),(1984312,33,31),(1984312,33,47),(2058040,33,31),(2058040,33,31)] (by decide +kernel)
private theorem g221 : Group (model 12) [16846848,16846848,69904] 4 (((model 12).alphabet).drop 7) 70177 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g222 g235
private theorem g185 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 7) 140081 :=
  fork (model 12) (a:=69904) (tail:=((model 12).alphabet).drop 8) g186 g221
private theorem g184 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 6) 140081 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::((model 12).alphabet).drop 7) 140081 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g185 L m
private theorem g183 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 5) 140081 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::((model 12).alphabet).drop 6) 140081 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g184 L m
private theorem g182 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 4) 140081 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 12).alphabet).drop 5) 140081 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g183 L m
private theorem g181 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 3) 140081 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 12).alphabet).drop 4) 140081 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g182 L m
private theorem g180 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 2) 140081 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 12).alphabet).drop 3) 140081 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g181 L m
private theorem g179 : Group (model 12) [16846848,16846848] 5 (((model 12).alphabet).drop 1) 140081 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 12).alphabet).drop 2) 140081 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g180 L m
private theorem g81 : Group (model 12) [16846848] 6 (((model 12).alphabet).drop 1) 16986929 :=
  fork (model 12) (a:=16846848) (tail:=((model 12).alphabet).drop 2) g82 g179
private theorem g2 : Group (model 12) [] 7 (((model 12).alphabet).drop 1) 33833777 :=
  fork (model 12) (a:=16846848) (tail:=((model 12).alphabet).drop 2) g3 g81
private theorem g236 : Group (model 12) [17825792] 6 (((model 12).alphabet).drop 0) 16007985 :=
  closeGroup (model 12) [] (by decide +kernel)
private theorem g1 : Group (model 12) [] 7 (((model 12).alphabet).drop 0) 33833777 :=
  fork (model 12) (a:=17825792) (tail:=((model 12).alphabet).drop 1) g2 g236
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 12).alphabet) ((model 12).target)) : Good (model 12) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_12
