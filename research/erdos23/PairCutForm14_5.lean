import PairPalette14
namespace Erdos23AdjacentNine.PairCutForm14_5
open PairPalette14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g13 : Group 5 [] 6 ((alphabet 5).drop 12) 35930656 :=
  closeGroup [(510,30,3),(484,30,3),(496,30,3),(102,30,3),(340,150,7),(408,134,15)] (by decide +kernel)
private theorem g14 : Group 5 [16842752] 5 ((alphabet 5).drop 11) 19087904 :=
  closeGroup [(484,30,3),(496,30,3),(36,30,3),(12356,30,8),(8452,150,14),(8272,142,13),(144,134,15),(10512,134,15),(102,30,3),(340,142,7),(408,134,15)] (by decide +kernel)
private theorem g12 : Group 5 [] 6 ((alphabet 5).drop 11) 35930656 :=
  fork (a:=16842752) (tail:=(alphabet 5).drop 12) g13 g14
private theorem g17 : Group 5 [16846848] 5 ((alphabet 5).drop 12) 19083808 :=
  closeGroup [(480,30,2),(12772,30,10),(8672,30,2),(8672,30,2),(480,30,2),(10736,134,15),(12388,30,12),(8480,150,11),(10336,142,13),(12612,30,8),(12672,134,15),(8384,134,15),(10576,134,15),(10640,134,15)] (by decide +kernel)
private theorem g18 : Group 5 [16846848,16842752] 4 ((alphabet 5).drop 11) 2241056 :=
  closeGroup [(12388,30,12),(10336,150,13),(2368,142,7),(12612,30,8),(4416,134,15),(10576,134,15),(12672,134,15),(10640,134,15)] (by decide +kernel)
private theorem g16 : Group 5 [16846848] 5 ((alphabet 5).drop 11) 19083808 :=
  fork (a:=16842752) (tail:=(alphabet 5).drop 12) g17 g18
private theorem g19 : Group 5 [16846848,16846848] 4 ((alphabet 5).drop 10) 2236960 :=
  closeGroup [(15462,30,12),(14404,30,12),(15360,134,15),(14404,30,12),(6144,134,15),(10512,134,15),(15360,134,15),(12356,30,8),(14676,134,15),(14608,134,15),(14608,134,15),(15768,134,15)] (by decide +kernel)
private theorem g15 : Group 5 [16846848] 5 ((alphabet 5).drop 10) 19083808 :=
  fork (a:=16846848) (tail:=(alphabet 5).drop 11) g16 g19
private theorem g11 : Group 5 [] 6 ((alphabet 5).drop 10) 35930656 :=
  fork (a:=16846848) (tail:=(alphabet 5).drop 11) g12 g15
private theorem g23 : Group 5 [17825792] 5 ((alphabet 5).drop 12) 18104864 :=
  closeGroup [(508,30,3),(508,30,3),(60,30,3),(60,30,3),(284,30,3),(284,30,3),(284,30,3),(284,30,3),(284,30,3)] (by decide +kernel)
private theorem g24 : Group 5 [17825792,16842752] 4 ((alphabet 5).drop 11) 1262112 :=
  closeGroup [(60,30,3),(60,30,3),(284,30,3),(284,30,3),(284,30,3),(284,30,3),(284,30,3)] (by decide +kernel)
private theorem g22 : Group 5 [17825792] 5 ((alphabet 5).drop 11) 18104864 :=
  fork (a:=16842752) (tail:=(alphabet 5).drop 12) g23 g24
private theorem g31 : Group 5 [17825792,16846848] 4 ((alphabet 5).drop 16) 1258016 :=
  closeGroup [(3644,30,5),(3644,30,5),(2076,30,5),(2076,30,5),(2076,30,5),(2076,30,5),(2076,30,5),(2076,30,5),(2076,30,5),(2076,30,5),(2076,30,5),(2076,30,5)] (by decide +kernel)
private theorem g32 : Group 5 [17825792,16846848,1118208] 3 ((alphabet 5).drop 15) 139808 :=
  closeGroup [(28,30,1),(28,30,1),(28,30,1),(28,30,1),(28,30,1),(2332,30,1),(16412,30,1),(16412,30,1),(16412,30,1),(16412,30,1),(18716,134,23),(18716,30,1),(18716,30,1),(26908,97,30)] (by decide +kernel)
private theorem g30 : Group 5 [17825792,16846848] 4 ((alphabet 5).drop 15) 1258016 :=
  fork (a:=1118208) (tail:=(alphabet 5).drop 16) g31 g32
private theorem g29 : Group 5 [17825792,16846848] 4 ((alphabet 5).drop 14) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g30 L m
private theorem g28 : Group 5 [17825792,16846848] 4 ((alphabet 5).drop 13) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g29 L m
private theorem g27 : Group 5 [17825792,16846848] 4 ((alphabet 5).drop 12) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g28 L m
private theorem g26 : Group 5 [17825792,16846848] 4 ((alphabet 5).drop 11) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g27 L m
private theorem g25 : Group 5 [17825792,16846848] 4 ((alphabet 5).drop 10) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 5).drop 11) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g26 L m
private theorem g21 : Group 5 [17825792] 5 ((alphabet 5).drop 10) 18104864 :=
  fork (a:=16846848) (tail:=(alphabet 5).drop 11) g22 g25
private theorem g33 : Group 5 [17825792,17825792] 4 ((alphabet 5).drop 9) 279072 :=
  closeGroup [(510,30,3),(510,30,3),(510,30,3)] (by decide +kernel)
private theorem g20 : Group 5 [17825792] 5 ((alphabet 5).drop 9) 18104864 :=
  fork (a:=17825792) (tail:=(alphabet 5).drop 10) g21 g33
private theorem g10 : Group 5 [] 6 ((alphabet 5).drop 9) 35930656 :=
  fork (a:=17825792) (tail:=(alphabet 5).drop 10) g11 g20
private theorem g34 : Group 5 [17825793] 5 ((alphabet 5).drop 8) 18104863 :=
  closeGroup [] (by decide +kernel)
private theorem g9 : Group 5 [] 6 ((alphabet 5).drop 8) 35930656 :=
  fork (a:=17825793) (tail:=(alphabet 5).drop 9) g10 g34
private theorem g41 : Group 5 [17829888] 5 ((alphabet 5).drop 13) 18100768 :=
  closeGroup [(480,30,3),(480,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3)] (by decide +kernel)
private theorem g42 : Group 5 [17829888,16781312] 4 ((alphabet 5).drop 12) 1319456 :=
  closeGroup [(304,30,3),(304,30,3),(304,30,3),(304,30,3),(304,30,3),(408,134,15),(408,150,7),(408,150,7),(408,150,7),(408,150,7)] (by decide +kernel)
private theorem g40 : Group 5 [17829888] 5 ((alphabet 5).drop 12) 18100768 :=
  fork (a:=16781312) (tail:=(alphabet 5).drop 13) g41 g42
private theorem g48 : Group 5 [17829888,16842752] 4 ((alphabet 5).drop 16) 1258016 :=
  closeGroup [(3616,30,5),(3616,30,5),(2096,30,5),(2096,30,5),(2096,30,5),(2096,30,5),(2096,30,5),(2304,30,7),(2304,30,7),(2304,30,7),(2304,30,7),(2304,30,7)] (by decide +kernel)
private theorem g49 : Group 5 [17829888,16842752,1118208] 3 ((alphabet 5).drop 15) 139808 :=
  closeGroup [(264,134,15),(264,30,3),(264,30,3),(264,30,3),(264,30,3),(2320,134,31),(16648,30,3),(16648,30,3),(16648,30,3),(16648,105,26),(18704,134,23),(18704,133,31),(18704,131,31),(26896,97,30)] (by decide +kernel)
private theorem g47 : Group 5 [17829888,16842752] 4 ((alphabet 5).drop 15) 1258016 :=
  fork (a:=1118208) (tail:=(alphabet 5).drop 16) g48 g49
private theorem g46 : Group 5 [17829888,16842752] 4 ((alphabet 5).drop 14) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g47 L m
private theorem g45 : Group 5 [17829888,16842752] 4 ((alphabet 5).drop 13) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g46 L m
private theorem g44 : Group 5 [17829888,16842752] 4 ((alphabet 5).drop 12) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g45 L m
private theorem g43 : Group 5 [17829888,16842752] 4 ((alphabet 5).drop 11) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g44 L m
private theorem g39 : Group 5 [17829888] 5 ((alphabet 5).drop 11) 18100768 :=
  fork (a:=16842752) (tail:=(alphabet 5).drop 12) g40 g43
private theorem g57 : Group 5 [17829888,16846848] 4 ((alphabet 5).drop 17) 1253920 :=
  closeGroup [(3632,30,5),(3632,30,5),(3632,30,5),(3632,30,5),(3632,30,5),(3096,134,15),(3096,150,7),(3096,150,7),(3096,150,7),(3096,150,7)] (by decide +kernel)
private theorem g58 : Group 5 [17829888,16846848,1114112] 3 ((alphabet 5).drop 16) 139808 :=
  closeGroup [(2056,134,15),(2056,30,5),(2056,30,5),(2056,30,5),(2056,30,5),(2320,134,31),(18440,30,5),(18440,30,5),(18440,30,5),(18440,105,28),(18704,134,23),(18704,133,31),(18704,131,31),(26896,97,30)] (by decide +kernel)
private theorem g56 : Group 5 [17829888,16846848] 4 ((alphabet 5).drop 16) 1253920 :=
  fork (a:=1114112) (tail:=(alphabet 5).drop 17) g57 g58
private theorem g59 : Group 5 [17829888,16846848,1118208] 3 ((alphabet 5).drop 15) 135712 :=
  closeGroup [(12,30,1),(16396,134,23),(16396,105,24),(16396,105,24),(24588,105,24),(10520,134,15),(2328,134,15),(10520,134,15),(2328,134,15),(10520,134,15),(18712,134,23),(18712,133,31),(18712,131,31),(26904,97,30)] (by decide +kernel)
private theorem g55 : Group 5 [17829888,16846848] 4 ((alphabet 5).drop 15) 1253920 :=
  fork (a:=1118208) (tail:=(alphabet 5).drop 16) g56 g59
private theorem g54 : Group 5 [17829888,16846848] 4 ((alphabet 5).drop 14) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g55 L m
private theorem g53 : Group 5 [17829888,16846848] 4 ((alphabet 5).drop 13) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g54 L m
private theorem g52 : Group 5 [17829888,16846848] 4 ((alphabet 5).drop 12) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g53 L m
private theorem g51 : Group 5 [17829888,16846848] 4 ((alphabet 5).drop 11) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g52 L m
private theorem g50 : Group 5 [17829888,16846848] 4 ((alphabet 5).drop 10) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 5).drop 11) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g51 L m
private theorem g38 : Group 5 [17829888] 5 ((alphabet 5).drop 10) 18100768 :=
  fork (a:=16846848) (tail:=(alphabet 5).drop 11) g39 g50
private theorem g60 : Group 5 [17829888,17825792] 4 ((alphabet 5).drop 9) 274976 :=
  closeGroup [(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3)] (by decide +kernel)
private theorem g37 : Group 5 [17829888] 5 ((alphabet 5).drop 9) 18100768 :=
  fork (a:=17825792) (tail:=(alphabet 5).drop 10) g38 g60
private theorem g61 : Group 5 [17829888,17825793] 4 ((alphabet 5).drop 8) 274975 :=
  closeGroup [] (by decide +kernel)
private theorem g36 : Group 5 [17829888] 5 ((alphabet 5).drop 8) 18100768 :=
  fork (a:=17825793) (tail:=(alphabet 5).drop 9) g37 g61
private theorem g62 : Group 5 [17829888,17829888] 4 ((alphabet 5).drop 7) 270880 :=
  closeGroup [(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3)] (by decide +kernel)
private theorem g35 : Group 5 [17829888] 5 ((alphabet 5).drop 7) 18100768 :=
  fork (a:=17829888) (tail:=(alphabet 5).drop 8) g36 g62
private theorem g8 : Group 5 [] 6 ((alphabet 5).drop 7) 35930656 :=
  fork (a:=17829888) (tail:=(alphabet 5).drop 8) g9 g35
private theorem g70 : Group 5 [17891328] 5 ((alphabet 5).drop 13) 18039328 :=
  closeGroup [(480,30,3),(480,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3)] (by decide +kernel)
private theorem g75 : Group 5 [17891328,16781312] 4 ((alphabet 5).drop 16) 1258016 :=
  closeGroup [(3616,30,5),(3616,30,5),(2304,30,7),(2304,30,7),(2304,30,7),(2304,30,7),(2304,30,7),(2096,30,5),(2096,30,5),(2096,30,5),(2096,30,5),(2096,30,5)] (by decide +kernel)
private theorem g76 : Group 5 [17891328,16781312,1118208] 3 ((alphabet 5).drop 15) 139808 :=
  closeGroup [(144,134,15),(144,30,3),(144,30,3),(144,30,3),(144,30,3),(2320,134,31),(16528,142,21),(16528,30,3),(16528,30,3),(16528,30,3),(18704,134,23),(18704,133,31),(18704,131,31),(26896,97,30)] (by decide +kernel)
private theorem g74 : Group 5 [17891328,16781312] 4 ((alphabet 5).drop 15) 1258016 :=
  fork (a:=1118208) (tail:=(alphabet 5).drop 16) g75 g76
private theorem g73 : Group 5 [17891328,16781312] 4 ((alphabet 5).drop 14) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g74 L m
private theorem g72 : Group 5 [17891328,16781312] 4 ((alphabet 5).drop 13) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g73 L m
private theorem g71 : Group 5 [17891328,16781312] 4 ((alphabet 5).drop 12) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g72 L m
private theorem g69 : Group 5 [17891328] 5 ((alphabet 5).drop 12) 18039328 :=
  fork (a:=16781312) (tail:=(alphabet 5).drop 13) g70 g71
private theorem g77 : Group 5 [17891328,16842752] 4 ((alphabet 5).drop 11) 1196576 :=
  closeGroup [(304,30,3),(304,30,3),(304,30,3),(304,30,3),(304,30,3),(408,134,15),(408,142,7),(408,142,7),(408,142,7),(408,142,7)] (by decide +kernel)
private theorem g68 : Group 5 [17891328] 5 ((alphabet 5).drop 11) 18039328 :=
  fork (a:=16842752) (tail:=(alphabet 5).drop 12) g69 g77
private theorem g86 : Group 5 [17891328,16846848] 4 ((alphabet 5).drop 18) 1192480 :=
  closeGroup [(3632,30,5),(3632,30,5),(3632,30,5),(3632,30,5),(3632,30,5)] (by decide +kernel)
private theorem g87 : Group 5 [17891328,16846848,1052672] 3 ((alphabet 5).drop 17) 139808 :=
  closeGroup [(1040,134,15),(1040,30,5),(1040,30,5),(1040,30,5),(1040,30,5),(2320,134,31),(17424,142,19),(17424,30,5),(17424,30,5),(17424,30,5),(18704,134,23),(18704,133,31),(18704,131,31),(26896,97,30)] (by decide +kernel)
private theorem g85 : Group 5 [17891328,16846848] 4 ((alphabet 5).drop 17) 1192480 :=
  fork (a:=1052672) (tail:=(alphabet 5).drop 18) g86 g87
private theorem g88 : Group 5 [17891328,16846848,1114112] 3 ((alphabet 5).drop 16) 78368 :=
  closeGroup [(3096,134,15),(3096,142,7),(3096,142,7),(3096,142,7),(3096,142,7)] (by decide +kernel)
private theorem g84 : Group 5 [17891328,16846848] 4 ((alphabet 5).drop 16) 1192480 :=
  fork (a:=1114112) (tail:=(alphabet 5).drop 17) g85 g88
private theorem g89 : Group 5 [17891328,16846848,1118208] 3 ((alphabet 5).drop 15) 74272 :=
  closeGroup [(12312,134,15),(8216,134,15),(8216,134,15),(24,30,1),(8216,120,24),(10520,134,15),(2328,134,15),(10520,134,15),(2328,134,15),(10520,134,15),(18712,134,23),(18712,133,31),(18712,131,31),(26904,97,30)] (by decide +kernel)
private theorem g83 : Group 5 [17891328,16846848] 4 ((alphabet 5).drop 15) 1192480 :=
  fork (a:=1118208) (tail:=(alphabet 5).drop 16) g84 g89
private theorem g82 : Group 5 [17891328,16846848] 4 ((alphabet 5).drop 14) 1192480 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 1192480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g83 L m
private theorem g81 : Group 5 [17891328,16846848] 4 ((alphabet 5).drop 13) 1192480 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 1192480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g82 L m
private theorem g80 : Group 5 [17891328,16846848] 4 ((alphabet 5).drop 12) 1192480 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 1192480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g81 L m
private theorem g79 : Group 5 [17891328,16846848] 4 ((alphabet 5).drop 11) 1192480 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 1192480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g80 L m
private theorem g78 : Group 5 [17891328,16846848] 4 ((alphabet 5).drop 10) 1192480 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 5).drop 11) 1192480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g79 L m
private theorem g67 : Group 5 [17891328] 5 ((alphabet 5).drop 10) 18039328 :=
  fork (a:=16846848) (tail:=(alphabet 5).drop 11) g68 g78
private theorem g90 : Group 5 [17891328,17825792] 4 ((alphabet 5).drop 9) 213536 :=
  closeGroup [(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3),(496,30,3)] (by decide +kernel)
private theorem g66 : Group 5 [17891328] 5 ((alphabet 5).drop 9) 18039328 :=
  fork (a:=17825792) (tail:=(alphabet 5).drop 10) g67 g90
private theorem g91 : Group 5 [17891328,17825793] 4 ((alphabet 5).drop 8) 213535 :=
  closeGroup [] (by decide +kernel)
private theorem g65 : Group 5 [17891328] 5 ((alphabet 5).drop 8) 18039328 :=
  fork (a:=17825793) (tail:=(alphabet 5).drop 9) g66 g91
private theorem g106 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 21) 209440 :=
  closeGroup [(144,30,3),(144,30,3),(144,30,3),(144,30,3),(144,30,3),(144,30,3),(16528,30,3),(16528,30,3),(16528,30,3),(16528,30,3),(16656,134,31),(24848,30,3),(144,30,3),(10512,30,3)] (by decide +kernel)
private theorem g107 : Group 5 [17891328,17829888,69904] 3 ((alphabet 5).drop 20) 139536 :=
  closeGroup [(16528,30,3),(16528,30,3),(16528,30,3),(16528,30,3),(24848,134,27),(16528,30,3),(16528,30,3),(24848,30,3),(16528,30,3),(16528,30,3),(24848,30,3),(26896,97,28),(16528,30,3),(26896,97,28)] (by decide +kernel)
private theorem g105 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 20) 209440 :=
  fork (a:=69904) (tail:=(alphabet 5).drop 21) g106 g107
private theorem g104 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 19) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 5).drop 20) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g105 L m
private theorem g103 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 18) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 5).drop 19) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g104 L m
private theorem g102 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 17) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 5).drop 18) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g103 L m
private theorem g101 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 16) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 5).drop 17) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g102 L m
private theorem g100 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 15) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 5).drop 16) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g101 L m
private theorem g99 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 14) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g100 L m
private theorem g98 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 13) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g99 L m
private theorem g97 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 12) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g98 L m
private theorem g96 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 11) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g97 L m
private theorem g95 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 10) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 5).drop 11) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g96 L m
private theorem g94 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 9) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (17825792::(alphabet 5).drop 10) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g95 L m
private theorem g93 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 8) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (17825793::(alphabet 5).drop 9) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g94 L m
private theorem g92 : Group 5 [17891328,17829888] 4 ((alphabet 5).drop 7) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (17829888::(alphabet 5).drop 8) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g93 L m
private theorem g64 : Group 5 [17891328] 5 ((alphabet 5).drop 7) 18039328 :=
  fork (a:=17829888) (tail:=(alphabet 5).drop 8) g65 g92
private theorem g108 : Group 5 [17891328,17891328] 4 ((alphabet 5).drop 6) 148000 :=
  closeGroup [(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3),(408,30,3)] (by decide +kernel)
private theorem g63 : Group 5 [17891328] 5 ((alphabet 5).drop 6) 18039328 :=
  fork (a:=17891328) (tail:=(alphabet 5).drop 7) g64 g108
private theorem g7 : Group 5 [] 6 ((alphabet 5).drop 6) 35930656 :=
  fork (a:=17891328) (tail:=(alphabet 5).drop 7) g8 g63
private theorem g119 : Group 5 [17895424] 5 ((alphabet 5).drop 15) 18035232 :=
  closeGroup [] (by decide +kernel)
private theorem g122 : Group 5 [17895424,16777216] 4 ((alphabet 5).drop 16) 1258016 :=
  closeGroup [(4064,30,6),(4064,30,6),(2528,30,2),(2528,30,2),(2528,30,2),(2528,30,2),(2528,30,2),(2528,30,2),(2528,30,2),(2528,30,2),(2528,30,2),(2528,30,2)] (by decide +kernel)
private theorem g123 : Group 5 [17895424,16777216,1118208] 3 ((alphabet 5).drop 15) 139808 :=
  closeGroup [(480,30,2),(480,30,2),(480,30,2),(480,30,2),(480,30,2),(2544,30,3),(16864,30,2),(16864,30,2),(16864,30,2),(16864,30,2),(18928,134,23),(18928,30,3),(18928,30,3),(27120,97,29)] (by decide +kernel)
private theorem g121 : Group 5 [17895424,16777216] 4 ((alphabet 5).drop 15) 1258016 :=
  fork (a:=1118208) (tail:=(alphabet 5).drop 16) g122 g123
private theorem g120 : Group 5 [17895424,16777216] 4 ((alphabet 5).drop 14) 1258016 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 1258016 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g121 L m
private theorem g118 : Group 5 [17895424] 5 ((alphabet 5).drop 14) 18035232 :=
  fork (a:=16777216) (tail:=(alphabet 5).drop 15) g119 g120
private theorem g124 : Group 5 [17895424,16777217] 4 ((alphabet 5).drop 13) 1258015 :=
  closeGroup [] (by decide +kernel)
private theorem g117 : Group 5 [17895424] 5 ((alphabet 5).drop 13) 18035232 :=
  fork (a:=16777217) (tail:=(alphabet 5).drop 14) g118 g124
private theorem g130 : Group 5 [17895424,16781312] 4 ((alphabet 5).drop 17) 1253920 :=
  closeGroup [(3872,30,4),(3872,30,4),(3872,30,4),(3872,30,4),(3872,30,4),(3456,134,15),(3456,150,7),(3456,150,7),(3456,150,7),(3456,150,7)] (by decide +kernel)
private theorem g131 : Group 5 [17895424,16781312,1114112] 3 ((alphabet 5).drop 16) 139808 :=
  closeGroup [(2208,134,15),(2208,134,15),(2208,134,15),(2208,134,15),(2208,134,15),(2352,134,31),(18592,142,21),(18592,105,28),(18592,105,28),(18592,105,28),(18736,134,23),(18736,133,31),(18736,131,31),(26928,97,27)] (by decide +kernel)
private theorem g129 : Group 5 [17895424,16781312] 4 ((alphabet 5).drop 16) 1253920 :=
  fork (a:=1114112) (tail:=(alphabet 5).drop 17) g130 g131
private theorem g132 : Group 5 [17895424,16781312,1118208] 3 ((alphabet 5).drop 15) 135712 :=
  closeGroup [(192,134,7),(16576,134,23),(16576,105,24),(16576,105,24),(24768,105,24),(10640,134,15),(2448,134,15),(10640,134,15),(2448,134,15),(10640,134,15),(18832,134,23),(18832,133,31),(18832,131,31),(27024,134,15)] (by decide +kernel)
private theorem g128 : Group 5 [17895424,16781312] 4 ((alphabet 5).drop 15) 1253920 :=
  fork (a:=1118208) (tail:=(alphabet 5).drop 16) g129 g132
private theorem g127 : Group 5 [17895424,16781312] 4 ((alphabet 5).drop 14) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g128 L m
private theorem g126 : Group 5 [17895424,16781312] 4 ((alphabet 5).drop 13) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g127 L m
private theorem g125 : Group 5 [17895424,16781312] 4 ((alphabet 5).drop 12) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g126 L m
private theorem g116 : Group 5 [17895424] 5 ((alphabet 5).drop 12) 18035232 :=
  fork (a:=16781312) (tail:=(alphabet 5).drop 13) g117 g125
private theorem g140 : Group 5 [17895424,16842752] 4 ((alphabet 5).drop 18) 1192480 :=
  closeGroup [(3872,30,4),(3872,30,4),(3872,30,4),(3872,30,4),(3872,30,4)] (by decide +kernel)
private theorem g141 : Group 5 [17895424,16842752,1052672] 3 ((alphabet 5).drop 17) 139808 :=
  closeGroup [(1312,134,15),(1312,134,15),(1312,134,15),(1312,134,15),(1312,134,15),(2352,134,31),(17696,142,19),(17696,105,26),(17696,105,26),(17696,105,26),(18736,134,23),(18736,133,31),(18736,131,31),(26928,97,27)] (by decide +kernel)
private theorem g139 : Group 5 [17895424,16842752] 4 ((alphabet 5).drop 17) 1192480 :=
  fork (a:=1052672) (tail:=(alphabet 5).drop 18) g140 g141
private theorem g142 : Group 5 [17895424,16842752,1114112] 3 ((alphabet 5).drop 16) 78368 :=
  closeGroup [(3456,134,15),(3456,142,7),(3456,142,7),(3456,142,7),(3456,142,7)] (by decide +kernel)
private theorem g138 : Group 5 [17895424,16842752] 4 ((alphabet 5).drop 16) 1192480 :=
  fork (a:=1114112) (tail:=(alphabet 5).drop 17) g139 g142
private theorem g143 : Group 5 [17895424,16842752,1118208] 3 ((alphabet 5).drop 15) 74272 :=
  closeGroup [(12672,134,15),(8576,134,15),(8576,134,15),(384,134,7),(8576,120,24),(10640,134,15),(2448,134,15),(10640,134,15),(2448,134,15),(10640,134,15),(18832,134,23),(18832,133,31),(18832,131,31),(27024,134,15)] (by decide +kernel)
private theorem g137 : Group 5 [17895424,16842752] 4 ((alphabet 5).drop 15) 1192480 :=
  fork (a:=1118208) (tail:=(alphabet 5).drop 16) g138 g143
private theorem g136 : Group 5 [17895424,16842752] 4 ((alphabet 5).drop 14) 1192480 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 1192480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g137 L m
private theorem g135 : Group 5 [17895424,16842752] 4 ((alphabet 5).drop 13) 1192480 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 1192480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g136 L m
private theorem g134 : Group 5 [17895424,16842752] 4 ((alphabet 5).drop 12) 1192480 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 1192480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g135 L m
private theorem g133 : Group 5 [17895424,16842752] 4 ((alphabet 5).drop 11) 1192480 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 1192480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g134 L m
private theorem g115 : Group 5 [17895424] 5 ((alphabet 5).drop 11) 18035232 :=
  fork (a:=16842752) (tail:=(alphabet 5).drop 12) g116 g133
private theorem g152 : Group 5 [17895424,16846848] 4 ((alphabet 5).drop 18) 1188384 :=
  closeGroup [(3616,30,4),(3616,30,4),(3616,30,4),(3616,30,4),(3616,30,4),(3888,30,5),(20000,30,4),(20000,30,4),(20000,30,4),(20000,30,4),(20272,134,23),(20272,30,5),(20272,30,5),(28464,97,27)] (by decide +kernel)
private theorem g153 : Group 5 [17895424,16846848,1052672] 3 ((alphabet 5).drop 17) 135712 :=
  closeGroup [(1536,134,7),(17920,134,23),(17920,105,24),(17920,105,24),(26112,105,24),(11536,134,15),(3344,134,15),(11536,134,15),(3344,134,15),(11536,134,15),(19728,134,23),(19728,133,31),(19728,131,31),(27920,134,15)] (by decide +kernel)
private theorem g151 : Group 5 [17895424,16846848] 4 ((alphabet 5).drop 17) 1188384 :=
  fork (a:=1052672) (tail:=(alphabet 5).drop 18) g152 g153
private theorem g154 : Group 5 [17895424,16846848,1114112] 3 ((alphabet 5).drop 16) 74272 :=
  closeGroup [(15360,134,15),(11264,134,15),(11264,134,15),(3072,134,7),(11264,120,24),(11536,134,15),(3344,134,15),(11536,134,15),(3344,134,15),(11536,134,15),(19728,134,23),(19728,133,31),(19728,131,31),(27920,134,15)] (by decide +kernel)
private theorem g150 : Group 5 [17895424,16846848] 4 ((alphabet 5).drop 16) 1188384 :=
  fork (a:=1114112) (tail:=(alphabet 5).drop 17) g151 g154
private theorem g155 : Group 5 [17895424,16846848,1118208] 3 ((alphabet 5).drop 15) 70176 :=
  closeGroup [(14608,134,15),(6416,134,15),(10512,134,15),(6416,134,15),(10512,134,15),(22800,134,23),(18704,134,23),(18704,134,23),(26896,134,7),(15768,134,15),(11672,134,15),(11672,134,15),(19864,134,7),(28056,134,15)] (by decide +kernel)
private theorem g149 : Group 5 [17895424,16846848] 4 ((alphabet 5).drop 15) 1188384 :=
  fork (a:=1118208) (tail:=(alphabet 5).drop 16) g150 g155
private theorem g148 : Group 5 [17895424,16846848] 4 ((alphabet 5).drop 14) 1188384 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 1188384 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g149 L m
private theorem g147 : Group 5 [17895424,16846848] 4 ((alphabet 5).drop 13) 1188384 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 1188384 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g148 L m
private theorem g146 : Group 5 [17895424,16846848] 4 ((alphabet 5).drop 12) 1188384 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 1188384 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g147 L m
private theorem g145 : Group 5 [17895424,16846848] 4 ((alphabet 5).drop 11) 1188384 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 1188384 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g146 L m
private theorem g144 : Group 5 [17895424,16846848] 4 ((alphabet 5).drop 10) 1188384 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 5).drop 11) 1188384 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g145 L m
private theorem g114 : Group 5 [17895424] 5 ((alphabet 5).drop 10) 18035232 :=
  fork (a:=16846848) (tail:=(alphabet 5).drop 11) g115 g144
private theorem g168 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 21) 209440 :=
  closeGroup [(480,30,2),(480,30,2),(480,30,2),(480,30,2),(480,30,2),(480,30,2),(16864,30,2),(16864,30,2),(16864,30,2),(16864,30,2),(16880,30,3),(25072,30,3),(480,30,2),(10736,30,3)] (by decide +kernel)
private theorem g169 : Group 5 [17895424,17825792,69904] 3 ((alphabet 5).drop 20) 139536 :=
  closeGroup [(16864,30,2),(16864,30,2),(16864,30,2),(16864,30,2),(25072,30,3),(16864,30,2),(16864,30,2),(25072,30,3),(16864,30,2),(16864,30,2),(25072,30,3),(27120,97,29),(16864,30,2),(27120,97,29)] (by decide +kernel)
private theorem g167 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 20) 209440 :=
  fork (a:=69904) (tail:=(alphabet 5).drop 21) g168 g169
private theorem g166 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 19) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 5).drop 20) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g167 L m
private theorem g165 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 18) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 5).drop 19) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g166 L m
private theorem g164 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 17) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 5).drop 18) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g165 L m
private theorem g163 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 16) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 5).drop 17) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g164 L m
private theorem g162 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 15) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 5).drop 16) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g163 L m
private theorem g161 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 14) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g162 L m
private theorem g160 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 13) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g161 L m
private theorem g159 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 12) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g160 L m
private theorem g158 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 11) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g159 L m
private theorem g157 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 10) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 5).drop 11) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g158 L m
private theorem g156 : Group 5 [17895424,17825792] 4 ((alphabet 5).drop 9) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (17825792::(alphabet 5).drop 10) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g157 L m
private theorem g113 : Group 5 [17895424] 5 ((alphabet 5).drop 9) 18035232 :=
  fork (a:=17825792) (tail:=(alphabet 5).drop 10) g114 g156
private theorem g170 : Group 5 [17895424,17825793] 4 ((alphabet 5).drop 8) 209439 :=
  closeGroup [] (by decide +kernel)
private theorem g112 : Group 5 [17895424] 5 ((alphabet 5).drop 8) 18035232 :=
  fork (a:=17825793) (tail:=(alphabet 5).drop 9) g113 g170
private theorem g186 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 22) 205344 :=
  closeGroup [(192,30,2),(16576,134,23),(16576,105,24),(16576,105,24),(24768,105,24),(10640,134,15),(16576,30,2),(16576,105,28),(24768,105,28),(16576,105,28),(24768,105,28),(8592,134,15),(10640,134,15),(10640,133,15)] (by decide +kernel)
private theorem g187 : Group 5 [17895424,17829888,69888] 3 ((alphabet 5).drop 21) 135456 :=
  closeGroup [(16576,30,2),(24768,105,28),(8384,105,28),(16576,105,28),(24768,105,28),(8592,134,15),(10640,134,15),(16784,134,31),(24976,133,31),(18832,131,31),(27024,97,29),(10640,131,15)] (by decide +kernel)
private theorem g185 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 21) 205344 :=
  fork (a:=69888) (tail:=(alphabet 5).drop 22) g186 g187
private theorem g188 : Group 5 [17895424,17829888,69904] 3 ((alphabet 5).drop 20) 135440 :=
  closeGroup [(24768,30,2),(24768,105,28),(24768,105,28),(24768,105,28),(24768,105,28),(24976,134,27),(24976,133,31),(24976,131,31),(27024,97,29),(24976,133,31),(27024,97,29),(24976,131,31),(27024,97,29),(27024,97,29)] (by decide +kernel)
private theorem g184 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 20) 205344 :=
  fork (a:=69904) (tail:=(alphabet 5).drop 21) g185 g188
private theorem g183 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 19) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 5).drop 20) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g184 L m
private theorem g182 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 18) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 5).drop 19) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g183 L m
private theorem g181 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 17) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 5).drop 18) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g182 L m
private theorem g180 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 16) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 5).drop 17) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g181 L m
private theorem g179 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 15) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 5).drop 16) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g180 L m
private theorem g178 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 14) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g179 L m
private theorem g177 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 13) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g178 L m
private theorem g176 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 12) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g177 L m
private theorem g175 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 11) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g176 L m
private theorem g174 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 10) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 5).drop 11) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g175 L m
private theorem g173 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 9) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (17825792::(alphabet 5).drop 10) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g174 L m
private theorem g172 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 8) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (17825793::(alphabet 5).drop 9) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g173 L m
private theorem g171 : Group 5 [17895424,17829888] 4 ((alphabet 5).drop 7) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (17829888::(alphabet 5).drop 8) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g172 L m
private theorem g111 : Group 5 [17895424] 5 ((alphabet 5).drop 7) 18035232 :=
  fork (a:=17829888) (tail:=(alphabet 5).drop 8) g112 g171
private theorem g205 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 22) 143904 :=
  closeGroup [(12672,134,15),(8576,134,15),(8576,134,15),(384,30,2),(8576,120,24),(10640,134,15),(12672,142,11),(12672,142,11),(8576,142,11),(8576,142,11),(8576,30,2),(8592,134,15),(10640,134,15),(10640,133,15)] (by decide +kernel)
private theorem g206 : Group 5 [17895424,17891328,69888] 3 ((alphabet 5).drop 21) 74016 :=
  closeGroup [(12672,142,11),(4480,142,11),(8576,142,11),(12672,142,11),(8576,30,2),(8592,134,15),(10640,134,15),(16784,134,31),(24976,133,31),(18832,131,31),(27024,97,29),(10640,131,15)] (by decide +kernel)
private theorem g204 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 21) 143904 :=
  fork (a:=69888) (tail:=(alphabet 5).drop 22) g205 g206
private theorem g207 : Group 5 [17895424,17891328,69904] 3 ((alphabet 5).drop 20) 74000 :=
  closeGroup [(12672,142,11),(12672,142,11),(12672,142,11),(12672,142,11),(12672,30,2),(24976,134,27),(24976,133,31),(24976,131,31),(27024,97,29),(24976,133,31),(27024,97,29),(24976,131,31),(27024,97,29),(27024,97,29)] (by decide +kernel)
private theorem g203 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 20) 143904 :=
  fork (a:=69904) (tail:=(alphabet 5).drop 21) g204 g207
private theorem g202 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 19) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 5).drop 20) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g203 L m
private theorem g201 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 18) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 5).drop 19) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g202 L m
private theorem g200 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 17) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 5).drop 18) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g201 L m
private theorem g199 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 16) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 5).drop 17) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g200 L m
private theorem g198 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 15) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 5).drop 16) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g199 L m
private theorem g197 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 14) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g198 L m
private theorem g196 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 13) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g197 L m
private theorem g195 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 12) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g196 L m
private theorem g194 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 11) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g195 L m
private theorem g193 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 10) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 5).drop 11) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g194 L m
private theorem g192 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 9) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (17825792::(alphabet 5).drop 10) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g193 L m
private theorem g191 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 8) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (17825793::(alphabet 5).drop 9) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g192 L m
private theorem g190 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 7) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (17829888::(alphabet 5).drop 8) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g191 L m
private theorem g189 : Group 5 [17895424,17891328] 4 ((alphabet 5).drop 6) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (17891328::(alphabet 5).drop 7) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g190 L m
private theorem g110 : Group 5 [17895424] 5 ((alphabet 5).drop 6) 18035232 :=
  fork (a:=17891328) (tail:=(alphabet 5).drop 7) g111 g189
private theorem g227 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 24) 139808 :=
  closeGroup [(15360,134,15),(14336,134,15),(15360,105,12),(14336,134,15),(6144,105,12),(10240,105,28),(15360,105,12),(12288,134,11),(14336,120,20),(14336,105,12),(14336,105,12),(15360,105,12)] (by decide +kernel)
private theorem g228 : Group 5 [17895424,17895424,69632] 3 ((alphabet 5).drop 23) 70176 :=
  closeGroup [(14608,134,15),(6416,134,15),(10512,134,15),(6416,134,15),(10512,134,15),(22800,134,23),(18704,134,23),(18704,134,23),(26896,134,7),(15768,134,15)] (by decide +kernel)
private theorem g226 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 23) 139808 :=
  fork (a:=69632) (tail:=(alphabet 5).drop 24) g227 g228
private theorem g229 : Group 5 [17895424,17895424,69648] 3 ((alphabet 5).drop 22) 70160 :=
  closeGroup [(12560,134,15),(14608,134,15),(14608,133,15),(20752,134,23),(22800,133,23),(24848,131,31),(26896,134,15),(22800,134,23),(26896,134,23),(14744,134,15),(15768,133,15)] (by decide +kernel)
private theorem g225 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 22) 139808 :=
  fork (a:=69648) (tail:=(alphabet 5).drop 23) g226 g229
private theorem g230 : Group 5 [17895424,17895424,69888] 3 ((alphabet 5).drop 21) 69920 :=
  closeGroup [(12560,134,15),(14608,134,15),(20752,134,23),(24848,133,31),(22800,131,23),(26896,134,15),(14608,131,15),(22800,134,23),(26896,134,23),(14744,134,15),(22936,134,15),(27032,134,15),(15768,131,15)] (by decide +kernel)
private theorem g224 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 21) 139808 :=
  fork (a:=69888) (tail:=(alphabet 5).drop 22) g225 g230
private theorem g231 : Group 5 [17895424,17895424,69904] 3 ((alphabet 5).drop 20) 69904 :=
  closeGroup [(28944,134,27),(28944,133,31),(28944,131,31),(30992,134,15),(28944,133,31),(30992,97,31),(28944,131,31),(30992,97,31),(30992,134,23),(29080,134,11),(31128,134,15),(31128,133,15),(31128,131,15),(32152,97,15)] (by decide +kernel)
private theorem g223 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 20) 139808 :=
  fork (a:=69904) (tail:=(alphabet 5).drop 21) g224 g231
private theorem g222 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 19) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 5).drop 20) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g223 L m
private theorem g221 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 18) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 5).drop 19) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g222 L m
private theorem g220 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 17) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 5).drop 18) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g221 L m
private theorem g219 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 16) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 5).drop 17) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g220 L m
private theorem g218 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 15) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 5).drop 16) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g219 L m
private theorem g217 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 14) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 5).drop 15) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g218 L m
private theorem g216 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 13) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 5).drop 14) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g217 L m
private theorem g215 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 12) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 5).drop 13) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g216 L m
private theorem g214 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 11) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 5).drop 12) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g215 L m
private theorem g213 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 10) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 5).drop 11) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g214 L m
private theorem g212 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 9) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (17825792::(alphabet 5).drop 10) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g213 L m
private theorem g211 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 8) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (17825793::(alphabet 5).drop 9) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g212 L m
private theorem g210 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 7) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (17829888::(alphabet 5).drop 8) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g211 L m
private theorem g209 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 6) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (17891328::(alphabet 5).drop 7) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g210 L m
private theorem g208 : Group 5 [17895424,17895424] 4 ((alphabet 5).drop 5) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (17895424::(alphabet 5).drop 6) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g209 L m
private theorem g109 : Group 5 [17895424] 5 ((alphabet 5).drop 5) 18035232 :=
  fork (a:=17895424) (tail:=(alphabet 5).drop 6) g110 g208
private theorem g6 : Group 5 [] 6 ((alphabet 5).drop 5) 35930656 :=
  fork (a:=17895424) (tail:=(alphabet 5).drop 6) g7 g109
private theorem g5 : Group 5 [] 6 ((alphabet 5).drop 4) 35930656 := by
  intro L m; change L∈TraceBags15.bags 6 (268435456::(alphabet 5).drop 5) 35930656 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g6 L m
private theorem g4 : Group 5 [] 6 ((alphabet 5).drop 3) 35930656 := by
  intro L m; change L∈TraceBags15.bags 6 (268435457::(alphabet 5).drop 4) 35930656 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g5 L m
private theorem g3 : Group 5 [] 6 ((alphabet 5).drop 2) 35930656 := by
  intro L m; change L∈TraceBags15.bags 6 (268435472::(alphabet 5).drop 3) 35930656 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g4 L m
private theorem g2 : Group 5 [] 6 ((alphabet 5).drop 1) 35930656 := by
  intro L m; change L∈TraceBags15.bags 6 (268435712::(alphabet 5).drop 2) 35930656 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g3 L m
private theorem g1 : Group 5 [] 6 ((alphabet 5).drop 0) 35930656 := by
  intro L m; change L∈TraceBags15.bags 6 (268435728::(alphabet 5).drop 1) 35930656 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g2 L m
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 6 (alphabet 5) (target 5)) : Good 5 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.PairCutForm14_5
