import NinePalette15
namespace Erdos23AdjacentNine.NineCutForm2
open NinePalette15
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g6 : Group 2 [] 8 ((alphabet 2).drop 5) 35931200 :=
  closeGroup [] (by decide +kernel)
private theorem g8 : Group 2 [16777216] 7 ((alphabet 2).drop 5) 19153984 :=
  closeGroup [] (by decide +kernel)
private theorem g11 : Group 2 [16777216,16777216] 6 ((alphabet 2).drop 6) 2376768 :=
  closeGroup [(4186110,30,15),(4071422,30,11),(3350526,30,3),(4071422,30,11),(1187838,30,3),(2236414,30,3),(3350526,30,3)] (by decide +kernel)
private theorem g12 : Group 2 [16777216,16777216,1118208] 5 ((alphabet 2).drop 5) 1258560 :=
  closeGroup [(3940350,30,11),(4071422,30,11),(1581054,30,3),(3284990,30,3),(3153918,30,3),(3284990,30,3),(8190,30,3),(2236414,30,3),(3350526,30,3)] (by decide +kernel)
private theorem g10 : Group 2 [16777216,16777216] 6 ((alphabet 2).drop 5) 2376768 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g11 g12
private theorem g9 : Group 2 [16777216,16777216] 6 ((alphabet 2).drop 4) 2376768 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376768 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g10 L m
private theorem g7 : Group 2 [16777216] 7 ((alphabet 2).drop 4) 19153984 :=
  fork (a:=16777216) (tail:=(alphabet 2).drop 5) g8 g9
private theorem g5 : Group 2 [] 8 ((alphabet 2).drop 4) 35931200 :=
  fork (a:=16777216) (tail:=(alphabet 2).drop 5) g6 g7
private theorem g15 : Group 2 [16777217] 7 ((alphabet 2).drop 5) 19153983 :=
  closeGroup [] (by decide +kernel)
private theorem g18 : Group 2 [16777217,16777216] 6 ((alphabet 2).drop 6) 2376767 :=
  closeGroup [] (by decide +kernel)
private theorem g19 : Group 2 [16777217,16777216,1118208] 5 ((alphabet 2).drop 5) 1258559 :=
  closeGroup [] (by decide +kernel)
private theorem g17 : Group 2 [16777217,16777216] 6 ((alphabet 2).drop 5) 2376767 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g18 g19
private theorem g16 : Group 2 [16777217,16777216] 6 ((alphabet 2).drop 4) 2376767 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376767 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g17 L m
private theorem g14 : Group 2 [16777217] 7 ((alphabet 2).drop 4) 19153983 :=
  fork (a:=16777216) (tail:=(alphabet 2).drop 5) g15 g16
private theorem g23 : Group 2 [16777217,16777217] 6 ((alphabet 2).drop 6) 2376766 :=
  closeGroup [] (by decide +kernel)
private theorem g24 : Group 2 [16777217,16777217,1118208] 5 ((alphabet 2).drop 5) 1258558 :=
  closeGroup [] (by decide +kernel)
private theorem g22 : Group 2 [16777217,16777217] 6 ((alphabet 2).drop 5) 2376766 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g23 g24
private theorem g21 : Group 2 [16777217,16777217] 6 ((alphabet 2).drop 4) 2376766 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376766 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g22 L m
private theorem g20 : Group 2 [16777217,16777217] 6 ((alphabet 2).drop 3) 2376766 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376766 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g21 L m
private theorem g13 : Group 2 [16777217] 7 ((alphabet 2).drop 3) 19153983 :=
  fork (a:=16777217) (tail:=(alphabet 2).drop 4) g14 g20
private theorem g4 : Group 2 [] 8 ((alphabet 2).drop 3) 35931200 :=
  fork (a:=16777217) (tail:=(alphabet 2).drop 4) g5 g13
private theorem g28 : Group 2 [16777232] 7 ((alphabet 2).drop 5) 19153968 :=
  closeGroup [] (by decide +kernel)
private theorem g31 : Group 2 [16777232,16777216] 6 ((alphabet 2).drop 6) 2376752 :=
  closeGroup [(4186054,30,14),(4071334,30,11),(4071366,30,11),(3350422,30,14),(3350470,30,14),(4071334,30,11),(4071366,30,11),(1187734,30,3),(1187750,30,3),(1187782,30,3),(2236326,30,3),(2236358,30,3),(3350422,30,14),(3350470,30,14)] (by decide +kernel)
private theorem g34 : Group 2 [16777232,16777216,1118208] 5 ((alphabet 2).drop 7) 1258544 :=
  closeGroup [(3940246,30,11),(3940262,30,11),(3940294,30,11),(4071334,30,11),(4071366,30,11),(1580942,30,3),(1580966,30,3),(1580998,30,3),(3284886,30,3),(3284902,30,3),(3284934,30,3)] (by decide +kernel)
private theorem g35 : Group 2 [16777232,16777216,1118208,1114112] 4 ((alphabet 2).drop 6) 144432 :=
  closeGroup [(3153806,30,3),(3153814,30,3),(3153862,30,3),(3284886,30,3),(3284902,30,3),(3284934,30,3)] (by decide +kernel)
private theorem g33 : Group 2 [16777232,16777216,1118208] 5 ((alphabet 2).drop 6) 1258544 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g34 g35
private theorem g36 : Group 2 [16777232,16777216,1118208,1118208] 4 ((alphabet 2).drop 5) 140336 :=
  closeGroup [(8086,30,3),(8134,30,3),(2236302,30,3),(2236310,30,3),(2236326,30,3),(2236358,30,3),(3350422,30,3),(3350470,30,3)] (by decide +kernel)
private theorem g32 : Group 2 [16777232,16777216,1118208] 5 ((alphabet 2).drop 5) 1258544 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g33 g36
private theorem g30 : Group 2 [16777232,16777216] 6 ((alphabet 2).drop 5) 2376752 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g31 g32
private theorem g29 : Group 2 [16777232,16777216] 6 ((alphabet 2).drop 4) 2376752 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376752 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g30 L m
private theorem g27 : Group 2 [16777232] 7 ((alphabet 2).drop 4) 19153968 :=
  fork (a:=16777216) (tail:=(alphabet 2).drop 5) g28 g29
private theorem g40 : Group 2 [16777232,16777217] 6 ((alphabet 2).drop 6) 2376751 :=
  closeGroup [] (by decide +kernel)
private theorem g41 : Group 2 [16777232,16777217,1118208] 5 ((alphabet 2).drop 5) 1258543 :=
  closeGroup [] (by decide +kernel)
private theorem g39 : Group 2 [16777232,16777217] 6 ((alphabet 2).drop 5) 2376751 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g40 g41
private theorem g38 : Group 2 [16777232,16777217] 6 ((alphabet 2).drop 4) 2376751 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376751 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g39 L m
private theorem g37 : Group 2 [16777232,16777217] 6 ((alphabet 2).drop 3) 2376751 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376751 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g38 L m
private theorem g26 : Group 2 [16777232] 7 ((alphabet 2).drop 3) 19153968 :=
  fork (a:=16777217) (tail:=(alphabet 2).drop 4) g27 g37
private theorem g47 : Group 2 [16777232,16777232] 6 ((alphabet 2).drop 7) 2376736 :=
  closeGroup [(4184550,30,12),(4066742,30,11),(4069862,30,11),(3344286,30,3),(3347926,30,3),(3348966,30,3)] (by decide +kernel)
private theorem g48 : Group 2 [16777232,16777232,1114112] 5 ((alphabet 2).drop 6) 1262624 :=
  closeGroup [(4066742,30,11),(4069862,30,11),(1181598,30,3),(1183158,30,3),(1185238,30,3),(2231734,67,124),(1186278,30,3),(2234854,30,3),(3344286,30,3),(3347926,30,3),(3348966,30,3)] (by decide +kernel)
private theorem g46 : Group 2 [16777232,16777232] 6 ((alphabet 2).drop 6) 2376736 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g47 g48
private theorem g51 : Group 2 [16777232,16777232,1118208] 5 ((alphabet 2).drop 7) 1258528 :=
  closeGroup [(3934110,30,11),(3935670,30,11),(3937750,30,11),(4066742,30,11),(3938790,30,11),(4069862,30,11),(1575854,30,3),(1577934,30,3),(3278750,67,124),(1576374,30,3),(1579494,30,3),(3280310,67,124),(3282390,30,3),(3283430,30,3)] (by decide +kernel)
private theorem g52 : Group 2 [16777232,16777232,1118208,1114112] 4 ((alphabet 2).drop 6) 144416 :=
  closeGroup [(3147678,30,3),(3150798,30,3),(3278750,67,124),(3151318,30,3),(3152358,30,3),(3280310,67,124),(3282390,30,3),(3283430,30,3)] (by decide +kernel)
private theorem g50 : Group 2 [16777232,16777232,1118208] 5 ((alphabet 2).drop 6) 1258528 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g51 g52
private theorem g53 : Group 2 [16777232,16777232,1118208,1118208] 4 ((alphabet 2).drop 5) 140320 :=
  closeGroup [(1950,30,3),(5590,30,3),(6630,30,3),(2230174,67,124),(2231214,67,124),(2233294,30,3),(3344286,67,60),(2231734,67,124),(2233814,30,3),(2234854,30,3),(3347926,60,67),(3348966,30,3)] (by decide +kernel)
private theorem g49 : Group 2 [16777232,16777232,1118208] 5 ((alphabet 2).drop 5) 1258528 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g50 g53
private theorem g45 : Group 2 [16777232,16777232] 6 ((alphabet 2).drop 5) 2376736 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g46 g49
private theorem g44 : Group 2 [16777232,16777232] 6 ((alphabet 2).drop 4) 2376736 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376736 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g45 L m
private theorem g43 : Group 2 [16777232,16777232] 6 ((alphabet 2).drop 3) 2376736 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376736 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g44 L m
private theorem g42 : Group 2 [16777232,16777232] 6 ((alphabet 2).drop 2) 2376736 := by
  intro L m; change L∈TraceBags15.bags 6 (16777232::(alphabet 2).drop 3) 2376736 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g43 L m
private theorem g25 : Group 2 [16777232] 7 ((alphabet 2).drop 2) 19153968 :=
  fork (a:=16777232) (tail:=(alphabet 2).drop 3) g26 g42
private theorem g3 : Group 2 [] 8 ((alphabet 2).drop 2) 35931200 :=
  fork (a:=16777232) (tail:=(alphabet 2).drop 3) g4 g25
private theorem g58 : Group 2 [16777472] 7 ((alphabet 2).drop 5) 19153728 :=
  closeGroup [] (by decide +kernel)
private theorem g61 : Group 2 [16777472,16777216] 6 ((alphabet 2).drop 6) 2376512 :=
  closeGroup [(4186054,30,14),(4071334,30,11),(4071366,30,11),(3350422,30,14),(3350470,30,14),(4071334,30,11),(4071366,30,11),(1187734,30,3),(1187750,30,3),(1187782,30,3),(2236326,30,3),(2236358,30,3),(3350422,30,14),(3350470,30,14)] (by decide +kernel)
private theorem g64 : Group 2 [16777472,16777216,1118208] 5 ((alphabet 2).drop 7) 1258304 :=
  closeGroup [(3940246,30,11),(3940262,30,11),(3940294,30,11),(4071334,30,11),(4071366,30,11),(1580942,30,3),(1580966,30,3),(1580998,30,3),(3284886,30,3),(3284902,30,3),(3284934,30,3)] (by decide +kernel)
private theorem g65 : Group 2 [16777472,16777216,1118208,1114112] 4 ((alphabet 2).drop 6) 144192 :=
  closeGroup [(3153806,30,3),(3153814,30,3),(3153862,30,3),(3284886,30,3),(3284902,30,3),(3284934,30,3)] (by decide +kernel)
private theorem g63 : Group 2 [16777472,16777216,1118208] 5 ((alphabet 2).drop 6) 1258304 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g64 g65
private theorem g66 : Group 2 [16777472,16777216,1118208,1118208] 4 ((alphabet 2).drop 5) 140096 :=
  closeGroup [(8086,30,3),(8134,30,3),(2236302,30,3),(2236310,30,3),(2236326,30,3),(2236358,30,3),(3350422,30,3),(3350470,30,3)] (by decide +kernel)
private theorem g62 : Group 2 [16777472,16777216,1118208] 5 ((alphabet 2).drop 5) 1258304 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g63 g66
private theorem g60 : Group 2 [16777472,16777216] 6 ((alphabet 2).drop 5) 2376512 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g61 g62
private theorem g59 : Group 2 [16777472,16777216] 6 ((alphabet 2).drop 4) 2376512 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376512 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g60 L m
private theorem g57 : Group 2 [16777472] 7 ((alphabet 2).drop 4) 19153728 :=
  fork (a:=16777216) (tail:=(alphabet 2).drop 5) g58 g59
private theorem g70 : Group 2 [16777472,16777217] 6 ((alphabet 2).drop 6) 2376511 :=
  closeGroup [] (by decide +kernel)
private theorem g71 : Group 2 [16777472,16777217,1118208] 5 ((alphabet 2).drop 5) 1258303 :=
  closeGroup [] (by decide +kernel)
private theorem g69 : Group 2 [16777472,16777217] 6 ((alphabet 2).drop 5) 2376511 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g70 g71
private theorem g68 : Group 2 [16777472,16777217] 6 ((alphabet 2).drop 4) 2376511 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376511 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g69 L m
private theorem g67 : Group 2 [16777472,16777217] 6 ((alphabet 2).drop 3) 2376511 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376511 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g68 L m
private theorem g56 : Group 2 [16777472] 7 ((alphabet 2).drop 3) 19153728 :=
  fork (a:=16777217) (tail:=(alphabet 2).drop 4) g57 g67
private theorem g77 : Group 2 [16777472,16777232] 6 ((alphabet 2).drop 7) 2376496 :=
  closeGroup [(4180422,30,12),(4182470,30,12),(4064678,30,12),(4065702,30,12),(4067750,30,12),(4065734,30,12),(4067782,30,12),(3343254,30,12),(3343766,86,44),(3346838,30,12),(3343814,30,12),(3344838,30,12),(3346886,30,12)] (by decide +kernel)
private theorem g80 : Group 2 [16777472,16777232,1114112] 5 ((alphabet 2).drop 8) 1262384 :=
  closeGroup [(4064678,30,12),(4065702,30,12),(4067750,30,12),(4065734,30,12),(4067782,30,12)] (by decide +kernel)
private theorem g85 : Group 2 [16777472,16777232,1114112,1052672] 4 ((alphabet 2).drop 11) 209712 :=
  closeGroup [(1180566,30,3)] (by decide +kernel)
private theorem g86 : Group 2 [16777472,16777232,1114112,1052672,69904] 3 ((alphabet 2).drop 10) 139808 :=
  closeGroup [(1181078,30,3),(1182102,30,3),(1184150,30,3),(1181094,30,3),(1181126,30,3),(2229670,30,3),(135399846,30,3),(135401894,30,3),(135399878,30,3),(135401926,30,3),(136448422,30,3),(136450470,30,3),(136448454,30,3),(220336582,33,115)] (by decide +kernel)
private theorem g84 : Group 2 [16777472,16777232,1114112,1052672] 4 ((alphabet 2).drop 10) 209712 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g85 g86
private theorem g83 : Group 2 [16777472,16777232,1114112,1052672] 4 ((alphabet 2).drop 9) 209712 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g84 L m
private theorem g82 : Group 2 [16777472,16777232,1114112,1052672] 4 ((alphabet 2).drop 8) 209712 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g83 L m
private theorem g81 : Group 2 [16777472,16777232,1114112,1052672] 4 ((alphabet 2).drop 7) 209712 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g82 L m
private theorem g79 : Group 2 [16777472,16777232,1114112] 5 ((alphabet 2).drop 7) 1262384 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g80 g81
private theorem g87 : Group 2 [16777472,16777232,1114112,1114112] 4 ((alphabet 2).drop 6) 148272 :=
  closeGroup [(3343254,30,12),(3343766,78,44),(3346838,30,12),(3343814,30,12),(3344838,30,12),(3346886,30,12)] (by decide +kernel)
private theorem g78 : Group 2 [16777472,16777232,1114112] 5 ((alphabet 2).drop 6) 1262384 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g79 g87
private theorem g76 : Group 2 [16777472,16777232] 6 ((alphabet 2).drop 6) 2376496 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g77 g78
private theorem g93 : Group 2 [16777472,16777232,1118208] 5 ((alphabet 2).drop 10) 1258288 :=
  closeGroup [] (by decide +kernel)
private theorem g96 : Group 2 [16777472,16777232,1118208,1048576] 4 ((alphabet 2).drop 11) 209712 :=
  closeGroup [(3933078,30,11)] (by decide +kernel)
private theorem g97 : Group 2 [16777472,16777232,1118208,1048576,69904] 3 ((alphabet 2).drop 10) 139808 :=
  closeGroup [(3933590,30,11),(3934614,30,11),(3936662,30,11),(3933606,30,11),(3933638,30,11),(4064678,30,11),(138152358,30,11),(138154406,30,11),(138152390,30,11),(138154438,30,11),(138283430,30,11),(138285478,30,11),(138283462,30,11),(222171590,33,119)] (by decide +kernel)
private theorem g95 : Group 2 [16777472,16777232,1118208,1048576] 4 ((alphabet 2).drop 10) 209712 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g96 g97
private theorem g94 : Group 2 [16777472,16777232,1118208,1048576] 4 ((alphabet 2).drop 9) 209712 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g95 L m
private theorem g92 : Group 2 [16777472,16777232,1118208] 5 ((alphabet 2).drop 9) 1258288 :=
  fork (a:=1048576) (tail:=(alphabet 2).drop 10) g93 g94
private theorem g98 : Group 2 [16777472,16777232,1118208,1048577] 4 ((alphabet 2).drop 8) 209711 :=
  closeGroup [] (by decide +kernel)
private theorem g91 : Group 2 [16777472,16777232,1118208] 5 ((alphabet 2).drop 8) 1258288 :=
  fork (a:=1048577) (tail:=(alphabet 2).drop 9) g92 g98
private theorem g103 : Group 2 [16777472,16777232,1118208,1052672] 4 ((alphabet 2).drop 11) 205616 :=
  closeGroup [(1573774,30,3),(1575310,30,3),(1577358,30,3),(1573798,30,3),(1573830,30,3),(3277718,70,60)] (by decide +kernel)
private theorem g104 : Group 2 [16777472,16777232,1118208,1052672,69904] 3 ((alphabet 2).drop 10) 135712 :=
  closeGroup [(1574310,30,3),(135793062,30,3),(135795110,30,3),(135793094,30,3),(202904006,41,115),(70387094,70,44),(3279254,30,3),(70390166,30,3),(3278246,30,3),(70387142,30,3),(137496998,30,3),(137499046,30,3),(137497030,30,3),(221385158,33,119)] (by decide +kernel)
private theorem g102 : Group 2 [16777472,16777232,1118208,1052672] 4 ((alphabet 2).drop 10) 205616 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g103 g104
private theorem g101 : Group 2 [16777472,16777232,1118208,1052672] 4 ((alphabet 2).drop 9) 205616 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 205616 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g102 L m
private theorem g100 : Group 2 [16777472,16777232,1118208,1052672] 4 ((alphabet 2).drop 8) 205616 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 205616 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g101 L m
private theorem g99 : Group 2 [16777472,16777232,1118208,1052672] 4 ((alphabet 2).drop 7) 205616 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 205616 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g100 L m
private theorem g90 : Group 2 [16777472,16777232,1118208] 5 ((alphabet 2).drop 7) 1258288 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g91 g99
private theorem g110 : Group 2 [16777472,16777232,1118208,1114112] 4 ((alphabet 2).drop 11) 144176 :=
  closeGroup [(3146638,30,3),(3147150,30,3),(3150222,30,3),(3146646,30,3),(3146694,30,3),(3277718,70,60)] (by decide +kernel)
private theorem g111 : Group 2 [16777472,16777232,1118208,1114112,69904] 3 ((alphabet 2).drop 10) 74272 :=
  closeGroup [(103810454,78,44),(70259094,30,3),(70256070,30,3),(3148230,30,3),(70259142,30,3),(70387094,70,44),(3279254,30,3),(70390166,30,3),(3278246,30,3),(70387142,30,3),(137496998,30,3),(137499046,30,3),(137497030,30,3),(221385158,33,119)] (by decide +kernel)
private theorem g109 : Group 2 [16777472,16777232,1118208,1114112] 4 ((alphabet 2).drop 10) 144176 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g110 g111
private theorem g108 : Group 2 [16777472,16777232,1118208,1114112] 4 ((alphabet 2).drop 9) 144176 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 144176 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g109 L m
private theorem g107 : Group 2 [16777472,16777232,1118208,1114112] 4 ((alphabet 2).drop 8) 144176 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 144176 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g108 L m
private theorem g106 : Group 2 [16777472,16777232,1118208,1114112] 4 ((alphabet 2).drop 7) 144176 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 144176 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g107 L m
private theorem g105 : Group 2 [16777472,16777232,1118208,1114112] 4 ((alphabet 2).drop 6) 144176 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 144176 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g106 L m
private theorem g89 : Group 2 [16777472,16777232,1118208] 5 ((alphabet 2).drop 6) 1258288 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g90 g105
private theorem g118 : Group 2 [16777472,16777232,1118208,1118208] 4 ((alphabet 2).drop 11) 140080 :=
  closeGroup [(918,30,3),(100664726,30,3),(67113366,30,3),(67110342,30,3),(2502,30,3),(83890630,30,3),(19006350,70,28),(2229646,30,3),(2230670,30,3),(19009934,30,3),(2229142,30,3),(2229158,30,3),(19006406,30,3),(3343254,70,60)] (by decide +kernel)
private theorem g119 : Group 2 [16777472,16777232,1118208,1118208,69904] 3 ((alphabet 2).drop 10) 70176 :=
  closeGroup [(102892950,70,44),(35785110,30,3),(69341590,30,3),(35784102,30,3),(69338566,30,3),(170002854,70,76),(136450470,30,3),(136448454,30,3),(220336582,65,124),(104007062,70,44),(70455702,69,60),(70452678,67,60),(137562566,30,3),(221450694,65,124)] (by decide +kernel)
private theorem g117 : Group 2 [16777472,16777232,1118208,1118208] 4 ((alphabet 2).drop 10) 140080 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g118 g119
private theorem g116 : Group 2 [16777472,16777232,1118208,1118208] 4 ((alphabet 2).drop 9) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g117 L m
private theorem g115 : Group 2 [16777472,16777232,1118208,1118208] 4 ((alphabet 2).drop 8) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g116 L m
private theorem g114 : Group 2 [16777472,16777232,1118208,1118208] 4 ((alphabet 2).drop 7) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g115 L m
private theorem g113 : Group 2 [16777472,16777232,1118208,1118208] 4 ((alphabet 2).drop 6) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g114 L m
private theorem g112 : Group 2 [16777472,16777232,1118208,1118208] 4 ((alphabet 2).drop 5) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 2).drop 6) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g113 L m
private theorem g88 : Group 2 [16777472,16777232,1118208] 5 ((alphabet 2).drop 5) 1258288 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g89 g112
private theorem g75 : Group 2 [16777472,16777232] 6 ((alphabet 2).drop 5) 2376496 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g76 g88
private theorem g74 : Group 2 [16777472,16777232] 6 ((alphabet 2).drop 4) 2376496 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376496 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g75 L m
private theorem g73 : Group 2 [16777472,16777232] 6 ((alphabet 2).drop 3) 2376496 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376496 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g74 L m
private theorem g72 : Group 2 [16777472,16777232] 6 ((alphabet 2).drop 2) 2376496 := by
  intro L m; change L∈TraceBags15.bags 6 (16777232::(alphabet 2).drop 3) 2376496 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g73 L m
private theorem g55 : Group 2 [16777472] 7 ((alphabet 2).drop 2) 19153728 :=
  fork (a:=16777232) (tail:=(alphabet 2).drop 3) g56 g72
private theorem g126 : Group 2 [16777472,16777472] 6 ((alphabet 2).drop 7) 2376256 :=
  closeGroup [(4184550,30,12),(4066742,30,11),(4069862,30,11),(3344286,30,3),(3347926,30,3),(3348966,30,3)] (by decide +kernel)
private theorem g127 : Group 2 [16777472,16777472,1114112] 5 ((alphabet 2).drop 6) 1262144 :=
  closeGroup [(4066742,30,11),(4069862,30,11),(1181598,30,3),(1183158,30,3),(1185238,30,3),(2231734,69,124),(1186278,30,3),(2234854,30,3),(3344286,30,3),(3347926,30,3),(3348966,30,3)] (by decide +kernel)
private theorem g125 : Group 2 [16777472,16777472] 6 ((alphabet 2).drop 6) 2376256 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g126 g127
private theorem g130 : Group 2 [16777472,16777472,1118208] 5 ((alphabet 2).drop 7) 1258048 :=
  closeGroup [(3934110,30,11),(3935670,30,11),(3937750,30,11),(4066742,30,11),(3938790,30,11),(4069862,30,11),(1575854,30,3),(1577934,30,3),(3278750,69,124),(1576374,30,3),(1579494,30,3),(3280310,69,124),(3282390,30,3),(3283430,30,3)] (by decide +kernel)
private theorem g131 : Group 2 [16777472,16777472,1118208,1114112] 4 ((alphabet 2).drop 6) 143936 :=
  closeGroup [(3147678,30,3),(3150798,30,3),(3278750,69,124),(3151318,30,3),(3152358,30,3),(3280310,69,124),(3282390,30,3),(3283430,30,3)] (by decide +kernel)
private theorem g129 : Group 2 [16777472,16777472,1118208] 5 ((alphabet 2).drop 6) 1258048 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g130 g131
private theorem g132 : Group 2 [16777472,16777472,1118208,1118208] 4 ((alphabet 2).drop 5) 139840 :=
  closeGroup [(1950,30,3),(5590,30,3),(6630,30,3),(2230174,69,124),(2231214,69,124),(2233294,30,3),(3344286,69,60),(2231734,69,124),(2233814,30,3),(2234854,30,3),(3347926,58,67),(3348966,30,3)] (by decide +kernel)
private theorem g128 : Group 2 [16777472,16777472,1118208] 5 ((alphabet 2).drop 5) 1258048 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g129 g132
private theorem g124 : Group 2 [16777472,16777472] 6 ((alphabet 2).drop 5) 2376256 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g125 g128
private theorem g123 : Group 2 [16777472,16777472] 6 ((alphabet 2).drop 4) 2376256 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376256 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g124 L m
private theorem g122 : Group 2 [16777472,16777472] 6 ((alphabet 2).drop 3) 2376256 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376256 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g123 L m
private theorem g121 : Group 2 [16777472,16777472] 6 ((alphabet 2).drop 2) 2376256 := by
  intro L m; change L∈TraceBags15.bags 6 (16777232::(alphabet 2).drop 3) 2376256 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g122 L m
private theorem g120 : Group 2 [16777472,16777472] 6 ((alphabet 2).drop 1) 2376256 := by
  intro L m; change L∈TraceBags15.bags 6 (16777472::(alphabet 2).drop 2) 2376256 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g121 L m
private theorem g54 : Group 2 [16777472] 7 ((alphabet 2).drop 1) 19153728 :=
  fork (a:=16777472) (tail:=(alphabet 2).drop 2) g55 g120
private theorem g2 : Group 2 [] 8 ((alphabet 2).drop 1) 35931200 :=
  fork (a:=16777472) (tail:=(alphabet 2).drop 2) g3 g54
private theorem g138 : Group 2 [16777488] 7 ((alphabet 2).drop 5) 19153712 :=
  closeGroup [] (by decide +kernel)
private theorem g142 : Group 2 [16777488,16777216] 6 ((alphabet 2).drop 7) 2376496 :=
  closeGroup [(4185990,30,14),(4186054,30,14),(4071302,30,14),(4071334,30,14),(4071302,30,14),(4071302,30,14),(4071366,30,14),(3350406,30,14),(3350422,30,14),(3350406,30,14),(3350406,30,14),(3350406,30,14),(3350470,30,14)] (by decide +kernel)
private theorem g145 : Group 2 [16777488,16777216,1114112] 5 ((alphabet 2).drop 8) 1262384 :=
  closeGroup [(4071302,30,14),(4071334,30,14),(4071302,30,14),(4071302,30,14),(4071366,30,14)] (by decide +kernel)
private theorem g150 : Group 2 [16777488,16777216,1114112,1052672] 4 ((alphabet 2).drop 11) 209712 :=
  closeGroup [(1187718,30,14)] (by decide +kernel)
private theorem g151 : Group 2 [16777488,16777216,1114112,1052672,69904] 3 ((alphabet 2).drop 10) 139808 :=
  closeGroup [(1187734,30,14),(1187718,30,14),(1187718,30,14),(1187718,30,14),(1187718,30,14),(2236294,30,14),(135405478,30,14),(135405446,30,14),(135405446,30,14),(135405510,30,14),(136454054,30,14),(136454022,30,14),(136454022,30,14),(220340166,65,125)] (by decide +kernel)
private theorem g149 : Group 2 [16777488,16777216,1114112,1052672] 4 ((alphabet 2).drop 10) 209712 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g150 g151
private theorem g148 : Group 2 [16777488,16777216,1114112,1052672] 4 ((alphabet 2).drop 9) 209712 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g149 L m
private theorem g147 : Group 2 [16777488,16777216,1114112,1052672] 4 ((alphabet 2).drop 8) 209712 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g148 L m
private theorem g146 : Group 2 [16777488,16777216,1114112,1052672] 4 ((alphabet 2).drop 7) 209712 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g147 L m
private theorem g144 : Group 2 [16777488,16777216,1114112] 5 ((alphabet 2).drop 7) 1262384 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g145 g146
private theorem g152 : Group 2 [16777488,16777216,1114112,1114112] 4 ((alphabet 2).drop 6) 148272 :=
  closeGroup [(3350406,30,14),(3350422,30,14),(3350406,30,14),(3350406,30,14),(3350406,30,14),(3350470,30,14)] (by decide +kernel)
private theorem g143 : Group 2 [16777488,16777216,1114112] 5 ((alphabet 2).drop 6) 1262384 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g144 g152
private theorem g141 : Group 2 [16777488,16777216] 6 ((alphabet 2).drop 6) 2376496 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g142 g143
private theorem g158 : Group 2 [16777488,16777216,1118208] 5 ((alphabet 2).drop 10) 1258288 :=
  closeGroup [] (by decide +kernel)
private theorem g161 : Group 2 [16777488,16777216,1118208,1048576] 4 ((alphabet 2).drop 11) 209712 :=
  closeGroup [(3940230,30,10)] (by decide +kernel)
private theorem g162 : Group 2 [16777488,16777216,1118208,1048576,69904] 3 ((alphabet 2).drop 10) 139808 :=
  closeGroup [(3940246,30,10),(3940230,30,10),(3940230,30,10),(3940230,30,10),(3940230,30,10),(4071302,30,10),(138157990,30,10),(138157958,30,10),(138157958,30,10),(138158022,30,10),(138289062,30,10),(138289030,30,10),(138289030,30,10),(222175174,97,117)] (by decide +kernel)
private theorem g160 : Group 2 [16777488,16777216,1118208,1048576] 4 ((alphabet 2).drop 10) 209712 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g161 g162
private theorem g159 : Group 2 [16777488,16777216,1118208,1048576] 4 ((alphabet 2).drop 9) 209712 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g160 L m
private theorem g157 : Group 2 [16777488,16777216,1118208] 5 ((alphabet 2).drop 9) 1258288 :=
  fork (a:=1048576) (tail:=(alphabet 2).drop 10) g158 g159
private theorem g163 : Group 2 [16777488,16777216,1118208,1048577] 4 ((alphabet 2).drop 8) 209711 :=
  closeGroup [] (by decide +kernel)
private theorem g156 : Group 2 [16777488,16777216,1118208] 5 ((alphabet 2).drop 8) 1258288 :=
  fork (a:=1048577) (tail:=(alphabet 2).drop 9) g157 g163
private theorem g168 : Group 2 [16777488,16777216,1118208,1052672] 4 ((alphabet 2).drop 11) 205616 :=
  closeGroup [(1580942,30,10),(1580934,30,10),(1580934,30,10),(1580934,30,10),(1580934,30,10),(3284870,30,10)] (by decide +kernel)
private theorem g169 : Group 2 [16777488,16777216,1118208,1052672,69904] 3 ((alphabet 2).drop 10) 135712 :=
  closeGroup [(1580934,30,10),(135798694,30,10),(135798662,30,10),(135798662,30,10),(202907590,30,10),(70393750,30,10),(3284870,30,10),(70393734,30,10),(3284870,30,10),(70393734,30,10),(137502630,30,10),(137502598,30,10),(137502598,30,10),(221388742,65,125)] (by decide +kernel)
private theorem g167 : Group 2 [16777488,16777216,1118208,1052672] 4 ((alphabet 2).drop 10) 205616 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g168 g169
private theorem g166 : Group 2 [16777488,16777216,1118208,1052672] 4 ((alphabet 2).drop 9) 205616 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 205616 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g167 L m
private theorem g165 : Group 2 [16777488,16777216,1118208,1052672] 4 ((alphabet 2).drop 8) 205616 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 205616 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g166 L m
private theorem g164 : Group 2 [16777488,16777216,1118208,1052672] 4 ((alphabet 2).drop 7) 205616 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 205616 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g165 L m
private theorem g155 : Group 2 [16777488,16777216,1118208] 5 ((alphabet 2).drop 7) 1258288 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g156 g164
private theorem g175 : Group 2 [16777488,16777216,1118208,1114112] 4 ((alphabet 2).drop 11) 144176 :=
  closeGroup [(3153806,30,10),(3153798,30,10),(3153798,30,10),(3153798,30,10),(3153798,30,10),(3284870,30,10)] (by decide +kernel)
private theorem g176 : Group 2 [16777488,16777216,1118208,1114112,69904] 3 ((alphabet 2).drop 10) 74272 :=
  closeGroup [(103817110,30,10),(70262662,30,10),(70262662,30,10),(3153798,30,10),(70262726,30,10),(70393750,30,10),(3284870,30,10),(70393734,30,10),(3284870,30,10),(70393734,30,10),(137502630,30,10),(137502598,30,10),(137502598,30,10),(221388742,65,125)] (by decide +kernel)
private theorem g174 : Group 2 [16777488,16777216,1118208,1114112] 4 ((alphabet 2).drop 10) 144176 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g175 g176
private theorem g173 : Group 2 [16777488,16777216,1118208,1114112] 4 ((alphabet 2).drop 9) 144176 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 144176 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g174 L m
private theorem g172 : Group 2 [16777488,16777216,1118208,1114112] 4 ((alphabet 2).drop 8) 144176 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 144176 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g173 L m
private theorem g171 : Group 2 [16777488,16777216,1118208,1114112] 4 ((alphabet 2).drop 7) 144176 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 144176 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g172 L m
private theorem g170 : Group 2 [16777488,16777216,1118208,1114112] 4 ((alphabet 2).drop 6) 144176 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 144176 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g171 L m
private theorem g154 : Group 2 [16777488,16777216,1118208] 5 ((alphabet 2).drop 6) 1258288 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g155 g170
private theorem g183 : Group 2 [16777488,16777216,1118208,1118208] 4 ((alphabet 2).drop 11) 140080 :=
  closeGroup [(8070,30,2),(100671382,30,3),(67116934,30,2),(67116934,30,2),(8070,30,2),(83894214,30,3),(19013518,30,3),(2236294,30,2),(2236294,30,2),(19013510,30,2),(2236294,30,2),(2236294,30,2),(19013510,30,2),(3350406,70,60)] (by decide +kernel)
private theorem g184 : Group 2 [16777488,16777216,1118208,1118208,69904] 3 ((alphabet 2).drop 10) 70176 :=
  closeGroup [(102899606,30,3),(35790726,30,2),(69345158,30,2),(35790726,30,2),(69345158,30,2),(170008486,30,3),(136454022,30,2),(136454022,30,2),(220340166,65,125),(104013718,70,60),(70459270,69,60),(70459270,67,60),(137568134,30,2),(221454278,65,125)] (by decide +kernel)
private theorem g182 : Group 2 [16777488,16777216,1118208,1118208] 4 ((alphabet 2).drop 10) 140080 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g183 g184
private theorem g181 : Group 2 [16777488,16777216,1118208,1118208] 4 ((alphabet 2).drop 9) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g182 L m
private theorem g180 : Group 2 [16777488,16777216,1118208,1118208] 4 ((alphabet 2).drop 8) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g181 L m
private theorem g179 : Group 2 [16777488,16777216,1118208,1118208] 4 ((alphabet 2).drop 7) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g180 L m
private theorem g178 : Group 2 [16777488,16777216,1118208,1118208] 4 ((alphabet 2).drop 6) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g179 L m
private theorem g177 : Group 2 [16777488,16777216,1118208,1118208] 4 ((alphabet 2).drop 5) 140080 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 2).drop 6) 140080 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g178 L m
private theorem g153 : Group 2 [16777488,16777216,1118208] 5 ((alphabet 2).drop 5) 1258288 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g154 g177
private theorem g140 : Group 2 [16777488,16777216] 6 ((alphabet 2).drop 5) 2376496 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g141 g153
private theorem g139 : Group 2 [16777488,16777216] 6 ((alphabet 2).drop 4) 2376496 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376496 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g140 L m
private theorem g137 : Group 2 [16777488] 7 ((alphabet 2).drop 4) 19153712 :=
  fork (a:=16777216) (tail:=(alphabet 2).drop 5) g138 g139
private theorem g188 : Group 2 [16777488,16777217] 6 ((alphabet 2).drop 6) 2376495 :=
  closeGroup [] (by decide +kernel)
private theorem g189 : Group 2 [16777488,16777217,1118208] 5 ((alphabet 2).drop 5) 1258287 :=
  closeGroup [] (by decide +kernel)
private theorem g187 : Group 2 [16777488,16777217] 6 ((alphabet 2).drop 5) 2376495 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g188 g189
private theorem g186 : Group 2 [16777488,16777217] 6 ((alphabet 2).drop 4) 2376495 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376495 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g187 L m
private theorem g185 : Group 2 [16777488,16777217] 6 ((alphabet 2).drop 3) 2376495 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376495 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g186 L m
private theorem g136 : Group 2 [16777488] 7 ((alphabet 2).drop 3) 19153712 :=
  fork (a:=16777217) (tail:=(alphabet 2).drop 4) g137 g185
private theorem g196 : Group 2 [16777488,16777232] 6 ((alphabet 2).drop 8) 2376480 :=
  closeGroup [(4181382,30,12),(4184518,30,12)] (by decide +kernel)
private theorem g197 : Group 2 [16777488,16777232,1052672] 5 ((alphabet 2).drop 7) 1323808 :=
  closeGroup [(4065158,30,12),(4066726,30,12),(4068742,30,12),(4066694,30,12),(4069798,30,12),(4069830,30,12),(3344278,86,44),(3347334,30,12),(3344262,30,12),(3347862,86,44),(3348870,30,12),(3345798,30,12),(3347910,30,12),(3348934,30,12)] (by decide +kernel)
private theorem g195 : Group 2 [16777488,16777232] 6 ((alphabet 2).drop 7) 2376480 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g196 g197
private theorem g200 : Group 2 [16777488,16777232,1114112] 5 ((alphabet 2).drop 8) 1262368 :=
  closeGroup [(4065158,30,12),(4066726,30,12),(4068742,30,12),(4066694,30,12),(4069798,30,12),(4069830,30,12)] (by decide +kernel)
private theorem g205 : Group 2 [16777488,16777232,1114112,1052672] 4 ((alphabet 2).drop 11) 209696 :=
  closeGroup [(1181590,70,60),(1182598,30,12),(1184646,30,12),(1181574,30,12),(1181574,30,12),(2230150,30,12)] (by decide +kernel)
private theorem g206 : Group 2 [16777488,16777232,1114112,1052672,69904] 3 ((alphabet 2).drop 10) 139792 :=
  closeGroup [(1183126,30,12),(1185174,30,12),(1186182,30,12),(135400870,30,12),(135402886,30,12),(135400838,30,12),(135402950,30,12),(136449446,67,124),(136451462,30,12),(203558278,67,124),(135403942,30,12),(135403974,30,12),(136452518,30,12),(220338630,33,115)] (by decide +kernel)
private theorem g204 : Group 2 [16777488,16777232,1114112,1052672] 4 ((alphabet 2).drop 10) 209696 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g205 g206
private theorem g203 : Group 2 [16777488,16777232,1114112,1052672] 4 ((alphabet 2).drop 9) 209696 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209696 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g204 L m
private theorem g202 : Group 2 [16777488,16777232,1114112,1052672] 4 ((alphabet 2).drop 8) 209696 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 209696 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g203 L m
private theorem g201 : Group 2 [16777488,16777232,1114112,1052672] 4 ((alphabet 2).drop 7) 209696 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 209696 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g202 L m
private theorem g199 : Group 2 [16777488,16777232,1114112] 5 ((alphabet 2).drop 7) 1262368 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g200 g201
private theorem g207 : Group 2 [16777488,16777232,1114112,1114112] 4 ((alphabet 2).drop 6) 148256 :=
  closeGroup [(3344278,78,44),(3347334,30,12),(3344262,30,12),(3347862,78,44),(3348870,30,12),(3345798,30,12),(3347910,30,12),(3348934,30,12)] (by decide +kernel)
private theorem g198 : Group 2 [16777488,16777232,1114112] 5 ((alphabet 2).drop 6) 1262368 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g199 g207
private theorem g194 : Group 2 [16777488,16777232] 6 ((alphabet 2).drop 6) 2376480 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g195 g198
private theorem g213 : Group 2 [16777488,16777232,1118208] 5 ((alphabet 2).drop 10) 1258272 :=
  closeGroup [] (by decide +kernel)
private theorem g216 : Group 2 [16777488,16777232,1118208,1048576] 4 ((alphabet 2).drop 11) 209696 :=
  closeGroup [(3934102,30,10),(3935110,30,10),(3937158,30,10),(3934086,30,10),(3934086,30,10),(4065158,30,10)] (by decide +kernel)
private theorem g217 : Group 2 [16777488,16777232,1118208,1048576,69904] 3 ((alphabet 2).drop 10) 139792 :=
  closeGroup [(3935638,30,10),(3937686,30,10),(3938694,30,10),(138153382,30,10),(138155398,30,10),(138153350,30,10),(138155462,30,10),(138284454,30,10),(138286470,30,10),(205393286,30,10),(138156454,30,10),(138156486,30,10),(138287526,30,10),(222173638,33,119)] (by decide +kernel)
private theorem g215 : Group 2 [16777488,16777232,1118208,1048576] 4 ((alphabet 2).drop 10) 209696 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g216 g217
private theorem g214 : Group 2 [16777488,16777232,1118208,1048576] 4 ((alphabet 2).drop 9) 209696 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209696 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g215 L m
private theorem g212 : Group 2 [16777488,16777232,1118208] 5 ((alphabet 2).drop 9) 1258272 :=
  fork (a:=1048576) (tail:=(alphabet 2).drop 10) g213 g214
private theorem g218 : Group 2 [16777488,16777232,1118208,1048577] 4 ((alphabet 2).drop 8) 209695 :=
  closeGroup [] (by decide +kernel)
private theorem g211 : Group 2 [16777488,16777232,1118208] 5 ((alphabet 2).drop 8) 1258272 :=
  fork (a:=1048577) (tail:=(alphabet 2).drop 9) g212 g218
private theorem g223 : Group 2 [16777488,16777232,1118208,1052672] 4 ((alphabet 2).drop 11) 205600 :=
  closeGroup [(1575822,30,10),(1577870,41,99),(1576326,30,10),(1579398,30,10),(1574790,30,10),(135793574,70,92),(135795590,30,10),(135793542,30,10),(202904518,41,115),(70387606,70,60),(3279750,30,10),(70390662,70,60),(3278726,67,60),(87164806,67,124)] (by decide +kernel)
private theorem g224 : Group 2 [16777488,16777232,1118208,1052672,69904] 3 ((alphabet 2).drop 10) 135696 :=
  closeGroup [(135794086,30,10),(135796102,30,10),(202902918,30,10),(135797158,30,10),(202906054,41,115),(70389142,67,124),(70391190,70,44),(70392198,30,10),(137498022,67,124),(137500038,30,10),(204606854,67,124),(221386182,33,119),(137501094,30,10),(221387206,33,119)] (by decide +kernel)
private theorem g222 : Group 2 [16777488,16777232,1118208,1052672] 4 ((alphabet 2).drop 10) 205600 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g223 g224
private theorem g221 : Group 2 [16777488,16777232,1118208,1052672] 4 ((alphabet 2).drop 9) 205600 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 205600 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g222 L m
private theorem g220 : Group 2 [16777488,16777232,1118208,1052672] 4 ((alphabet 2).drop 8) 205600 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 205600 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g221 L m
private theorem g219 : Group 2 [16777488,16777232,1118208,1052672] 4 ((alphabet 2).drop 7) 205600 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 205600 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g220 L m
private theorem g210 : Group 2 [16777488,16777232,1118208] 5 ((alphabet 2).drop 7) 1258272 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g211 g219
private theorem g230 : Group 2 [16777488,16777232,1118208,1114112] 4 ((alphabet 2).drop 11) 144160 :=
  closeGroup [(3147662,70,60),(3150734,30,10),(3151238,30,10),(3152262,30,10),(103810966,78,44),(70259590,30,10),(70256518,30,10),(3148678,30,10),(70259654,56,99),(70387606,70,60),(3279750,30,10),(70390662,70,60),(3278726,67,60),(87164806,67,124)] (by decide +kernel)
private theorem g231 : Group 2 [16777488,16777232,1118208,1114112,69904] 3 ((alphabet 2).drop 10) 74256 :=
  closeGroup [(103814550,78,44),(103815558,30,10),(70258054,30,10),(70260166,30,10),(70261190,30,10),(70389142,67,124),(70391190,70,44),(70392198,30,10),(137498022,67,124),(137500038,30,10),(204606854,67,124),(221386182,33,119),(137501094,30,10),(221387206,33,119)] (by decide +kernel)
private theorem g229 : Group 2 [16777488,16777232,1118208,1114112] 4 ((alphabet 2).drop 10) 144160 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g230 g231
private theorem g228 : Group 2 [16777488,16777232,1118208,1114112] 4 ((alphabet 2).drop 9) 144160 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 144160 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g229 L m
private theorem g227 : Group 2 [16777488,16777232,1118208,1114112] 4 ((alphabet 2).drop 8) 144160 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 144160 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g228 L m
private theorem g226 : Group 2 [16777488,16777232,1118208,1114112] 4 ((alphabet 2).drop 7) 144160 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 144160 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g227 L m
private theorem g225 : Group 2 [16777488,16777232,1118208,1114112] 4 ((alphabet 2).drop 6) 144160 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 144160 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g226 L m
private theorem g209 : Group 2 [16777488,16777232,1118208] 5 ((alphabet 2).drop 6) 1258272 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g210 g225
private theorem g239 : Group 2 [16777488,16777232,1118208,1118208] 4 ((alphabet 2).drop 12) 140064 :=
  closeGroup [(100665238,70,60),(67113862,60,35),(83888006,67,124),(100668822,56,83),(100669830,60,35),(67112326,67,124),(83891654,41,115),(83892678,41,51),(19007374,70,60),(19008398,70,92),(19010446,70,28),(2231686,67,124),(19010950,70,60),(19011974,70,92)] (by decide +kernel)
private theorem g240 : Group 2 [16777488,16777232,1118208,1118208,69888] 3 ((alphabet 2).drop 11) 70176 :=
  closeGroup [(102893462,70,60),(35785606,67,92),(69342086,70,60),(35784582,67,60),(86116230,67,124),(170003366,70,92),(136450950,70,92),(153226118,67,124),(220337094,65,125),(104007574,70,60),(70456198,70,60),(87230342,67,60)] (by decide +kernel)
private theorem g238 : Group 2 [16777488,16777232,1118208,1118208] 4 ((alphabet 2).drop 11) 140064 :=
  fork (a:=69888) (tail:=(alphabet 2).drop 12) g239 g240
private theorem g241 : Group 2 [16777488,16777232,1118208,1118208,69904] 3 ((alphabet 2).drop 10) 70160 :=
  closeGroup [(102894998,67,124),(102897046,70,44),(102898054,60,35),(170003878,67,124),(170005894,60,67),(203558278,67,124),(220337606,65,125),(170006950,70,76),(220338630,65,125),(104011158,70,44),(104012166,69,60),(204672390,67,124),(221451718,56,83),(221452742,65,125)] (by decide +kernel)
private theorem g237 : Group 2 [16777488,16777232,1118208,1118208] 4 ((alphabet 2).drop 10) 140064 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g238 g241
private theorem g236 : Group 2 [16777488,16777232,1118208,1118208] 4 ((alphabet 2).drop 9) 140064 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 140064 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g237 L m
private theorem g235 : Group 2 [16777488,16777232,1118208,1118208] 4 ((alphabet 2).drop 8) 140064 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 140064 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g236 L m
private theorem g234 : Group 2 [16777488,16777232,1118208,1118208] 4 ((alphabet 2).drop 7) 140064 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 140064 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g235 L m
private theorem g233 : Group 2 [16777488,16777232,1118208,1118208] 4 ((alphabet 2).drop 6) 140064 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 140064 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g234 L m
private theorem g232 : Group 2 [16777488,16777232,1118208,1118208] 4 ((alphabet 2).drop 5) 140064 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 2).drop 6) 140064 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g233 L m
private theorem g208 : Group 2 [16777488,16777232,1118208] 5 ((alphabet 2).drop 5) 1258272 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g209 g232
private theorem g193 : Group 2 [16777488,16777232] 6 ((alphabet 2).drop 5) 2376480 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g194 g208
private theorem g192 : Group 2 [16777488,16777232] 6 ((alphabet 2).drop 4) 2376480 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g193 L m
private theorem g191 : Group 2 [16777488,16777232] 6 ((alphabet 2).drop 3) 2376480 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g192 L m
private theorem g190 : Group 2 [16777488,16777232] 6 ((alphabet 2).drop 2) 2376480 := by
  intro L m; change L∈TraceBags15.bags 6 (16777232::(alphabet 2).drop 3) 2376480 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g191 L m
private theorem g135 : Group 2 [16777488] 7 ((alphabet 2).drop 2) 19153712 :=
  fork (a:=16777232) (tail:=(alphabet 2).drop 3) g136 g190
private theorem g249 : Group 2 [16777488,16777472] 6 ((alphabet 2).drop 8) 2376240 :=
  closeGroup [(4184454,30,12),(4184518,30,12)] (by decide +kernel)
private theorem g250 : Group 2 [16777488,16777472,1052672] 5 ((alphabet 2).drop 7) 1323568 :=
  closeGroup [(4066694,30,12),(4066726,30,12),(4066694,30,12),(4069766,30,12),(4069798,30,12),(4069830,30,12),(3344278,86,44),(3344262,30,12),(3347846,30,12),(3347862,86,44),(3347846,30,12),(3347910,30,12),(3348870,30,12),(3348934,30,12)] (by decide +kernel)
private theorem g248 : Group 2 [16777488,16777472] 6 ((alphabet 2).drop 7) 2376240 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g249 g250
private theorem g253 : Group 2 [16777488,16777472,1114112] 5 ((alphabet 2).drop 8) 1262128 :=
  closeGroup [(4066694,30,12),(4066726,30,12),(4066694,30,12),(4069766,30,12),(4069798,30,12),(4069830,30,12)] (by decide +kernel)
private theorem g258 : Group 2 [16777488,16777472,1114112,1052672] 4 ((alphabet 2).drop 11) 209456 :=
  closeGroup [(1181590,70,60),(1181574,30,12),(1181574,30,12),(1183110,30,12),(1185158,30,12),(2231686,30,12)] (by decide +kernel)
private theorem g259 : Group 2 [16777488,16777472,1114112,1052672,69904] 3 ((alphabet 2).drop 10) 139552 :=
  closeGroup [(1183126,30,12),(1185174,30,12),(135400870,30,12),(135400838,30,12),(135402886,30,12),(135402950,30,12),(136449446,69,124),(203558278,69,124),(1186182,30,12),(69343622,30,12),(135403942,30,12),(135403974,30,12),(136452518,30,12),(220338630,33,115)] (by decide +kernel)
private theorem g257 : Group 2 [16777488,16777472,1114112,1052672] 4 ((alphabet 2).drop 10) 209456 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g258 g259
private theorem g256 : Group 2 [16777488,16777472,1114112,1052672] 4 ((alphabet 2).drop 9) 209456 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209456 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g257 L m
private theorem g255 : Group 2 [16777488,16777472,1114112,1052672] 4 ((alphabet 2).drop 8) 209456 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 209456 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g256 L m
private theorem g254 : Group 2 [16777488,16777472,1114112,1052672] 4 ((alphabet 2).drop 7) 209456 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 209456 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g255 L m
private theorem g252 : Group 2 [16777488,16777472,1114112] 5 ((alphabet 2).drop 7) 1262128 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g253 g254
private theorem g260 : Group 2 [16777488,16777472,1114112,1114112] 4 ((alphabet 2).drop 6) 148016 :=
  closeGroup [(3344278,78,44),(3344262,30,12),(3347846,30,12),(3347862,78,44),(3347846,30,12),(3347910,30,12),(3348870,30,12),(3348934,30,12)] (by decide +kernel)
private theorem g251 : Group 2 [16777488,16777472,1114112] 5 ((alphabet 2).drop 6) 1262128 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g252 g260
private theorem g247 : Group 2 [16777488,16777472] 6 ((alphabet 2).drop 6) 2376240 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g248 g251
private theorem g266 : Group 2 [16777488,16777472,1118208] 5 ((alphabet 2).drop 10) 1258032 :=
  closeGroup [] (by decide +kernel)
private theorem g269 : Group 2 [16777488,16777472,1118208,1048576] 4 ((alphabet 2).drop 11) 209456 :=
  closeGroup [(3934102,30,10),(3934086,30,10),(3934086,30,10),(3935622,30,10),(3937670,30,10),(4066694,30,10)] (by decide +kernel)
private theorem g270 : Group 2 [16777488,16777472,1118208,1048576,69904] 3 ((alphabet 2).drop 10) 139552 :=
  closeGroup [(3935638,30,10),(3937686,30,10),(138153382,30,10),(138153350,30,10),(138155398,30,10),(138155462,30,10),(138284454,30,10),(205393286,30,10),(3938694,30,10),(71178630,30,10),(138156454,30,10),(138156486,30,10),(138287526,30,10),(222173638,33,119)] (by decide +kernel)
private theorem g268 : Group 2 [16777488,16777472,1118208,1048576] 4 ((alphabet 2).drop 10) 209456 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g269 g270
private theorem g267 : Group 2 [16777488,16777472,1118208,1048576] 4 ((alphabet 2).drop 9) 209456 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209456 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g268 L m
private theorem g265 : Group 2 [16777488,16777472,1118208] 5 ((alphabet 2).drop 9) 1258032 :=
  fork (a:=1048576) (tail:=(alphabet 2).drop 10) g266 g267
private theorem g271 : Group 2 [16777488,16777472,1118208,1048577] 4 ((alphabet 2).drop 8) 209455 :=
  closeGroup [] (by decide +kernel)
private theorem g264 : Group 2 [16777488,16777472,1118208] 5 ((alphabet 2).drop 8) 1258032 :=
  fork (a:=1048577) (tail:=(alphabet 2).drop 9) g265 g271
private theorem g276 : Group 2 [16777488,16777472,1118208,1052672] 4 ((alphabet 2).drop 11) 205360 :=
  closeGroup [(1575822,30,10),(1577870,41,99),(1575814,30,10),(135793574,70,92),(135793542,30,10),(135795590,30,10),(202904518,41,115),(70387606,70,60),(3278726,69,60),(87164806,69,124),(1576326,30,10),(1579398,30,10),(3280262,30,10),(20059526,70,60)] (by decide +kernel)
private theorem g277 : Group 2 [16777488,16777472,1118208,1052672,69904] 3 ((alphabet 2).drop 10) 135456 :=
  closeGroup [(135794086,30,10),(202902918,30,10),(68688262,30,10),(135797158,30,10),(202906054,41,115),(70389142,69,124),(70391190,70,44),(137498022,69,124),(204606854,69,124),(137500038,30,10),(221386182,33,119),(70392198,30,10),(137501094,30,10),(221387206,33,119)] (by decide +kernel)
private theorem g275 : Group 2 [16777488,16777472,1118208,1052672] 4 ((alphabet 2).drop 10) 205360 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g276 g277
private theorem g274 : Group 2 [16777488,16777472,1118208,1052672] 4 ((alphabet 2).drop 9) 205360 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 205360 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g275 L m
private theorem g273 : Group 2 [16777488,16777472,1118208,1052672] 4 ((alphabet 2).drop 8) 205360 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 205360 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g274 L m
private theorem g272 : Group 2 [16777488,16777472,1118208,1052672] 4 ((alphabet 2).drop 7) 205360 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 205360 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g273 L m
private theorem g263 : Group 2 [16777488,16777472,1118208] 5 ((alphabet 2).drop 7) 1258032 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g264 g272
private theorem g283 : Group 2 [16777488,16777472,1118208,1114112] 4 ((alphabet 2).drop 11) 143920 :=
  closeGroup [(3147662,70,60),(3150734,30,10),(103810966,78,44),(70256518,30,10),(70259590,30,10),(3150726,30,10),(70259654,56,99),(70387606,70,60),(3278726,69,60),(87164806,69,124),(3151238,30,10),(3152262,30,10),(3280262,30,10),(20059526,70,60)] (by decide +kernel)
private theorem g284 : Group 2 [16777488,16777472,1118208,1114112,69904] 3 ((alphabet 2).drop 10) 74016 :=
  closeGroup [(103814550,78,44),(36705670,30,10),(70260166,30,10),(103815558,30,10),(70261190,30,10),(70389142,69,124),(70391190,70,44),(137498022,69,124),(204606854,69,124),(137500038,30,10),(221386182,33,119),(70392198,30,10),(137501094,30,10),(221387206,33,119)] (by decide +kernel)
private theorem g282 : Group 2 [16777488,16777472,1118208,1114112] 4 ((alphabet 2).drop 10) 143920 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g283 g284
private theorem g281 : Group 2 [16777488,16777472,1118208,1114112] 4 ((alphabet 2).drop 9) 143920 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 143920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g282 L m
private theorem g280 : Group 2 [16777488,16777472,1118208,1114112] 4 ((alphabet 2).drop 8) 143920 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 143920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g281 L m
private theorem g279 : Group 2 [16777488,16777472,1118208,1114112] 4 ((alphabet 2).drop 7) 143920 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 143920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g280 L m
private theorem g278 : Group 2 [16777488,16777472,1118208,1114112] 4 ((alphabet 2).drop 6) 143920 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 143920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g279 L m
private theorem g262 : Group 2 [16777488,16777472,1118208] 5 ((alphabet 2).drop 6) 1258032 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g263 g278
private theorem g293 : Group 2 [16777488,16777472,1118208,1118208] 4 ((alphabet 2).drop 13) 139824 :=
  closeGroup [(100665238,70,60),(83888006,69,124),(16782726,58,19),(100668822,56,83),(33559942,58,67),(83891654,41,115),(100669830,58,35),(83892678,41,51),(19007374,70,60),(19008398,70,92),(19010446,70,28)] (by decide +kernel)
private theorem g294 : Group 2 [16777488,16777472,1118208,1118208,69648] 3 ((alphabet 2).drop 12) 70176 :=
  closeGroup [(102893462,70,60),(35784582,69,60),(86116230,69,124),(35785606,69,92),(69342086,70,60),(170003366,70,92),(153226118,69,124),(136450950,70,92),(220337094,65,125),(104007574,70,60),(87230342,69,60)] (by decide +kernel)
private theorem g292 : Group 2 [16777488,16777472,1118208,1118208] 4 ((alphabet 2).drop 12) 139824 :=
  fork (a:=69648) (tail:=(alphabet 2).drop 13) g293 g294
private theorem g295 : Group 2 [16777488,16777472,1118208,1118208,69888] 3 ((alphabet 2).drop 11) 69936 :=
  closeGroup [(2231686,69,124),(19010950,70,60),(19011974,70,92),(20125062,70,60)] (by decide +kernel)
private theorem g291 : Group 2 [16777488,16777472,1118208,1118208] 4 ((alphabet 2).drop 11) 139824 :=
  fork (a:=69888) (tail:=(alphabet 2).drop 12) g292 g295
private theorem g296 : Group 2 [16777488,16777472,1118208,1118208,69904] 3 ((alphabet 2).drop 10) 69920 :=
  closeGroup [(102894998,69,124),(102897046,70,44),(170003878,69,124),(203558278,69,124),(170005894,58,67),(220337606,65,125),(102898054,58,35),(170006950,70,76),(220338630,65,125),(104011158,70,44),(171120006,58,67),(221451718,56,83),(104012166,67,60),(221452742,65,125)] (by decide +kernel)
private theorem g290 : Group 2 [16777488,16777472,1118208,1118208] 4 ((alphabet 2).drop 10) 139824 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g291 g296
private theorem g289 : Group 2 [16777488,16777472,1118208,1118208] 4 ((alphabet 2).drop 9) 139824 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 139824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g290 L m
private theorem g288 : Group 2 [16777488,16777472,1118208,1118208] 4 ((alphabet 2).drop 8) 139824 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 139824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g289 L m
private theorem g287 : Group 2 [16777488,16777472,1118208,1118208] 4 ((alphabet 2).drop 7) 139824 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 139824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g288 L m
private theorem g286 : Group 2 [16777488,16777472,1118208,1118208] 4 ((alphabet 2).drop 6) 139824 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 139824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g287 L m
private theorem g285 : Group 2 [16777488,16777472,1118208,1118208] 4 ((alphabet 2).drop 5) 139824 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 2).drop 6) 139824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g286 L m
private theorem g261 : Group 2 [16777488,16777472,1118208] 5 ((alphabet 2).drop 5) 1258032 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g262 g285
private theorem g246 : Group 2 [16777488,16777472] 6 ((alphabet 2).drop 5) 2376240 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g247 g261
private theorem g245 : Group 2 [16777488,16777472] 6 ((alphabet 2).drop 4) 2376240 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376240 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g246 L m
private theorem g244 : Group 2 [16777488,16777472] 6 ((alphabet 2).drop 3) 2376240 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376240 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g245 L m
private theorem g243 : Group 2 [16777488,16777472] 6 ((alphabet 2).drop 2) 2376240 := by
  intro L m; change L∈TraceBags15.bags 6 (16777232::(alphabet 2).drop 3) 2376240 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g244 L m
private theorem g242 : Group 2 [16777488,16777472] 6 ((alphabet 2).drop 1) 2376240 := by
  intro L m; change L∈TraceBags15.bags 6 (16777472::(alphabet 2).drop 2) 2376240 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g243 L m
private theorem g134 : Group 2 [16777488] 7 ((alphabet 2).drop 1) 19153712 :=
  fork (a:=16777472) (tail:=(alphabet 2).drop 2) g135 g242
private theorem g305 : Group 2 [16777488,16777488] 6 ((alphabet 2).drop 8) 2376224 :=
  closeGroup [(4178310,30,12),(4182470,30,12),(4184550,30,12)] (by decide +kernel)
private theorem g307 : Group 2 [16777488,16777488,1052672] 5 ((alphabet 2).drop 8) 1323552 :=
  closeGroup [(4065702,30,12),(4063622,30,12),(4063622,30,12),(4066742,30,12),(4065702,30,12),(4065702,30,12),(4067782,30,12),(4069862,30,12)] (by decide +kernel)
private theorem g308 : Group 2 [16777488,16777488,1052672,1052672] 4 ((alphabet 2).drop 7) 270880 :=
  closeGroup [(3344286,70,60),(3343766,86,44),(3342726,30,12),(3343766,86,44),(3342726,30,12),(3346886,30,12),(3342726,30,12),(3343766,86,44),(3347926,86,44),(3346886,30,12),(3346886,30,12),(3348966,30,12)] (by decide +kernel)
private theorem g306 : Group 2 [16777488,16777488,1052672] 5 ((alphabet 2).drop 7) 1323552 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g307 g308
private theorem g304 : Group 2 [16777488,16777488] 6 ((alphabet 2).drop 7) 2376224 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g305 g306
private theorem g311 : Group 2 [16777488,16777488,1114112] 5 ((alphabet 2).drop 8) 1262112 :=
  closeGroup [(4065702,30,12),(4063622,30,12),(4063622,30,12),(4066742,30,12),(4065702,30,12),(4065702,30,12),(4067782,30,12),(4069862,30,12)] (by decide +kernel)
private theorem g316 : Group 2 [16777488,16777488,1114112,1052672] 4 ((alphabet 2).drop 11) 209440 :=
  closeGroup [(1181598,70,60),(1181078,30,12),(1181078,30,12),(1180038,30,12),(1181078,30,12),(1181078,30,12),(135399846,30,12),(135397766,30,12),(135397766,30,12),(135401926,30,12),(136448422,70,124),(203555206,30,12),(1180038,30,12),(86114694,30,12)] (by decide +kernel)
private theorem g317 : Group 2 [16777488,16777488,1114112,1052672,69904] 3 ((alphabet 2).drop 10) 139536 :=
  closeGroup [(135400886,70,108),(135398806,30,12),(135398806,30,12),(135402966,41,83),(203558326,70,108),(135399846,30,12),(135401926,30,12),(203557286,69,124),(135399846,30,12),(135401926,30,12),(203557286,67,124),(220336582,33,115),(135404006,30,12),(220338662,33,115)] (by decide +kernel)
private theorem g315 : Group 2 [16777488,16777488,1114112,1052672] 4 ((alphabet 2).drop 10) 209440 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g316 g317
private theorem g314 : Group 2 [16777488,16777488,1114112,1052672] 4 ((alphabet 2).drop 9) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g315 L m
private theorem g313 : Group 2 [16777488,16777488,1114112,1052672] 4 ((alphabet 2).drop 8) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g314 L m
private theorem g312 : Group 2 [16777488,16777488,1114112,1052672] 4 ((alphabet 2).drop 7) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g313 L m
private theorem g310 : Group 2 [16777488,16777488,1114112] 5 ((alphabet 2).drop 7) 1262112 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g311 g312
private theorem g318 : Group 2 [16777488,16777488,1114112,1114112] 4 ((alphabet 2).drop 6) 148000 :=
  closeGroup [(3344286,70,60),(3343766,78,44),(3342726,30,12),(3343766,78,44),(3342726,30,12),(3346886,30,12),(3342726,30,12),(3343766,78,44),(3347926,78,44),(3346886,30,12),(3346886,30,12),(3348966,30,12)] (by decide +kernel)
private theorem g309 : Group 2 [16777488,16777488,1114112] 5 ((alphabet 2).drop 6) 1262112 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g310 g318
private theorem g303 : Group 2 [16777488,16777488] 6 ((alphabet 2).drop 6) 2376224 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g304 g309
private theorem g324 : Group 2 [16777488,16777488,1118208] 5 ((alphabet 2).drop 10) 1258016 :=
  closeGroup [] (by decide +kernel)
private theorem g327 : Group 2 [16777488,16777488,1118208,1048576] 4 ((alphabet 2).drop 11) 209440 :=
  closeGroup [(3934110,70,60),(3933590,30,8),(3933590,30,8),(3932550,30,8),(3933590,30,8),(3933590,30,8),(138152358,30,8),(138150278,30,8),(138150278,30,8),(138154438,30,8),(138283430,30,12),(205390214,30,12),(3932550,30,8),(87949702,30,12)] (by decide +kernel)
private theorem g328 : Group 2 [16777488,16777488,1118208,1048576,69904] 3 ((alphabet 2).drop 10) 139536 :=
  closeGroup [(138153398,70,108),(138151318,30,8),(138151318,30,8),(138155478,41,83),(205393334,70,108),(138152358,30,8),(138154438,30,8),(205392294,30,12),(138152358,30,8),(138154438,30,8),(205392294,30,12),(222171590,33,119),(138156518,30,8),(222173670,33,119)] (by decide +kernel)
private theorem g326 : Group 2 [16777488,16777488,1118208,1048576] 4 ((alphabet 2).drop 10) 209440 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g327 g328
private theorem g325 : Group 2 [16777488,16777488,1118208,1048576] 4 ((alphabet 2).drop 9) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g326 L m
private theorem g323 : Group 2 [16777488,16777488,1118208] 5 ((alphabet 2).drop 9) 1258016 :=
  fork (a:=1048576) (tail:=(alphabet 2).drop 10) g324 g325
private theorem g329 : Group 2 [16777488,16777488,1118208,1048577] 4 ((alphabet 2).drop 8) 209439 :=
  closeGroup [] (by decide +kernel)
private theorem g322 : Group 2 [16777488,16777488,1118208] 5 ((alphabet 2).drop 8) 1258016 :=
  fork (a:=1048577) (tail:=(alphabet 2).drop 9) g323 g329
private theorem g335 : Group 2 [16777488,16777488,1118208,1052672] 4 ((alphabet 2).drop 12) 205344 :=
  closeGroup [(1573774,70,28),(135793582,70,92),(135791502,41,99),(135791502,41,99),(202904526,41,99),(87164830,70,60),(135793062,70,92),(135790982,41,115),(202899846,41,115),(135793062,70,92),(202904006,41,115),(70387094,70,60),(87164310,70,60),(87163270,69,60)] (by decide +kernel)
private theorem g336 : Group 2 [16777488,16777488,1118208,1052672,69888] 3 ((alphabet 2).drop 11) 135456 :=
  closeGroup [(135793062,70,92),(202899846,41,115),(68682118,41,115),(135793062,70,92),(202904006,41,115),(70387094,70,60),(87164310,70,60),(137496998,70,124),(204603782,69,124),(154272134,67,124),(221385158,33,119),(87163270,67,60)] (by decide +kernel)
private theorem g334 : Group 2 [16777488,16777488,1118208,1052672] 4 ((alphabet 2).drop 11) 205344 :=
  fork (a:=69888) (tail:=(alphabet 2).drop 12) g335 g336
private theorem g337 : Group 2 [16777488,16777488,1118208,1052672,69904] 3 ((alphabet 2).drop 10) 135440 :=
  closeGroup [(202902966,70,108),(202901926,41,115),(202901926,41,115),(202904006,41,115),(202906086,41,115),(204606902,70,108),(204604822,69,124),(204604822,67,124),(221386198,33,119),(204605862,69,124),(221385158,33,119),(204605862,67,124),(221385158,33,119),(221387238,33,119)] (by decide +kernel)
private theorem g333 : Group 2 [16777488,16777488,1118208,1052672] 4 ((alphabet 2).drop 10) 205344 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g334 g337
private theorem g332 : Group 2 [16777488,16777488,1118208,1052672] 4 ((alphabet 2).drop 9) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g333 L m
private theorem g331 : Group 2 [16777488,16777488,1118208,1052672] 4 ((alphabet 2).drop 8) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g332 L m
private theorem g330 : Group 2 [16777488,16777488,1118208,1052672] 4 ((alphabet 2).drop 7) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g331 L m
private theorem g321 : Group 2 [16777488,16777488,1118208] 5 ((alphabet 2).drop 7) 1258016 :=
  fork (a:=1052672) (tail:=(alphabet 2).drop 8) g322 g330
private theorem g344 : Group 2 [16777488,16777488,1118208,1114112] 4 ((alphabet 2).drop 12) 143904 :=
  closeGroup [(103810974,70,60),(70255502,70,60),(70255502,70,60),(3146638,70,28),(70259662,56,99),(87164830,70,60),(103810454,78,44),(103809414,78,44),(70254982,78,44),(70259142,56,99),(70259142,56,99),(70387094,70,60),(87164310,70,60),(87163270,69,60)] (by decide +kernel)
private theorem g345 : Group 2 [16777488,16777488,1118208,1114112,69888] 3 ((alphabet 2).drop 11) 74016 :=
  closeGroup [(103810454,78,44),(36700550,78,44),(70259142,56,99),(103809414,78,44),(70259142,56,99),(70387094,70,60),(87164310,70,60),(137496998,70,124),(204603782,69,124),(154272134,67,124),(221385158,33,119),(87163270,67,60)] (by decide +kernel)
private theorem g343 : Group 2 [16777488,16777488,1118208,1114112] 4 ((alphabet 2).drop 11) 143904 :=
  fork (a:=69888) (tail:=(alphabet 2).drop 12) g344 g345
private theorem g346 : Group 2 [16777488,16777488,1118208,1114112,69904] 3 ((alphabet 2).drop 10) 74000 :=
  closeGroup [(103810454,78,44),(103814614,78,44),(103813574,78,44),(103813574,78,44),(103815654,41,51),(204606902,70,108),(204604822,69,124),(204604822,67,124),(221386198,33,119),(204605862,69,124),(221385158,33,119),(204605862,67,124),(221385158,33,119),(221387238,33,119)] (by decide +kernel)
private theorem g342 : Group 2 [16777488,16777488,1118208,1114112] 4 ((alphabet 2).drop 10) 143904 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g343 g346
private theorem g341 : Group 2 [16777488,16777488,1118208,1114112] 4 ((alphabet 2).drop 9) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g342 L m
private theorem g340 : Group 2 [16777488,16777488,1118208,1114112] 4 ((alphabet 2).drop 8) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g341 L m
private theorem g339 : Group 2 [16777488,16777488,1118208,1114112] 4 ((alphabet 2).drop 7) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g340 L m
private theorem g338 : Group 2 [16777488,16777488,1118208,1114112] 4 ((alphabet 2).drop 6) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g339 L m
private theorem g320 : Group 2 [16777488,16777488,1118208] 5 ((alphabet 2).drop 6) 1258016 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 7) g321 g338
private theorem g356 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 14) 139808 :=
  closeGroup [(125831070,70,60),(117441942,70,60),(125829510,41,51),(117441942,70,60),(50332038,41,51),(83890630,41,115),(125829510,41,51),(100664726,70,44),(117446102,56,83),(117445062,41,51),(117445062,41,51),(125835750,41,51)] (by decide +kernel)
private theorem g357 : Group 2 [16777488,16777488,1118208,1118208,69632] 3 ((alphabet 2).drop 13) 70176 :=
  closeGroup [(119670686,70,60),(52560782,70,60),(86115214,70,60),(52560782,70,60),(86115214,70,60),(186780590,70,92),(153224078,70,92),(153224078,70,92),(220337102,56,99),(129173406,70,60)] (by decide +kernel)
private theorem g355 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 13) 139808 :=
  fork (a:=69632) (tail:=(alphabet 2).drop 14) g356 g357
private theorem g358 : Group 2 [16777488,16777488,1118208,1118208,69648] 3 ((alphabet 2).drop 12) 70160 :=
  closeGroup [(102892950,70,60),(119670166,70,60),(119669126,69,60),(170002854,70,92),(186777990,69,92),(203555206,67,124),(220336582,33,127),(186780070,70,92),(220336582,33,127),(120784278,70,60),(129171846,69,60)] (by decide +kernel)
private theorem g354 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 12) 139808 :=
  fork (a:=69648) (tail:=(alphabet 2).drop 13) g355 g358
private theorem g359 : Group 2 [16777488,16777488,1118208,1118208,69888] 3 ((alphabet 2).drop 11) 69920 :=
  closeGroup [(102892950,70,60),(119670166,70,60),(170002854,70,92),(203555206,69,124),(186777990,67,92),(220336582,33,127),(119669126,67,60),(186780070,70,92),(220336582,33,127),(120784278,70,60),(187892102,70,60),(221450694,70,60),(129171846,67,60)] (by decide +kernel)
private theorem g353 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 11) 139808 :=
  fork (a:=69888) (tail:=(alphabet 2).drop 12) g354 g359
private theorem g360 : Group 2 [16777488,16777488,1118208,1118208,69904] 3 ((alphabet 2).drop 10) 69904 :=
  closeGroup [(237112758,70,108),(237110678,69,124),(237110678,67,124),(253892054,49,83),(237111718,69,124),(253891014,33,127),(237111718,67,124),(253891014,33,127),(253893094,41,51),(238224790,70,44),(255006166,56,83),(255005126,56,83),(255005126,56,83),(263395814,33,63)] (by decide +kernel)
private theorem g352 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 10) 139808 :=
  fork (a:=69904) (tail:=(alphabet 2).drop 11) g353 g360
private theorem g351 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 9) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 2).drop 10) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g352 L m
private theorem g350 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 8) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 2).drop 9) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g351 L m
private theorem g349 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 7) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1052672::(alphabet 2).drop 8) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g350 L m
private theorem g348 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 6) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 2).drop 7) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g349 L m
private theorem g347 : Group 2 [16777488,16777488,1118208,1118208] 4 ((alphabet 2).drop 5) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1118208::(alphabet 2).drop 6) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g348 L m
private theorem g319 : Group 2 [16777488,16777488,1118208] 5 ((alphabet 2).drop 5) 1258016 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g320 g347
private theorem g302 : Group 2 [16777488,16777488] 6 ((alphabet 2).drop 5) 2376224 :=
  fork (a:=1118208) (tail:=(alphabet 2).drop 6) g303 g319
private theorem g301 : Group 2 [16777488,16777488] 6 ((alphabet 2).drop 4) 2376224 := by
  intro L m; change L∈TraceBags15.bags 6 (16777216::(alphabet 2).drop 5) 2376224 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g302 L m
private theorem g300 : Group 2 [16777488,16777488] 6 ((alphabet 2).drop 3) 2376224 := by
  intro L m; change L∈TraceBags15.bags 6 (16777217::(alphabet 2).drop 4) 2376224 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g301 L m
private theorem g299 : Group 2 [16777488,16777488] 6 ((alphabet 2).drop 2) 2376224 := by
  intro L m; change L∈TraceBags15.bags 6 (16777232::(alphabet 2).drop 3) 2376224 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g300 L m
private theorem g298 : Group 2 [16777488,16777488] 6 ((alphabet 2).drop 1) 2376224 := by
  intro L m; change L∈TraceBags15.bags 6 (16777472::(alphabet 2).drop 2) 2376224 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g299 L m
private theorem g297 : Group 2 [16777488,16777488] 6 ((alphabet 2).drop 0) 2376224 := by
  intro L m; change L∈TraceBags15.bags 6 (16777488::(alphabet 2).drop 1) 2376224 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g298 L m
private theorem g133 : Group 2 [16777488] 7 ((alphabet 2).drop 0) 19153712 :=
  fork (a:=16777488) (tail:=(alphabet 2).drop 1) g134 g297
private theorem g1 : Group 2 [] 8 ((alphabet 2).drop 0) 35931200 :=
  fork (a:=16777488) (tail:=(alphabet 2).drop 1) g2 g133
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 8 (alphabet 2) (target 2)) : Good 2 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.NineCutForm2
