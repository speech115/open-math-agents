import FourWingPalette14
namespace Erdos23AdjacentNine.FourWingTickets14
open FourWingPalette14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g8 : Group [] 7 ((alphabet).drop 7) 2241331 :=
  closeGroup [] (by decide +kernel)
private theorem g10 : Group [1048576] 6 ((alphabet).drop 7) 1192755 :=
  closeGroup [] (by decide +kernel)
private theorem g13 : Group [1048576,1048576] 5 ((alphabet).drop 8) 144179 :=
  closeGroup [(260094,15,15),(247806,15,11),(223230,15,3),(247806,15,11),(83966,15,3),(149502,15,3),(223230,15,3)] (by decide +kernel)
private theorem g14 : Group [1048576,1048576,69888] 4 ((alphabet).drop 7) 74291 :=
  closeGroup [(231422,15,11),(247806,15,11),(100350,15,3),(215038,15,3),(198654,15,3),(215038,15,3),(149502,15,3),(223230,15,3)] (by decide +kernel)
private theorem g12 : Group [1048576,1048576] 5 ((alphabet).drop 7) 144179 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g13 g14
private theorem g11 : Group [1048576,1048576] 5 ((alphabet).drop 6) 144179 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144179 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g12 L m
private theorem g9 : Group [1048576] 6 ((alphabet).drop 6) 1192755 :=
  fork (a:=1048576) (tail:=(alphabet).drop 7) g10 g11
private theorem g7 : Group [] 7 ((alphabet).drop 6) 2241331 :=
  fork (a:=1048576) (tail:=(alphabet).drop 7) g8 g9
private theorem g17 : Group [1048577] 6 ((alphabet).drop 7) 1192754 :=
  closeGroup [] (by decide +kernel)
private theorem g20 : Group [1048577,1048576] 5 ((alphabet).drop 8) 144178 :=
  closeGroup [(260070,15,14),(247766,15,11),(247782,15,11),(223182,15,14),(223206,15,14),(247766,15,11),(247782,15,11),(83918,15,3),(83926,15,3),(83942,15,3),(149462,15,3),(149478,15,3),(223182,15,14),(223206,15,14)] (by decide +kernel)
private theorem g23 : Group [1048577,1048576,69888] 4 ((alphabet).drop 9) 74290 :=
  closeGroup [(231374,15,11),(231382,15,11),(231398,15,11),(247766,15,11),(247782,15,11),(100310,15,3),(100326,15,3),(214990,15,3),(214998,15,3),(215014,15,3)] (by decide +kernel)
private theorem g24 : Group [1048577,1048576,69888,69632] 3 ((alphabet).drop 8) 4658 :=
  closeGroup [(198606,15,3),(198630,15,3),(214990,15,3),(214998,15,3),(215014,15,3)] (by decide +kernel)
private theorem g22 : Group [1048577,1048576,69888] 4 ((alphabet).drop 8) 74290 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g23 g24
private theorem g25 : Group [1048577,1048576,69888,69888] 3 ((alphabet).drop 7) 4402 :=
  closeGroup [(149454,15,3),(149462,15,3),(149478,15,3),(223182,15,3),(223206,15,3)] (by decide +kernel)
private theorem g21 : Group [1048577,1048576,69888] 4 ((alphabet).drop 7) 74290 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g22 g25
private theorem g19 : Group [1048577,1048576] 5 ((alphabet).drop 7) 144178 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g20 g21
private theorem g18 : Group [1048577,1048576] 5 ((alphabet).drop 6) 144178 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144178 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g19 L m
private theorem g16 : Group [1048577] 6 ((alphabet).drop 6) 1192754 :=
  fork (a:=1048576) (tail:=(alphabet).drop 7) g17 g18
private theorem g29 : Group [1048577,1048577] 5 ((alphabet).drop 8) 144177 :=
  closeGroup [(259830,15,12),(246750,15,11),(247542,15,11),(222702,15,3),(222966,15,3),(246750,15,11),(247542,15,11),(82910,15,3),(83438,15,3),(148446,97,60),(83702,15,3),(149238,15,3),(222702,15,3),(222966,15,3)] (by decide +kernel)
private theorem g32 : Group [1048577,1048577,69888] 4 ((alphabet).drop 9) 74289 :=
  closeGroup [(230366,15,11),(230894,15,11),(246750,15,11),(231158,15,11),(247542,15,11),(99294,15,3),(100086,15,3),(213982,97,60),(214510,15,3),(214774,15,3)] (by decide +kernel)
private theorem g33 : Group [1048577,1048577,69888,69632] 3 ((alphabet).drop 8) 4657 :=
  closeGroup [(198126,15,3),(198390,15,3),(213982,97,60),(214510,15,3),(214774,15,3)] (by decide +kernel)
private theorem g31 : Group [1048577,1048577,69888] 4 ((alphabet).drop 8) 74289 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g32 g33
private theorem g34 : Group [1048577,1048577,69888,69888] 3 ((alphabet).drop 7) 4401 :=
  closeGroup [(148446,97,60),(148974,15,3),(149238,15,3),(222702,30,35),(222966,15,3)] (by decide +kernel)
private theorem g30 : Group [1048577,1048577,69888] 4 ((alphabet).drop 7) 74289 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g31 g34
private theorem g28 : Group [1048577,1048577] 5 ((alphabet).drop 7) 144177 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g29 g30
private theorem g27 : Group [1048577,1048577] 5 ((alphabet).drop 6) 144177 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g28 L m
private theorem g26 : Group [1048577,1048577] 5 ((alphabet).drop 5) 144177 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::(alphabet).drop 6) 144177 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g27 L m
private theorem g15 : Group [1048577] 6 ((alphabet).drop 5) 1192754 :=
  fork (a:=1048577) (tail:=(alphabet).drop 6) g16 g26
private theorem g6 : Group [] 7 ((alphabet).drop 5) 2241331 :=
  fork (a:=1048577) (tail:=(alphabet).drop 6) g7 g15
private theorem g38 : Group [1048592] 6 ((alphabet).drop 7) 1192739 :=
  closeGroup [] (by decide +kernel)
private theorem g41 : Group [1048592,1048576] 5 ((alphabet).drop 8) 144163 :=
  closeGroup [(260070,15,14),(247766,15,11),(247782,15,11),(223182,15,14),(223206,15,14),(247766,15,11),(247782,15,11),(83918,15,3),(83926,15,3),(83942,15,3),(149462,15,3),(149478,15,3),(223182,15,14),(223206,15,14)] (by decide +kernel)
private theorem g44 : Group [1048592,1048576,69888] 4 ((alphabet).drop 9) 74275 :=
  closeGroup [(231374,15,11),(231382,15,11),(231398,15,11),(247766,15,11),(247782,15,11),(100310,15,3),(100326,15,3),(214990,15,3),(214998,15,3),(215014,15,3)] (by decide +kernel)
private theorem g45 : Group [1048592,1048576,69888,69632] 3 ((alphabet).drop 8) 4643 :=
  closeGroup [(198606,15,3),(198630,15,3),(214990,15,3),(214998,15,3),(215014,15,3)] (by decide +kernel)
private theorem g43 : Group [1048592,1048576,69888] 4 ((alphabet).drop 8) 74275 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g44 g45
private theorem g46 : Group [1048592,1048576,69888,69888] 3 ((alphabet).drop 7) 4387 :=
  closeGroup [(149454,15,3),(149462,15,3),(149478,15,3),(223182,15,3),(223206,15,3)] (by decide +kernel)
private theorem g42 : Group [1048592,1048576,69888] 4 ((alphabet).drop 7) 74275 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g43 g46
private theorem g40 : Group [1048592,1048576] 5 ((alphabet).drop 7) 144163 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g41 g42
private theorem g39 : Group [1048592,1048576] 5 ((alphabet).drop 6) 144163 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144163 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g40 L m
private theorem g37 : Group [1048592] 6 ((alphabet).drop 6) 1192739 :=
  fork (a:=1048576) (tail:=(alphabet).drop 7) g38 g39
private theorem g51 : Group [1048592,1048577] 5 ((alphabet).drop 9) 144162 :=
  closeGroup [(258790,15,12),(259302,15,12),(246230,15,12),(246486,15,12),(246998,15,12),(246502,15,12),(247014,15,12),(221646,43,28),(222414,15,12),(221670,15,12),(221926,15,12),(222438,15,12)] (by decide +kernel)
private theorem g54 : Group [1048592,1048577,69632] 4 ((alphabet).drop 10) 74530 :=
  closeGroup [(246230,15,12),(246486,15,12),(246998,15,12),(246502,15,12),(247014,15,12)] (by decide +kernel)
private theorem g55 : Group [1048592,1048577,69632,65792] 3 ((alphabet).drop 9) 8738 :=
  closeGroup [(82382,15,3),(82638,15,3),(83150,15,3),(82390,15,3),(82406,15,3),(147926,15,3),(1131222,15,3),(1131734,15,3),(1131238,15,3),(1131750,15,3),(1196758,15,3),(1197270,15,3),(1196774,15,3),(1721574,80,51)] (by decide +kernel)
private theorem g53 : Group [1048592,1048577,69632] 4 ((alphabet).drop 9) 74530 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g54 g55
private theorem g56 : Group [1048592,1048577,69632,69632] 3 ((alphabet).drop 8) 4898 :=
  closeGroup [(221646,39,28),(222414,15,12),(221670,15,12),(221926,15,12),(222438,15,12)] (by decide +kernel)
private theorem g52 : Group [1048592,1048577,69632] 4 ((alphabet).drop 8) 74530 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g53 g56
private theorem g50 : Group [1048592,1048577] 5 ((alphabet).drop 8) 144162 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g51 g52
private theorem g60 : Group [1048592,1048577,69888] 4 ((alphabet).drop 10) 74274 :=
  closeGroup [(229838,15,11),(230094,15,11),(230606,15,11),(229846,15,11),(229862,15,11),(246230,15,11),(1278678,15,11),(1279190,15,11),(1278694,15,11),(1279206,15,11),(1295062,15,11),(1295574,15,11),(1295078,15,11),(1819878,80,55)] (by decide +kernel)
private theorem g61 : Group [1048592,1048577,69888,65792] 3 ((alphabet).drop 9) 8482 :=
  closeGroup [(98774,15,3),(1147606,15,3),(1148118,15,3),(1147622,15,3),(1672422,84,51),(737742,35,28),(213710,15,3),(738510,15,3),(213462,15,3),(737766,15,3),(1262294,15,3),(1262806,15,3),(1262310,15,3),(1787110,80,55)] (by decide +kernel)
private theorem g59 : Group [1048592,1048577,69888] 4 ((alphabet).drop 9) 74274 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g60 g61
private theorem g62 : Group [1048592,1048577,69888,69632] 3 ((alphabet).drop 8) 4642 :=
  closeGroup [(983502,39,28),(722126,15,3),(721382,15,3),(197350,15,3),(722150,15,3),(737742,35,28),(213710,15,3),(738510,15,3),(213462,15,3),(737766,15,3),(1262294,15,3),(1262806,15,3),(1262310,15,3),(1787110,80,55)] (by decide +kernel)
private theorem g58 : Group [1048592,1048577,69888] 4 ((alphabet).drop 8) 74274 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g59 g62
private theorem g63 : Group [1048592,1048577,69888,69888] 3 ((alphabet).drop 7) 4386 :=
  closeGroup [(934350,35,28),(410318,15,3),(672974,15,3),(410070,15,3),(672230,15,3),(1458902,35,44),(1197270,15,3),(1196774,15,3),(1721574,96,60),(1008078,35,28),(746702,35,28),(745958,35,28),(1270502,15,3),(1795302,96,60)] (by decide +kernel)
private theorem g57 : Group [1048592,1048577,69888] 4 ((alphabet).drop 7) 74274 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g58 g63
private theorem g49 : Group [1048592,1048577] 5 ((alphabet).drop 7) 144162 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g50 g57
private theorem g48 : Group [1048592,1048577] 5 ((alphabet).drop 6) 144162 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144162 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g49 L m
private theorem g47 : Group [1048592,1048577] 5 ((alphabet).drop 5) 144162 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::(alphabet).drop 6) 144162 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g48 L m
private theorem g36 : Group [1048592] 6 ((alphabet).drop 5) 1192739 :=
  fork (a:=1048577) (tail:=(alphabet).drop 6) g37 g47
private theorem g68 : Group [1048592,1048592] 5 ((alphabet).drop 8) 144147 :=
  closeGroup [(259830,15,12),(246750,15,11),(247542,15,11),(222702,15,3),(222966,15,3),(246750,15,11),(247542,15,11),(82910,15,3),(83438,15,3),(148446,98,60),(83702,15,3),(149238,15,3),(222702,15,3),(222966,15,3)] (by decide +kernel)
private theorem g71 : Group [1048592,1048592,69888] 4 ((alphabet).drop 9) 74259 :=
  closeGroup [(230366,15,11),(230894,15,11),(246750,15,11),(231158,15,11),(247542,15,11),(99294,15,3),(100086,15,3),(213982,98,60),(214510,15,3),(214774,15,3)] (by decide +kernel)
private theorem g72 : Group [1048592,1048592,69888,69632] 3 ((alphabet).drop 8) 4627 :=
  closeGroup [(198126,15,3),(198390,15,3),(213982,98,60),(214510,15,3),(214774,15,3)] (by decide +kernel)
private theorem g70 : Group [1048592,1048592,69888] 4 ((alphabet).drop 8) 74259 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g71 g72
private theorem g73 : Group [1048592,1048592,69888,69888] 3 ((alphabet).drop 7) 4371 :=
  closeGroup [(148446,98,60),(148974,15,3),(149238,15,3),(222702,29,35),(222966,15,3)] (by decide +kernel)
private theorem g69 : Group [1048592,1048592,69888] 4 ((alphabet).drop 7) 74259 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g70 g73
private theorem g67 : Group [1048592,1048592] 5 ((alphabet).drop 7) 144147 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g68 g69
private theorem g66 : Group [1048592,1048592] 5 ((alphabet).drop 6) 144147 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144147 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g67 L m
private theorem g65 : Group [1048592,1048592] 5 ((alphabet).drop 5) 144147 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::(alphabet).drop 6) 144147 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g66 L m
private theorem g64 : Group [1048592,1048592] 5 ((alphabet).drop 4) 144147 := by
  intro L m; change L∈TraceBags15.bags 5 (1048592::(alphabet).drop 5) 144147 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g65 L m
private theorem g35 : Group [1048592] 6 ((alphabet).drop 4) 1192739 :=
  fork (a:=1048592) (tail:=(alphabet).drop 5) g36 g64
private theorem g5 : Group [] 7 ((alphabet).drop 4) 2241331 :=
  fork (a:=1048592) (tail:=(alphabet).drop 5) g6 g35
private theorem g78 : Group [1048593] 6 ((alphabet).drop 7) 1192738 :=
  closeGroup [] (by decide +kernel)
private theorem g82 : Group [1048593,1048576] 5 ((alphabet).drop 9) 144162 :=
  closeGroup [(260038,15,14),(260070,15,14),(247750,15,14),(247766,15,14),(247750,15,14),(247750,15,14),(247782,15,14),(223182,15,14),(223174,15,14),(223174,15,14),(223174,15,14),(223206,15,14)] (by decide +kernel)
private theorem g85 : Group [1048593,1048576,69632] 4 ((alphabet).drop 10) 74530 :=
  closeGroup [(247750,15,14),(247766,15,14),(247750,15,14),(247750,15,14),(247782,15,14)] (by decide +kernel)
private theorem g86 : Group [1048593,1048576,69632,65792] 3 ((alphabet).drop 9) 8738 :=
  closeGroup [(83918,15,14),(83910,15,14),(83910,15,14),(83910,15,14),(83910,15,14),(149446,15,14),(1132502,15,14),(1132486,15,14),(1132486,15,14),(1132518,15,14),(1198038,15,14),(1198022,15,14),(1198022,15,14),(1722342,96,61)] (by decide +kernel)
private theorem g84 : Group [1048593,1048576,69632] 4 ((alphabet).drop 9) 74530 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g85 g86
private theorem g87 : Group [1048593,1048576,69632,69632] 3 ((alphabet).drop 8) 4898 :=
  closeGroup [(223182,15,14),(223174,15,14),(223174,15,14),(223174,15,14),(223206,15,14)] (by decide +kernel)
private theorem g83 : Group [1048593,1048576,69632] 4 ((alphabet).drop 8) 74530 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g84 g87
private theorem g81 : Group [1048593,1048576] 5 ((alphabet).drop 8) 144162 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g82 g83
private theorem g91 : Group [1048593,1048576,69888] 4 ((alphabet).drop 10) 74274 :=
  closeGroup [(231374,15,10),(231366,15,10),(231366,15,10),(231366,15,10),(231366,15,10),(247750,15,10),(1279958,15,10),(1279942,15,10),(1279942,15,10),(1279974,15,10),(1296342,15,10),(1296326,15,10),(1296326,15,10),(1820646,112,53)] (by decide +kernel)
private theorem g92 : Group [1048593,1048576,69888,65792] 3 ((alphabet).drop 9) 8482 :=
  closeGroup [(100294,15,10),(1148886,15,10),(1148870,15,10),(1148870,15,10),(1673190,84,51),(739278,15,10),(214982,15,10),(739270,15,10),(214982,15,10),(739270,15,10),(1263574,15,10),(1263558,15,10),(1263558,15,10),(1787878,96,61)] (by decide +kernel)
private theorem g90 : Group [1048593,1048576,69888] 4 ((alphabet).drop 9) 74274 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g91 g92
private theorem g93 : Group [1048593,1048576,69888,69632] 3 ((alphabet).drop 8) 4642 :=
  closeGroup [(985038,39,28),(722886,15,10),(722886,15,10),(198598,15,10),(722918,15,10),(739278,15,10),(214982,15,10),(739270,15,10),(214982,15,10),(739270,15,10),(1263574,15,10),(1263558,15,10),(1263558,15,10),(1787878,96,61)] (by decide +kernel)
private theorem g89 : Group [1048593,1048576,69888] 4 ((alphabet).drop 8) 74274 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g90 g93
private theorem g94 : Group [1048593,1048576,69888,69888] 3 ((alphabet).drop 7) 4386 :=
  closeGroup [(935886,15,3),(411590,15,2),(673734,15,2),(411590,15,2),(673734,15,2),(1460182,15,3),(1198022,15,2),(1198022,15,2),(1722342,96,61),(1009614,35,28),(747462,35,28),(747462,35,28),(1271750,15,2),(1796070,96,61)] (by decide +kernel)
private theorem g88 : Group [1048593,1048576,69888] 4 ((alphabet).drop 7) 74274 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g89 g94
private theorem g80 : Group [1048593,1048576] 5 ((alphabet).drop 7) 144162 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g81 g88
private theorem g79 : Group [1048593,1048576] 5 ((alphabet).drop 6) 144162 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144162 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g80 L m
private theorem g77 : Group [1048593] 6 ((alphabet).drop 6) 1192738 :=
  fork (a:=1048576) (tail:=(alphabet).drop 7) g78 g79
private theorem g99 : Group [1048593,1048577] 5 ((alphabet).drop 9) 144161 :=
  closeGroup [(259014,15,12),(259814,15,12),(246742,15,12),(247238,15,12),(246726,15,12),(247510,15,12),(247526,15,12),(222670,43,28),(222918,15,12),(222150,15,12),(222694,15,12),(222950,15,12)] (by decide +kernel)
private theorem g102 : Group [1048593,1048577,69632] 4 ((alphabet).drop 10) 74529 :=
  closeGroup [(246742,15,12),(247238,15,12),(246726,15,12),(247510,15,12),(247526,15,12)] (by decide +kernel)
private theorem g103 : Group [1048593,1048577,69632,65792] 3 ((alphabet).drop 9) 8737 :=
  closeGroup [(82894,15,12),(83406,15,12),(83654,15,12),(1131478,15,12),(1131974,15,12),(1131462,15,12),(1132006,15,12),(1197014,35,60),(1197510,15,12),(1721286,97,60),(1132246,15,12),(1132262,15,12),(1197782,15,12),(1722086,80,51)] (by decide +kernel)
private theorem g101 : Group [1048593,1048577,69632] 4 ((alphabet).drop 9) 74529 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g102 g103
private theorem g104 : Group [1048593,1048577,69632,69632] 3 ((alphabet).drop 8) 4897 :=
  closeGroup [(222670,39,28),(222918,15,12),(222150,15,12),(222694,15,12),(222950,15,12)] (by decide +kernel)
private theorem g100 : Group [1048593,1048577,69632] 4 ((alphabet).drop 8) 74529 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g101 g104
private theorem g98 : Group [1048593,1048577] 5 ((alphabet).drop 8) 144161 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g99 g100
private theorem g108 : Group [1048593,1048577,69888] 4 ((alphabet).drop 10) 74273 :=
  closeGroup [(230350,15,10),(230862,15,10),(231110,15,10),(1278934,15,10),(1279430,15,10),(1278918,15,10),(1279462,15,10),(1295318,15,10),(1295814,15,10),(1819590,97,60),(1279702,15,10),(1279718,15,10),(1296086,15,10),(1820390,80,55)] (by decide +kernel)
private theorem g109 : Group [1048593,1048577,69888,65792] 3 ((alphabet).drop 9) 8481 :=
  closeGroup [(1147862,15,10),(1148358,15,10),(1672134,15,10),(1148630,15,10),(1672934,84,51),(738254,35,28),(738766,35,28),(739014,15,10),(1262550,35,60),(1263046,15,10),(1786822,97,60),(1787366,80,55),(1263318,15,10),(1787622,80,55)] (by decide +kernel)
private theorem g107 : Group [1048593,1048577,69888] 4 ((alphabet).drop 9) 74273 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g108 g109
private theorem g110 : Group [1048593,1048577,69888,69632] 3 ((alphabet).drop 8) 4641 :=
  closeGroup [(984526,39,28),(984774,15,10),(721862,15,10),(722406,15,10),(722662,15,10),(738254,35,28),(738766,35,28),(739014,15,10),(1262550,35,60),(1263046,15,10),(1786822,97,60),(1787366,80,55),(1263318,15,10),(1787622,80,55)] (by decide +kernel)
private theorem g106 : Group [1048593,1048577,69888] 4 ((alphabet).drop 8) 74273 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g107 g110
private theorem g111 : Group [1048593,1048577,69888,69888] 3 ((alphabet).drop 7) 4385 :=
  closeGroup [(934862,35,28),(935374,35,28),(935622,30,19),(1459158,35,44),(1459654,30,35),(1721286,97,60),(1721830,96,61),(1459926,35,44),(1722086,96,61),(1009102,35,28),(1009350,35,28),(1795014,97,60),(1795558,28,35),(1795814,96,61)] (by decide +kernel)
private theorem g105 : Group [1048593,1048577,69888] 4 ((alphabet).drop 7) 74273 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g106 g111
private theorem g97 : Group [1048593,1048577] 5 ((alphabet).drop 7) 144161 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g98 g105
private theorem g96 : Group [1048593,1048577] 5 ((alphabet).drop 6) 144161 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144161 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g97 L m
private theorem g95 : Group [1048593,1048577] 5 ((alphabet).drop 5) 144161 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::(alphabet).drop 6) 144161 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g96 L m
private theorem g76 : Group [1048593] 6 ((alphabet).drop 5) 1192738 :=
  fork (a:=1048577) (tail:=(alphabet).drop 6) g77 g95
private theorem g117 : Group [1048593,1048592] 5 ((alphabet).drop 9) 144146 :=
  closeGroup [(259782,15,12),(259814,15,12),(246742,15,12),(246726,15,12),(247494,15,12),(247510,15,12),(247526,15,12),(222670,43,28),(222662,15,12),(222694,15,12),(222918,15,12),(222950,15,12)] (by decide +kernel)
private theorem g120 : Group [1048593,1048592,69632] 4 ((alphabet).drop 10) 74514 :=
  closeGroup [(246742,15,12),(246726,15,12),(247494,15,12),(247510,15,12),(247526,15,12)] (by decide +kernel)
private theorem g121 : Group [1048593,1048592,69632,65792] 3 ((alphabet).drop 9) 8722 :=
  closeGroup [(82894,15,12),(83406,15,12),(1131478,15,12),(1131462,15,12),(1131974,15,12),(1132006,15,12),(1197014,35,60),(1721286,98,60),(83654,15,12),(673478,15,12),(1132246,15,12),(1132262,15,12),(1197782,15,12),(1722086,80,51)] (by decide +kernel)
private theorem g119 : Group [1048593,1048592,69632] 4 ((alphabet).drop 9) 74514 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g120 g121
private theorem g122 : Group [1048593,1048592,69632,69632] 3 ((alphabet).drop 8) 4882 :=
  closeGroup [(222670,39,28),(222662,15,12),(222694,15,12),(222918,15,12),(222950,15,12)] (by decide +kernel)
private theorem g118 : Group [1048593,1048592,69632] 4 ((alphabet).drop 8) 74514 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g119 g122
private theorem g116 : Group [1048593,1048592] 5 ((alphabet).drop 8) 144146 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g117 g118
private theorem g126 : Group [1048593,1048592,69888] 4 ((alphabet).drop 10) 74258 :=
  closeGroup [(230350,15,10),(230862,15,10),(1278934,15,10),(1278918,15,10),(1279430,15,10),(1279462,15,10),(1295318,15,10),(1819590,98,60),(231110,15,10),(771782,15,10),(1279702,15,10),(1279718,15,10),(1296086,15,10),(1820390,80,55)] (by decide +kernel)
private theorem g127 : Group [1048593,1048592,69888,65792] 3 ((alphabet).drop 9) 8466 :=
  closeGroup [(1147862,15,10),(1672134,15,10),(624326,15,10),(1148630,15,10),(1672934,84,51),(738254,35,28),(738766,35,28),(1262550,35,60),(1786822,98,60),(1263046,15,10),(1787366,80,55),(739014,15,10),(1263318,15,10),(1787622,80,55)] (by decide +kernel)
private theorem g125 : Group [1048593,1048592,69888] 4 ((alphabet).drop 9) 74258 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g126 g127
private theorem g128 : Group [1048593,1048592,69888,69632] 3 ((alphabet).drop 8) 4626 :=
  closeGroup [(984526,39,28),(460230,15,10),(722406,15,10),(984774,15,10),(722662,15,10),(738254,35,28),(738766,35,28),(1262550,35,60),(1786822,98,60),(1263046,15,10),(1787366,80,55),(739014,15,10),(1263318,15,10),(1787622,80,55)] (by decide +kernel)
private theorem g124 : Group [1048593,1048592,69888] 4 ((alphabet).drop 8) 74258 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g125 g128
private theorem g129 : Group [1048593,1048592,69888,69888] 3 ((alphabet).drop 7) 4370 :=
  closeGroup [(934862,35,28),(935374,35,28),(1459158,35,44),(1721286,98,60),(1459654,29,35),(1721830,96,61),(935622,29,19),(1459926,35,44),(1722086,96,61),(1009102,35,28),(1533382,29,35),(1795558,28,35),(1009350,35,28),(1795814,96,61)] (by decide +kernel)
private theorem g123 : Group [1048593,1048592,69888] 4 ((alphabet).drop 7) 74258 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g124 g129
private theorem g115 : Group [1048593,1048592] 5 ((alphabet).drop 7) 144146 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g116 g123
private theorem g114 : Group [1048593,1048592] 5 ((alphabet).drop 6) 144146 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144146 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g115 L m
private theorem g113 : Group [1048593,1048592] 5 ((alphabet).drop 5) 144146 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::(alphabet).drop 6) 144146 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g114 L m
private theorem g112 : Group [1048593,1048592] 5 ((alphabet).drop 4) 144146 := by
  intro L m; change L∈TraceBags15.bags 5 (1048592::(alphabet).drop 5) 144146 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g113 L m
private theorem g75 : Group [1048593] 6 ((alphabet).drop 4) 1192738 :=
  fork (a:=1048592) (tail:=(alphabet).drop 5) g76 g112
private theorem g136 : Group [1048593,1048593] 5 ((alphabet).drop 9) 144145 :=
  closeGroup [(259302,15,12),(259830,15,12),(246750,15,12),(246486,15,12),(246486,15,12),(247014,15,12),(247542,15,12),(221646,43,28),(222702,43,28),(222438,15,12),(222438,15,12),(222966,15,12)] (by decide +kernel)
private theorem g139 : Group [1048593,1048593,69632] 4 ((alphabet).drop 10) 74513 :=
  closeGroup [(246750,15,12),(246486,15,12),(246486,15,12),(247014,15,12),(247542,15,12)] (by decide +kernel)
private theorem g140 : Group [1048593,1048593,69632,65792] 3 ((alphabet).drop 9) 8721 :=
  closeGroup [(1131486,35,60),(1130958,15,12),(1130958,15,12),(1132014,28,35),(1721310,35,60),(1131222,15,12),(1131750,15,12),(1721046,35,60),(1131222,15,12),(1131750,15,12),(1721046,35,60),(1721574,80,51),(1132278,15,12),(1722102,80,51)] (by decide +kernel)
private theorem g138 : Group [1048593,1048593,69632] 4 ((alphabet).drop 9) 74513 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g139 g140
private theorem g141 : Group [1048593,1048593,69632,69632] 3 ((alphabet).drop 8) 4881 :=
  closeGroup [(221646,39,28),(222702,39,28),(222438,15,12),(222438,15,12),(222966,15,12)] (by decide +kernel)
private theorem g137 : Group [1048593,1048593,69632] 4 ((alphabet).drop 8) 74513 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g138 g141
private theorem g135 : Group [1048593,1048593] 5 ((alphabet).drop 8) 144145 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g136 g137
private theorem g145 : Group [1048593,1048593,69888] 4 ((alphabet).drop 10) 74257 :=
  closeGroup [(1278942,35,60),(1278414,15,8),(1278414,15,8),(1279470,28,35),(1819614,35,60),(1278678,15,8),(1279206,15,8),(1819350,15,12),(1278678,15,8),(1279206,15,8),(1819350,15,12),(1819878,80,55),(1279734,15,8),(1820406,80,55)] (by decide +kernel)
private theorem g146 : Group [1048593,1048593,69888,65792] 3 ((alphabet).drop 9) 8465 :=
  closeGroup [(1672158,35,60),(1671894,84,51),(1671894,84,51),(1672422,84,51),(1672950,84,51),(1786846,35,60),(1786318,35,28),(1786318,35,28),(1787374,28,35),(1786582,35,60),(1787110,80,55),(1786582,35,60),(1787110,80,55),(1787638,80,55)] (by decide +kernel)
private theorem g144 : Group [1048593,1048593,69888] 4 ((alphabet).drop 9) 74257 :=
  fork (a:=65792) (tail:=(alphabet).drop 10) g145 g146
private theorem g147 : Group [1048593,1048593,69888,69632] 3 ((alphabet).drop 8) 4625 :=
  closeGroup [(983502,39,28),(984558,39,28),(984294,39,28),(984294,39,28),(984822,28,19),(1786846,35,60),(1786318,35,28),(1786318,35,28),(1787374,28,35),(1786582,35,60),(1787110,80,55),(1786582,35,60),(1787110,80,55),(1787638,80,55)] (by decide +kernel)
private theorem g143 : Group [1048593,1048593,69888] 4 ((alphabet).drop 8) 74257 :=
  fork (a:=69632) (tail:=(alphabet).drop 9) g144 g147
private theorem g148 : Group [1048593,1048593,69888,69888] 3 ((alphabet).drop 7) 4369 :=
  closeGroup [(1983454,35,60),(1982926,35,28),(1982926,35,28),(1983982,28,35),(1983190,35,44),(1983718,80,63),(1983190,35,44),(1983718,80,63),(1984246,28,19),(2056654,35,28),(2057710,28,35),(2057446,28,35),(2057446,28,35),(2057974,80,31)] (by decide +kernel)
private theorem g142 : Group [1048593,1048593,69888] 4 ((alphabet).drop 7) 74257 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g143 g148
private theorem g134 : Group [1048593,1048593] 5 ((alphabet).drop 7) 144145 :=
  fork (a:=69888) (tail:=(alphabet).drop 8) g135 g142
private theorem g133 : Group [1048593,1048593] 5 ((alphabet).drop 6) 144145 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(alphabet).drop 7) 144145 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g134 L m
private theorem g132 : Group [1048593,1048593] 5 ((alphabet).drop 5) 144145 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::(alphabet).drop 6) 144145 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g133 L m
private theorem g131 : Group [1048593,1048593] 5 ((alphabet).drop 4) 144145 := by
  intro L m; change L∈TraceBags15.bags 5 (1048592::(alphabet).drop 5) 144145 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g132 L m
private theorem g130 : Group [1048593,1048593] 5 ((alphabet).drop 3) 144145 := by
  intro L m; change L∈TraceBags15.bags 5 (1048593::(alphabet).drop 4) 144145 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g131 L m
private theorem g74 : Group [1048593] 6 ((alphabet).drop 3) 1192738 :=
  fork (a:=1048593) (tail:=(alphabet).drop 4) g75 g130
private theorem g4 : Group [] 7 ((alphabet).drop 3) 2241331 :=
  fork (a:=1048593) (tail:=(alphabet).drop 4) g5 g74
private theorem g3 : Group [] 7 ((alphabet).drop 2) 2241331 := by
  intro L m; change L∈TraceBags15.bags 7 (16777216::(alphabet).drop 3) 2241331 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g4 L m
private theorem g2 : Group [] 7 ((alphabet).drop 1) 2241331 := by
  intro L m; change L∈TraceBags15.bags 7 (16842752::(alphabet).drop 2) 2241331 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g3 L m
private theorem g1 : Group [] 7 ((alphabet).drop 0) 2241331 := by
  intro L m; change L∈TraceBags15.bags 7 (17825792::(alphabet).drop 1) 2241331 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g2 L m
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 (alphabet) (target)) : Good L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.FourWingTickets14
