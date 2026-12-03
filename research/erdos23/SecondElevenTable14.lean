import ElevenCases14
namespace Erdos23AdjacentNine.SecondElevenTable14
open TripleModel14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group ElevenPalettes14.second [] 7 ((ElevenPalettes14.second.alphabet).drop 4) 35791633 :=
  closeGroup ElevenPalettes14.second [(260094,35,51),(260094,35,51),(260094,35,51),(260094,92,12),(260094,92,12),(260094,92,12),(260094,92,12)] (by decide +kernel)
private theorem g6 : Group ElevenPalettes14.second [16781312] 6 ((ElevenPalettes14.second.alphabet).drop 3) 19010321 :=
  closeGroup ElevenPalettes14.second [(260086,35,51),(260086,35,51),(260086,35,51),(260062,92,12),(260086,92,12),(260062,92,12),(260086,92,12),(260094,35,51),(260094,35,51),(260094,35,51),(260094,92,12),(260094,92,12)] (by decide +kernel)
private theorem g4 : Group ElevenPalettes14.second [] 7 ((ElevenPalettes14.second.alphabet).drop 3) 35791633 :=
  fork ElevenPalettes14.second (a:=16781312) (tail:=(ElevenPalettes14.second.alphabet).drop 4) g5 g6
private theorem g9 : Group ElevenPalettes14.second [16842752] 6 ((ElevenPalettes14.second.alphabet).drop 4) 18948881 :=
  closeGroup ElevenPalettes14.second [(260086,35,51),(260086,35,51),(260086,35,51),(260086,92,12),(260086,92,12),(260086,92,12),(260086,92,12)] (by decide +kernel)
private theorem g10 : Group ElevenPalettes14.second [16842752,16781312] 5 ((ElevenPalettes14.second.alphabet).drop 3) 2167569 :=
  closeGroup ElevenPalettes14.second [(259574,35,51),(259830,39,19),(259830,39,19),(259574,35,51),(259830,39,19),(259574,35,51),(259830,39,19),(259574,92,12),(259830,39,19),(259574,92,12),(259830,39,19)] (by decide +kernel)
private theorem g8 : Group ElevenPalettes14.second [16842752] 6 ((ElevenPalettes14.second.alphabet).drop 3) 18948881 :=
  fork ElevenPalettes14.second (a:=16781312) (tail:=(ElevenPalettes14.second.alphabet).drop 4) g9 g10
private theorem g11 : Group ElevenPalettes14.second [16842752,16842752] 5 ((ElevenPalettes14.second.alphabet).drop 2) 2106129 :=
  closeGroup ElevenPalettes14.second [(260094,35,51),(260094,35,51),(260094,35,51),(260094,92,12),(260094,92,12)] (by decide +kernel)
private theorem g7 : Group ElevenPalettes14.second [16842752] 6 ((ElevenPalettes14.second.alphabet).drop 2) 18948881 :=
  fork ElevenPalettes14.second (a:=16842752) (tail:=(ElevenPalettes14.second.alphabet).drop 3) g8 g11
private theorem g3 : Group ElevenPalettes14.second [] 7 ((ElevenPalettes14.second.alphabet).drop 2) 35791633 :=
  fork ElevenPalettes14.second (a:=16842752) (tail:=(ElevenPalettes14.second.alphabet).drop 3) g4 g7
private theorem g15 : Group ElevenPalettes14.second [16846848] 6 ((ElevenPalettes14.second.alphabet).drop 4) 18944785 :=
  closeGroup ElevenPalettes14.second [(260070,35,51),(260086,39,19),(260086,39,19),(260070,35,51),(260086,39,19),(260070,35,51),(260086,39,19),(260070,92,12),(260086,39,19),(260070,92,12),(260086,39,19)] (by decide +kernel)
private theorem g16 : Group ElevenPalettes14.second [16846848,16781312] 5 ((ElevenPalettes14.second.alphabet).drop 3) 2163473 :=
  closeGroup ElevenPalettes14.second [(260086,39,19),(260086,39,19),(260086,39,19),(260086,39,19),(260086,39,19),(260086,39,19)] (by decide +kernel)
private theorem g14 : Group ElevenPalettes14.second [16846848] 6 ((ElevenPalettes14.second.alphabet).drop 3) 18944785 :=
  fork ElevenPalettes14.second (a:=16781312) (tail:=(ElevenPalettes14.second.alphabet).drop 4) g15 g16
private theorem g17 : Group ElevenPalettes14.second [16846848,16842752] 5 ((ElevenPalettes14.second.alphabet).drop 2) 2102033 :=
  closeGroup ElevenPalettes14.second [(260086,39,19),(260086,39,19),(260086,39,19),(260086,39,19),(260086,39,19),(260086,39,19)] (by decide +kernel)
private theorem g13 : Group ElevenPalettes14.second [16846848] 6 ((ElevenPalettes14.second.alphabet).drop 2) 18944785 :=
  fork ElevenPalettes14.second (a:=16842752) (tail:=(ElevenPalettes14.second.alphabet).drop 3) g14 g17
private theorem g18 : Group ElevenPalettes14.second [16846848,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 1) 2097937 :=
  closeGroup ElevenPalettes14.second [(260094,39,3),(260094,39,3),(260094,39,3),(260094,39,3),(260094,39,3),(260094,39,3)] (by decide +kernel)
private theorem g12 : Group ElevenPalettes14.second [16846848] 6 ((ElevenPalettes14.second.alphabet).drop 1) 18944785 :=
  fork ElevenPalettes14.second (a:=16846848) (tail:=(ElevenPalettes14.second.alphabet).drop 2) g13 g18
private theorem g2 : Group ElevenPalettes14.second [] 7 ((ElevenPalettes14.second.alphabet).drop 1) 35791633 :=
  fork ElevenPalettes14.second (a:=16846848) (tail:=(ElevenPalettes14.second.alphabet).drop 2) g3 g12
private theorem g24 : Group ElevenPalettes14.second [17825792] 6 ((ElevenPalettes14.second.alphabet).drop 5) 17965841 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g29 : Group ElevenPalettes14.second [17825792,16777216] 5 ((ElevenPalettes14.second.alphabet).drop 8) 1188625 :=
  closeGroup ElevenPalettes14.second [(163836,39,11),(819196,39,27),(1343484,39,43),(1736700,35,58),(819196,39,27),(819196,39,27),(1736700,35,58),(1736700,35,58),(1736700,35,58),(1736700,35,27)] (by decide +kernel)
private theorem g30 : Group ElevenPalettes14.second [17825792,16777216,1048577] 4 ((ElevenPalettes14.second.alphabet).drop 7) 140048 :=
  closeGroup ElevenPalettes14.second [(163836,39,11),(819196,39,27),(1343484,39,43),(1736700,35,58),(819196,39,27),(1736700,35,58),(1736700,35,58)] (by decide +kernel)
private theorem g28 : Group ElevenPalettes14.second [17825792,16777216] 5 ((ElevenPalettes14.second.alphabet).drop 7) 1188625 :=
  fork ElevenPalettes14.second (a:=1048577) (tail:=(ElevenPalettes14.second.alphabet).drop 8) g29 g30
private theorem g31 : Group ElevenPalettes14.second [17825792,16777216,1048592] 4 ((ElevenPalettes14.second.alphabet).drop 6) 140033 :=
  closeGroup ElevenPalettes14.second [(163836,39,11),(819196,39,27),(1343484,39,43),(1736700,35,58),(819196,39,27),(1736700,35,58),(1736700,35,58)] (by decide +kernel)
private theorem g27 : Group ElevenPalettes14.second [17825792,16777216] 5 ((ElevenPalettes14.second.alphabet).drop 6) 1188625 :=
  fork ElevenPalettes14.second (a:=1048592) (tail:=(ElevenPalettes14.second.alphabet).drop 7) g28 g31
private theorem g32 : Group ElevenPalettes14.second [17825792,16777216,1048593] 4 ((ElevenPalettes14.second.alphabet).drop 5) 140032 :=
  closeGroup ElevenPalettes14.second [(819196,28,7),(688124,28,7),(163836,28,7),(819196,28,7),(1343484,28,7),(1736700,35,58),(819196,39,27),(1736700,35,58)] (by decide +kernel)
private theorem g26 : Group ElevenPalettes14.second [17825792,16777216] 5 ((ElevenPalettes14.second.alphabet).drop 5) 1188625 :=
  fork ElevenPalettes14.second (a:=1048593) (tail:=(ElevenPalettes14.second.alphabet).drop 6) g27 g32
private theorem g25 : Group ElevenPalettes14.second [17825792,16777216] 5 ((ElevenPalettes14.second.alphabet).drop 4) 1188625 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.second.alphabet).drop 5) 1188625 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g26 L m
private theorem g23 : Group ElevenPalettes14.second [17825792] 6 ((ElevenPalettes14.second.alphabet).drop 4) 17965841 :=
  fork ElevenPalettes14.second (a:=16777216) (tail:=(ElevenPalettes14.second.alphabet).drop 5) g24 g25
private theorem g38 : Group ElevenPalettes14.second [17825792,16781312] 5 ((ElevenPalettes14.second.alphabet).drop 8) 1184529 :=
  closeGroup ElevenPalettes14.second [(818684,39,19),(1408508,39,35),(1736188,35,58),(229244,39,11),(229244,39,11),(819068,39,27),(819068,39,27),(1736572,35,58),(1736572,35,58),(1736572,35,58),(1736572,35,27)] (by decide +kernel)
private theorem g39 : Group ElevenPalettes14.second [17825792,16781312,1048577] 4 ((ElevenPalettes14.second.alphabet).drop 7) 135952 :=
  closeGroup ElevenPalettes14.second [(818684,39,19),(1408508,39,35),(1736188,35,58),(229244,39,11),(819068,39,27),(1736572,35,58),(1736572,35,58)] (by decide +kernel)
private theorem g37 : Group ElevenPalettes14.second [17825792,16781312] 5 ((ElevenPalettes14.second.alphabet).drop 7) 1184529 :=
  fork ElevenPalettes14.second (a:=1048577) (tail:=(ElevenPalettes14.second.alphabet).drop 8) g38 g39
private theorem g40 : Group ElevenPalettes14.second [17825792,16781312,1048592] 4 ((ElevenPalettes14.second.alphabet).drop 6) 135937 :=
  closeGroup ElevenPalettes14.second [(818684,39,19),(1408508,39,35),(1736188,35,58),(229244,39,11),(819068,39,27),(1736572,35,58),(1736572,35,58)] (by decide +kernel)
private theorem g36 : Group ElevenPalettes14.second [17825792,16781312] 5 ((ElevenPalettes14.second.alphabet).drop 6) 1184529 :=
  fork ElevenPalettes14.second (a:=1048592) (tail:=(ElevenPalettes14.second.alphabet).drop 7) g37 g40
private theorem g41 : Group ElevenPalettes14.second [17825792,16781312,1048593] 4 ((ElevenPalettes14.second.alphabet).drop 5) 135936 :=
  closeGroup ElevenPalettes14.second [(818684,92,5),(1408508,39,35),(1736188,35,58),(229244,39,11),(819068,39,27),(1736572,35,58)] (by decide +kernel)
private theorem g35 : Group ElevenPalettes14.second [17825792,16781312] 5 ((ElevenPalettes14.second.alphabet).drop 5) 1184529 :=
  fork ElevenPalettes14.second (a:=1048593) (tail:=(ElevenPalettes14.second.alphabet).drop 6) g36 g41
private theorem g34 : Group ElevenPalettes14.second [17825792,16781312] 5 ((ElevenPalettes14.second.alphabet).drop 4) 1184529 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.second.alphabet).drop 5) 1184529 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g35 L m
private theorem g33 : Group ElevenPalettes14.second [17825792,16781312] 5 ((ElevenPalettes14.second.alphabet).drop 3) 1184529 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::(ElevenPalettes14.second.alphabet).drop 4) 1184529 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g34 L m
private theorem g22 : Group ElevenPalettes14.second [17825792] 6 ((ElevenPalettes14.second.alphabet).drop 3) 17965841 :=
  fork ElevenPalettes14.second (a:=16781312) (tail:=(ElevenPalettes14.second.alphabet).drop 4) g23 g33
private theorem g48 : Group ElevenPalettes14.second [17825792,16842752] 5 ((ElevenPalettes14.second.alphabet).drop 8) 1123089 :=
  closeGroup ElevenPalettes14.second [(262012,39,11),(1146748,39,35),(1736572,35,58),(229244,39,11),(229244,39,11),(819068,39,27),(819068,39,27),(1736572,35,58),(1736572,35,58),(1736572,35,58),(1736572,35,27)] (by decide +kernel)
private theorem g49 : Group ElevenPalettes14.second [17825792,16842752,1048577] 4 ((ElevenPalettes14.second.alphabet).drop 7) 74512 :=
  closeGroup ElevenPalettes14.second [(262012,39,11),(1146748,39,35),(1736572,35,58),(229244,39,11),(819068,39,27),(1736572,35,58),(1736572,35,58)] (by decide +kernel)
private theorem g47 : Group ElevenPalettes14.second [17825792,16842752] 5 ((ElevenPalettes14.second.alphabet).drop 7) 1123089 :=
  fork ElevenPalettes14.second (a:=1048577) (tail:=(ElevenPalettes14.second.alphabet).drop 8) g48 g49
private theorem g50 : Group ElevenPalettes14.second [17825792,16842752,1048592] 4 ((ElevenPalettes14.second.alphabet).drop 6) 74497 :=
  closeGroup ElevenPalettes14.second [(262012,39,11),(1146748,39,35),(1736572,35,58),(229244,39,11),(819068,39,27),(1736572,35,58),(1736572,35,58)] (by decide +kernel)
private theorem g46 : Group ElevenPalettes14.second [17825792,16842752] 5 ((ElevenPalettes14.second.alphabet).drop 6) 1123089 :=
  fork ElevenPalettes14.second (a:=1048592) (tail:=(ElevenPalettes14.second.alphabet).drop 7) g47 g50
private theorem g51 : Group ElevenPalettes14.second [17825792,16842752,1048593] 4 ((ElevenPalettes14.second.alphabet).drop 5) 74496 :=
  closeGroup ElevenPalettes14.second [(262012,39,11),(1146748,92,5),(1736572,35,58),(229244,39,11),(819068,39,27),(1736572,35,58)] (by decide +kernel)
private theorem g45 : Group ElevenPalettes14.second [17825792,16842752] 5 ((ElevenPalettes14.second.alphabet).drop 5) 1123089 :=
  fork ElevenPalettes14.second (a:=1048593) (tail:=(ElevenPalettes14.second.alphabet).drop 6) g46 g51
private theorem g44 : Group ElevenPalettes14.second [17825792,16842752] 5 ((ElevenPalettes14.second.alphabet).drop 4) 1123089 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.second.alphabet).drop 5) 1123089 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g45 L m
private theorem g43 : Group ElevenPalettes14.second [17825792,16842752] 5 ((ElevenPalettes14.second.alphabet).drop 3) 1123089 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::(ElevenPalettes14.second.alphabet).drop 4) 1123089 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g44 L m
private theorem g42 : Group ElevenPalettes14.second [17825792,16842752] 5 ((ElevenPalettes14.second.alphabet).drop 2) 1123089 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::(ElevenPalettes14.second.alphabet).drop 3) 1123089 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g43 L m
private theorem g21 : Group ElevenPalettes14.second [17825792] 6 ((ElevenPalettes14.second.alphabet).drop 2) 17965841 :=
  fork ElevenPalettes14.second (a:=16842752) (tail:=(ElevenPalettes14.second.alphabet).drop 3) g22 g42
private theorem g60 : Group ElevenPalettes14.second [17825792,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 9) 1118993 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g63 : Group ElevenPalettes14.second [17825792,16846848,1048576] 4 ((ElevenPalettes14.second.alphabet).drop 10) 70417 :=
  closeGroup ElevenPalettes14.second [(261756,39,11),(261756,39,11),(851580,39,19),(851580,39,19),(1736316,35,58),(1736316,35,58),(1736316,35,58),(1736316,35,27),(262012,39,11),(262012,39,11)] (by decide +kernel)
private theorem g64 : Group ElevenPalettes14.second [17825792,16846848,1048576,69888] 3 ((ElevenPalettes14.second.alphabet).drop 9) 529 :=
  closeGroup ElevenPalettes14.second [(1736572,35,58),(1736572,39,11),(1736572,39,11),(1736572,39,11),(1736572,39,11)] (by decide +kernel)
private theorem g62 : Group ElevenPalettes14.second [17825792,16846848,1048576] 4 ((ElevenPalettes14.second.alphabet).drop 9) 70417 :=
  fork ElevenPalettes14.second (a:=69888) (tail:=(ElevenPalettes14.second.alphabet).drop 10) g63 g64
private theorem g61 : Group ElevenPalettes14.second [17825792,16846848,1048576] 4 ((ElevenPalettes14.second.alphabet).drop 8) 70417 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(ElevenPalettes14.second.alphabet).drop 9) 70417 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g62 L m
private theorem g59 : Group ElevenPalettes14.second [17825792,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 8) 1118993 :=
  fork ElevenPalettes14.second (a:=1048576) (tail:=(ElevenPalettes14.second.alphabet).drop 9) g60 g61
private theorem g65 : Group ElevenPalettes14.second [17825792,16846848,1048577] 4 ((ElevenPalettes14.second.alphabet).drop 7) 70416 :=
  closeGroup ElevenPalettes14.second [(261756,39,11),(851580,39,19),(1736316,35,58),(1736316,35,58),(262012,39,11),(1736572,35,58),(1736572,39,11)] (by decide +kernel)
private theorem g58 : Group ElevenPalettes14.second [17825792,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 7) 1118993 :=
  fork ElevenPalettes14.second (a:=1048577) (tail:=(ElevenPalettes14.second.alphabet).drop 8) g59 g65
private theorem g66 : Group ElevenPalettes14.second [17825792,16846848,1048592] 4 ((ElevenPalettes14.second.alphabet).drop 6) 70401 :=
  closeGroup ElevenPalettes14.second [(261756,39,11),(851580,39,19),(1736316,35,58),(1736316,35,58),(262012,39,11),(1736572,35,58),(1736572,39,11)] (by decide +kernel)
private theorem g57 : Group ElevenPalettes14.second [17825792,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 6) 1118993 :=
  fork ElevenPalettes14.second (a:=1048592) (tail:=(ElevenPalettes14.second.alphabet).drop 7) g58 g66
private theorem g67 : Group ElevenPalettes14.second [17825792,16846848,1048593] 4 ((ElevenPalettes14.second.alphabet).drop 5) 70400 :=
  closeGroup ElevenPalettes14.second [(261756,39,11),(851580,39,19),(1736316,35,58),(262012,39,11),(1736572,35,58)] (by decide +kernel)
private theorem g56 : Group ElevenPalettes14.second [17825792,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 5) 1118993 :=
  fork ElevenPalettes14.second (a:=1048593) (tail:=(ElevenPalettes14.second.alphabet).drop 6) g57 g67
private theorem g55 : Group ElevenPalettes14.second [17825792,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 4) 1118993 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.second.alphabet).drop 5) 1118993 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g56 L m
private theorem g54 : Group ElevenPalettes14.second [17825792,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 3) 1118993 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::(ElevenPalettes14.second.alphabet).drop 4) 1118993 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g55 L m
private theorem g53 : Group ElevenPalettes14.second [17825792,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 2) 1118993 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::(ElevenPalettes14.second.alphabet).drop 3) 1118993 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g54 L m
private theorem g52 : Group ElevenPalettes14.second [17825792,16846848] 5 ((ElevenPalettes14.second.alphabet).drop 1) 1118993 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::(ElevenPalettes14.second.alphabet).drop 2) 1118993 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g53 L m
private theorem g20 : Group ElevenPalettes14.second [17825792] 6 ((ElevenPalettes14.second.alphabet).drop 1) 17965841 :=
  fork ElevenPalettes14.second (a:=16846848) (tail:=(ElevenPalettes14.second.alphabet).drop 2) g21 g52
private theorem g79 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 11) 140049 :=
  closeGroup ElevenPalettes14.second [(260094,7,15),(1288190,7,43),(1820670,35,60),(1685502,7,51),(1796094,35,60)] (by decide +kernel)
private theorem g80 : Group ElevenPalettes14.second [17825792,17825792,69632] 4 ((ElevenPalettes14.second.alphabet).drop 10) 70417 :=
  closeGroup ElevenPalettes14.second [(255998,7,15),(255998,7,15),(845822,7,23),(845822,7,23),(1730558,35,60),(1730558,7,7),(1730558,7,7),(1730558,7,7),(260094,7,15),(260094,7,15)] (by decide +kernel)
private theorem g78 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 10) 140049 :=
  fork ElevenPalettes14.second (a:=69632) (tail:=(ElevenPalettes14.second.alphabet).drop 11) g79 g80
private theorem g85 : Group ElevenPalettes14.second [17825792,17825792,69888] 4 ((ElevenPalettes14.second.alphabet).drop 13) 70161 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g88 : Group ElevenPalettes14.second [17825792,17825792,69888,65536] 3 ((ElevenPalettes14.second.alphabet).drop 14) 4625 :=
  closeGroup ElevenPalettes14.second [(1017854,7,27),(1017854,7,27)] (by decide +kernel)
private theorem g94 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352] 2 ((ElevenPalettes14.second.alphabet).drop 18) 273 :=
  closeGroup ElevenPalettes14.second [(1820670,35,60)] (by decide +kernel)
private theorem g99 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,257] 1 ((ElevenPalettes14.second.alphabet).drop 21) 16 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g100 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,257,16] 0 ((ElevenPalettes14.second.alphabet).drop 20) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact ElevenCases14.e1_0
private theorem g98 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,257] 1 ((ElevenPalettes14.second.alphabet).drop 20) 16 :=
  fork ElevenPalettes14.second (a:=16) (tail:=(ElevenPalettes14.second.alphabet).drop 21) g99 g100
private theorem g97 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,257] 1 ((ElevenPalettes14.second.alphabet).drop 19) 16 := by
  intro L m; change L∈TraceBags15.bags 1 (17::(ElevenPalettes14.second.alphabet).drop 20) 16 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g98 L m
private theorem g96 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,257] 1 ((ElevenPalettes14.second.alphabet).drop 18) 16 := by
  intro L m; change L∈TraceBags15.bags 1 (256::(ElevenPalettes14.second.alphabet).drop 19) 16 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g97 L m
private theorem g95 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,257] 1 ((ElevenPalettes14.second.alphabet).drop 17) 16 := by
  intro L m; change L∈TraceBags15.bags 1 (257::(ElevenPalettes14.second.alphabet).drop 18) 16 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g96 L m
private theorem g93 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352] 2 ((ElevenPalettes14.second.alphabet).drop 17) 273 :=
  fork ElevenPalettes14.second (a:=257) (tail:=(ElevenPalettes14.second.alphabet).drop 18) g94 g95
private theorem g107 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,272] 1 ((ElevenPalettes14.second.alphabet).drop 22) 1 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g108 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,272,1] 0 ((ElevenPalettes14.second.alphabet).drop 21) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact ElevenCases14.e1_1
private theorem g106 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,272] 1 ((ElevenPalettes14.second.alphabet).drop 21) 1 :=
  fork ElevenPalettes14.second (a:=1) (tail:=(ElevenPalettes14.second.alphabet).drop 22) g107 g108
private theorem g105 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,272] 1 ((ElevenPalettes14.second.alphabet).drop 20) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (16::(ElevenPalettes14.second.alphabet).drop 21) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g106 L m
private theorem g104 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,272] 1 ((ElevenPalettes14.second.alphabet).drop 19) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (17::(ElevenPalettes14.second.alphabet).drop 20) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g105 L m
private theorem g103 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,272] 1 ((ElevenPalettes14.second.alphabet).drop 18) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (256::(ElevenPalettes14.second.alphabet).drop 19) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g104 L m
private theorem g102 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,272] 1 ((ElevenPalettes14.second.alphabet).drop 17) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (257::(ElevenPalettes14.second.alphabet).drop 18) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g103 L m
private theorem g101 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,272] 1 ((ElevenPalettes14.second.alphabet).drop 16) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (272::(ElevenPalettes14.second.alphabet).drop 17) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g102 L m
private theorem g92 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352] 2 ((ElevenPalettes14.second.alphabet).drop 16) 273 :=
  fork ElevenPalettes14.second (a:=272) (tail:=(ElevenPalettes14.second.alphabet).drop 17) g93 g101
private theorem g117 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273] 1 ((ElevenPalettes14.second.alphabet).drop 23) 0 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g118 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273,0] 0 ((ElevenPalettes14.second.alphabet).drop 22) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact ElevenCases14.e1_2
private theorem g116 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273] 1 ((ElevenPalettes14.second.alphabet).drop 22) 0 :=
  fork ElevenPalettes14.second (a:=0) (tail:=(ElevenPalettes14.second.alphabet).drop 23) g117 g118
private theorem g115 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273] 1 ((ElevenPalettes14.second.alphabet).drop 21) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (1::(ElevenPalettes14.second.alphabet).drop 22) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g116 L m
private theorem g114 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273] 1 ((ElevenPalettes14.second.alphabet).drop 20) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (16::(ElevenPalettes14.second.alphabet).drop 21) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g115 L m
private theorem g113 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273] 1 ((ElevenPalettes14.second.alphabet).drop 19) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (17::(ElevenPalettes14.second.alphabet).drop 20) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g114 L m
private theorem g112 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273] 1 ((ElevenPalettes14.second.alphabet).drop 18) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (256::(ElevenPalettes14.second.alphabet).drop 19) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g113 L m
private theorem g111 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273] 1 ((ElevenPalettes14.second.alphabet).drop 17) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (257::(ElevenPalettes14.second.alphabet).drop 18) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g112 L m
private theorem g110 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273] 1 ((ElevenPalettes14.second.alphabet).drop 16) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (272::(ElevenPalettes14.second.alphabet).drop 17) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g111 L m
private theorem g109 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352,273] 1 ((ElevenPalettes14.second.alphabet).drop 15) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (273::(ElevenPalettes14.second.alphabet).drop 16) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g110 L m
private theorem g91 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352] 2 ((ElevenPalettes14.second.alphabet).drop 15) 273 :=
  fork ElevenPalettes14.second (a:=273) (tail:=(ElevenPalettes14.second.alphabet).drop 16) g92 g109
private theorem g90 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352] 2 ((ElevenPalettes14.second.alphabet).drop 14) 273 := by
  intro L m; change L∈TraceBags15.bags 2 (4096::(ElevenPalettes14.second.alphabet).drop 15) 273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g91 L m
private theorem g89 : Group ElevenPalettes14.second [17825792,17825792,69888,65536,4352] 2 ((ElevenPalettes14.second.alphabet).drop 13) 273 := by
  intro L m; change L∈TraceBags15.bags 2 (4352::(ElevenPalettes14.second.alphabet).drop 14) 273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g90 L m
private theorem g87 : Group ElevenPalettes14.second [17825792,17825792,69888,65536] 3 ((ElevenPalettes14.second.alphabet).drop 13) 4625 :=
  fork ElevenPalettes14.second (a:=4352) (tail:=(ElevenPalettes14.second.alphabet).drop 14) g88 g89
private theorem g86 : Group ElevenPalettes14.second [17825792,17825792,69888,65536] 3 ((ElevenPalettes14.second.alphabet).drop 12) 4625 := by
  intro L m; change L∈TraceBags15.bags 3 (65536::(ElevenPalettes14.second.alphabet).drop 13) 4625 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g87 L m
private theorem g84 : Group ElevenPalettes14.second [17825792,17825792,69888] 4 ((ElevenPalettes14.second.alphabet).drop 12) 70161 :=
  fork ElevenPalettes14.second (a:=65536) (tail:=(ElevenPalettes14.second.alphabet).drop 13) g85 g86
private theorem g123 : Group ElevenPalettes14.second [17825792,17825792,69888,65792] 3 ((ElevenPalettes14.second.alphabet).drop 15) 4369 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g128 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096] 2 ((ElevenPalettes14.second.alphabet).drop 18) 273 :=
  closeGroup ElevenPalettes14.second [(2017278,35,60)] (by decide +kernel)
private theorem g133 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,257] 1 ((ElevenPalettes14.second.alphabet).drop 21) 16 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g134 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,257,16] 0 ((ElevenPalettes14.second.alphabet).drop 20) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact ElevenCases14.e1_3
private theorem g132 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,257] 1 ((ElevenPalettes14.second.alphabet).drop 20) 16 :=
  fork ElevenPalettes14.second (a:=16) (tail:=(ElevenPalettes14.second.alphabet).drop 21) g133 g134
private theorem g131 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,257] 1 ((ElevenPalettes14.second.alphabet).drop 19) 16 := by
  intro L m; change L∈TraceBags15.bags 1 (17::(ElevenPalettes14.second.alphabet).drop 20) 16 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g132 L m
private theorem g130 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,257] 1 ((ElevenPalettes14.second.alphabet).drop 18) 16 := by
  intro L m; change L∈TraceBags15.bags 1 (256::(ElevenPalettes14.second.alphabet).drop 19) 16 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g131 L m
private theorem g129 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,257] 1 ((ElevenPalettes14.second.alphabet).drop 17) 16 := by
  intro L m; change L∈TraceBags15.bags 1 (257::(ElevenPalettes14.second.alphabet).drop 18) 16 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g130 L m
private theorem g127 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096] 2 ((ElevenPalettes14.second.alphabet).drop 17) 273 :=
  fork ElevenPalettes14.second (a:=257) (tail:=(ElevenPalettes14.second.alphabet).drop 18) g128 g129
private theorem g141 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,272] 1 ((ElevenPalettes14.second.alphabet).drop 22) 1 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g142 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,272,1] 0 ((ElevenPalettes14.second.alphabet).drop 21) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact ElevenCases14.e1_4
private theorem g140 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,272] 1 ((ElevenPalettes14.second.alphabet).drop 21) 1 :=
  fork ElevenPalettes14.second (a:=1) (tail:=(ElevenPalettes14.second.alphabet).drop 22) g141 g142
private theorem g139 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,272] 1 ((ElevenPalettes14.second.alphabet).drop 20) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (16::(ElevenPalettes14.second.alphabet).drop 21) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g140 L m
private theorem g138 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,272] 1 ((ElevenPalettes14.second.alphabet).drop 19) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (17::(ElevenPalettes14.second.alphabet).drop 20) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g139 L m
private theorem g137 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,272] 1 ((ElevenPalettes14.second.alphabet).drop 18) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (256::(ElevenPalettes14.second.alphabet).drop 19) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g138 L m
private theorem g136 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,272] 1 ((ElevenPalettes14.second.alphabet).drop 17) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (257::(ElevenPalettes14.second.alphabet).drop 18) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g137 L m
private theorem g135 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,272] 1 ((ElevenPalettes14.second.alphabet).drop 16) 1 := by
  intro L m; change L∈TraceBags15.bags 1 (272::(ElevenPalettes14.second.alphabet).drop 17) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g136 L m
private theorem g126 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096] 2 ((ElevenPalettes14.second.alphabet).drop 16) 273 :=
  fork ElevenPalettes14.second (a:=272) (tail:=(ElevenPalettes14.second.alphabet).drop 17) g127 g135
private theorem g151 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273] 1 ((ElevenPalettes14.second.alphabet).drop 23) 0 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g152 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273,0] 0 ((ElevenPalettes14.second.alphabet).drop 22) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact ElevenCases14.e1_5
private theorem g150 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273] 1 ((ElevenPalettes14.second.alphabet).drop 22) 0 :=
  fork ElevenPalettes14.second (a:=0) (tail:=(ElevenPalettes14.second.alphabet).drop 23) g151 g152
private theorem g149 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273] 1 ((ElevenPalettes14.second.alphabet).drop 21) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (1::(ElevenPalettes14.second.alphabet).drop 22) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g150 L m
private theorem g148 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273] 1 ((ElevenPalettes14.second.alphabet).drop 20) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (16::(ElevenPalettes14.second.alphabet).drop 21) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g149 L m
private theorem g147 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273] 1 ((ElevenPalettes14.second.alphabet).drop 19) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (17::(ElevenPalettes14.second.alphabet).drop 20) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g148 L m
private theorem g146 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273] 1 ((ElevenPalettes14.second.alphabet).drop 18) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (256::(ElevenPalettes14.second.alphabet).drop 19) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g147 L m
private theorem g145 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273] 1 ((ElevenPalettes14.second.alphabet).drop 17) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (257::(ElevenPalettes14.second.alphabet).drop 18) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g146 L m
private theorem g144 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273] 1 ((ElevenPalettes14.second.alphabet).drop 16) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (272::(ElevenPalettes14.second.alphabet).drop 17) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g145 L m
private theorem g143 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096,273] 1 ((ElevenPalettes14.second.alphabet).drop 15) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (273::(ElevenPalettes14.second.alphabet).drop 16) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g144 L m
private theorem g125 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096] 2 ((ElevenPalettes14.second.alphabet).drop 15) 273 :=
  fork ElevenPalettes14.second (a:=273) (tail:=(ElevenPalettes14.second.alphabet).drop 16) g126 g143
private theorem g124 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4096] 2 ((ElevenPalettes14.second.alphabet).drop 14) 273 := by
  intro L m; change L∈TraceBags15.bags 2 (4096::(ElevenPalettes14.second.alphabet).drop 15) 273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g125 L m
private theorem g122 : Group ElevenPalettes14.second [17825792,17825792,69888,65792] 3 ((ElevenPalettes14.second.alphabet).drop 14) 4369 :=
  fork ElevenPalettes14.second (a:=4096) (tail:=(ElevenPalettes14.second.alphabet).drop 15) g123 g124
private theorem g153 : Group ElevenPalettes14.second [17825792,17825792,69888,65792,4352] 2 ((ElevenPalettes14.second.alphabet).drop 13) 17 :=
  closeGroup ElevenPalettes14.second [(2058238,35,28),(2058238,28,35)] (by decide +kernel)
private theorem g121 : Group ElevenPalettes14.second [17825792,17825792,69888,65792] 3 ((ElevenPalettes14.second.alphabet).drop 13) 4369 :=
  fork ElevenPalettes14.second (a:=4352) (tail:=(ElevenPalettes14.second.alphabet).drop 14) g122 g153
private theorem g120 : Group ElevenPalettes14.second [17825792,17825792,69888,65792] 3 ((ElevenPalettes14.second.alphabet).drop 12) 4369 := by
  intro L m; change L∈TraceBags15.bags 3 (65536::(ElevenPalettes14.second.alphabet).drop 13) 4369 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g121 L m
private theorem g119 : Group ElevenPalettes14.second [17825792,17825792,69888,65792] 3 ((ElevenPalettes14.second.alphabet).drop 11) 4369 := by
  intro L m; change L∈TraceBags15.bags 3 (65792::(ElevenPalettes14.second.alphabet).drop 12) 4369 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g120 L m
private theorem g83 : Group ElevenPalettes14.second [17825792,17825792,69888] 4 ((ElevenPalettes14.second.alphabet).drop 11) 70161 :=
  fork ElevenPalettes14.second (a:=65792) (tail:=(ElevenPalettes14.second.alphabet).drop 12) g84 g119
private theorem g154 : Group ElevenPalettes14.second [17825792,17825792,69888,69632] 3 ((ElevenPalettes14.second.alphabet).drop 10) 529 :=
  closeGroup ElevenPalettes14.second [(1820670,7,15),(1820670,7,15),(1820670,7,15),(1820670,7,15),(1820670,7,15)] (by decide +kernel)
private theorem g82 : Group ElevenPalettes14.second [17825792,17825792,69888] 4 ((ElevenPalettes14.second.alphabet).drop 10) 70161 :=
  fork ElevenPalettes14.second (a:=69632) (tail:=(ElevenPalettes14.second.alphabet).drop 11) g83 g154
private theorem g164 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 18) 273 :=
  closeGroup ElevenPalettes14.second [(2058238,35,28),(2058238,28,35)] (by decide +kernel)
private theorem g169 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257] 2 ((ElevenPalettes14.second.alphabet).drop 21) 16 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g173 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257,16] 1 ((ElevenPalettes14.second.alphabet).drop 23) 0 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g174 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257,16,0] 0 ((ElevenPalettes14.second.alphabet).drop 22) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact ElevenCases14.e1_6
private theorem g172 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257,16] 1 ((ElevenPalettes14.second.alphabet).drop 22) 0 :=
  fork ElevenPalettes14.second (a:=0) (tail:=(ElevenPalettes14.second.alphabet).drop 23) g173 g174
private theorem g171 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257,16] 1 ((ElevenPalettes14.second.alphabet).drop 21) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (1::(ElevenPalettes14.second.alphabet).drop 22) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g172 L m
private theorem g170 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257,16] 1 ((ElevenPalettes14.second.alphabet).drop 20) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (16::(ElevenPalettes14.second.alphabet).drop 21) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g171 L m
private theorem g168 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257] 2 ((ElevenPalettes14.second.alphabet).drop 20) 16 :=
  fork ElevenPalettes14.second (a:=16) (tail:=(ElevenPalettes14.second.alphabet).drop 21) g169 g170
private theorem g167 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257] 2 ((ElevenPalettes14.second.alphabet).drop 19) 16 := by
  intro L m; change L∈TraceBags15.bags 2 (17::(ElevenPalettes14.second.alphabet).drop 20) 16 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g168 L m
private theorem g166 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257] 2 ((ElevenPalettes14.second.alphabet).drop 18) 16 := by
  intro L m; change L∈TraceBags15.bags 2 (256::(ElevenPalettes14.second.alphabet).drop 19) 16 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g167 L m
private theorem g165 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,257] 2 ((ElevenPalettes14.second.alphabet).drop 17) 16 := by
  intro L m; change L∈TraceBags15.bags 2 (257::(ElevenPalettes14.second.alphabet).drop 18) 16 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g166 L m
private theorem g163 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 17) 273 :=
  fork ElevenPalettes14.second (a:=257) (tail:=(ElevenPalettes14.second.alphabet).drop 18) g164 g165
private theorem g181 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272] 2 ((ElevenPalettes14.second.alphabet).drop 22) 1 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g184 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272,1] 1 ((ElevenPalettes14.second.alphabet).drop 23) 0 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g185 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272,1,0] 0 ((ElevenPalettes14.second.alphabet).drop 22) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact ElevenCases14.e1_7
private theorem g183 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272,1] 1 ((ElevenPalettes14.second.alphabet).drop 22) 0 :=
  fork ElevenPalettes14.second (a:=0) (tail:=(ElevenPalettes14.second.alphabet).drop 23) g184 g185
private theorem g182 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272,1] 1 ((ElevenPalettes14.second.alphabet).drop 21) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (1::(ElevenPalettes14.second.alphabet).drop 22) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g183 L m
private theorem g180 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272] 2 ((ElevenPalettes14.second.alphabet).drop 21) 1 :=
  fork ElevenPalettes14.second (a:=1) (tail:=(ElevenPalettes14.second.alphabet).drop 22) g181 g182
private theorem g179 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272] 2 ((ElevenPalettes14.second.alphabet).drop 20) 1 := by
  intro L m; change L∈TraceBags15.bags 2 (16::(ElevenPalettes14.second.alphabet).drop 21) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g180 L m
private theorem g178 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272] 2 ((ElevenPalettes14.second.alphabet).drop 19) 1 := by
  intro L m; change L∈TraceBags15.bags 2 (17::(ElevenPalettes14.second.alphabet).drop 20) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g179 L m
private theorem g177 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272] 2 ((ElevenPalettes14.second.alphabet).drop 18) 1 := by
  intro L m; change L∈TraceBags15.bags 2 (256::(ElevenPalettes14.second.alphabet).drop 19) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g178 L m
private theorem g176 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272] 2 ((ElevenPalettes14.second.alphabet).drop 17) 1 := by
  intro L m; change L∈TraceBags15.bags 2 (257::(ElevenPalettes14.second.alphabet).drop 18) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g177 L m
private theorem g175 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,272] 2 ((ElevenPalettes14.second.alphabet).drop 16) 1 := by
  intro L m; change L∈TraceBags15.bags 2 (272::(ElevenPalettes14.second.alphabet).drop 17) 1 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g176 L m
private theorem g162 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 16) 273 :=
  fork ElevenPalettes14.second (a:=272) (tail:=(ElevenPalettes14.second.alphabet).drop 17) g163 g175
private theorem g194 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273] 2 ((ElevenPalettes14.second.alphabet).drop 23) 0 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g196 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273,0] 1 ((ElevenPalettes14.second.alphabet).drop 23) 0 :=
  closeGroup ElevenPalettes14.second [] (by decide +kernel)
private theorem g197 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273,0,0] 0 ((ElevenPalettes14.second.alphabet).drop 22) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact ElevenCases14.e1_8
private theorem g195 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273,0] 1 ((ElevenPalettes14.second.alphabet).drop 22) 0 :=
  fork ElevenPalettes14.second (a:=0) (tail:=(ElevenPalettes14.second.alphabet).drop 23) g196 g197
private theorem g193 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273] 2 ((ElevenPalettes14.second.alphabet).drop 22) 0 :=
  fork ElevenPalettes14.second (a:=0) (tail:=(ElevenPalettes14.second.alphabet).drop 23) g194 g195
private theorem g192 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273] 2 ((ElevenPalettes14.second.alphabet).drop 21) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (1::(ElevenPalettes14.second.alphabet).drop 22) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g193 L m
private theorem g191 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273] 2 ((ElevenPalettes14.second.alphabet).drop 20) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (16::(ElevenPalettes14.second.alphabet).drop 21) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g192 L m
private theorem g190 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273] 2 ((ElevenPalettes14.second.alphabet).drop 19) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (17::(ElevenPalettes14.second.alphabet).drop 20) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g191 L m
private theorem g189 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273] 2 ((ElevenPalettes14.second.alphabet).drop 18) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (256::(ElevenPalettes14.second.alphabet).drop 19) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g190 L m
private theorem g188 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273] 2 ((ElevenPalettes14.second.alphabet).drop 17) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (257::(ElevenPalettes14.second.alphabet).drop 18) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g189 L m
private theorem g187 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273] 2 ((ElevenPalettes14.second.alphabet).drop 16) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (272::(ElevenPalettes14.second.alphabet).drop 17) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g188 L m
private theorem g186 : Group ElevenPalettes14.second [17825792,17825792,69888,69888,273] 2 ((ElevenPalettes14.second.alphabet).drop 15) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (273::(ElevenPalettes14.second.alphabet).drop 16) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g187 L m
private theorem g161 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 15) 273 :=
  fork ElevenPalettes14.second (a:=273) (tail:=(ElevenPalettes14.second.alphabet).drop 16) g162 g186
private theorem g160 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 14) 273 := by
  intro L m; change L∈TraceBags15.bags 3 (4096::(ElevenPalettes14.second.alphabet).drop 15) 273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g161 L m
private theorem g159 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 13) 273 := by
  intro L m; change L∈TraceBags15.bags 3 (4352::(ElevenPalettes14.second.alphabet).drop 14) 273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g160 L m
private theorem g158 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 12) 273 := by
  intro L m; change L∈TraceBags15.bags 3 (65536::(ElevenPalettes14.second.alphabet).drop 13) 273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g159 L m
private theorem g157 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 11) 273 := by
  intro L m; change L∈TraceBags15.bags 3 (65792::(ElevenPalettes14.second.alphabet).drop 12) 273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g158 L m
private theorem g156 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 10) 273 := by
  intro L m; change L∈TraceBags15.bags 3 (69632::(ElevenPalettes14.second.alphabet).drop 11) 273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g157 L m
private theorem g155 : Group ElevenPalettes14.second [17825792,17825792,69888,69888] 3 ((ElevenPalettes14.second.alphabet).drop 9) 273 := by
  intro L m; change L∈TraceBags15.bags 3 (69888::(ElevenPalettes14.second.alphabet).drop 10) 273 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g156 L m
private theorem g81 : Group ElevenPalettes14.second [17825792,17825792,69888] 4 ((ElevenPalettes14.second.alphabet).drop 9) 70161 :=
  fork ElevenPalettes14.second (a:=69888) (tail:=(ElevenPalettes14.second.alphabet).drop 10) g82 g155
private theorem g77 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 9) 140049 :=
  fork ElevenPalettes14.second (a:=69888) (tail:=(ElevenPalettes14.second.alphabet).drop 10) g78 g81
private theorem g76 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 8) 140049 := by
  intro L m; change L∈TraceBags15.bags 5 (1048576::(ElevenPalettes14.second.alphabet).drop 9) 140049 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g77 L m
private theorem g75 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 7) 140049 := by
  intro L m; change L∈TraceBags15.bags 5 (1048577::(ElevenPalettes14.second.alphabet).drop 8) 140049 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g76 L m
private theorem g74 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 6) 140049 := by
  intro L m; change L∈TraceBags15.bags 5 (1048592::(ElevenPalettes14.second.alphabet).drop 7) 140049 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g75 L m
private theorem g73 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 5) 140049 := by
  intro L m; change L∈TraceBags15.bags 5 (1048593::(ElevenPalettes14.second.alphabet).drop 6) 140049 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g74 L m
private theorem g72 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 4) 140049 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.second.alphabet).drop 5) 140049 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g73 L m
private theorem g71 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 3) 140049 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::(ElevenPalettes14.second.alphabet).drop 4) 140049 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g72 L m
private theorem g70 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 2) 140049 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::(ElevenPalettes14.second.alphabet).drop 3) 140049 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g71 L m
private theorem g69 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 1) 140049 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::(ElevenPalettes14.second.alphabet).drop 2) 140049 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g70 L m
private theorem g68 : Group ElevenPalettes14.second [17825792,17825792] 5 ((ElevenPalettes14.second.alphabet).drop 0) 140049 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::(ElevenPalettes14.second.alphabet).drop 1) 140049 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g69 L m
private theorem g19 : Group ElevenPalettes14.second [17825792] 6 ((ElevenPalettes14.second.alphabet).drop 0) 17965841 :=
  fork ElevenPalettes14.second (a:=17825792) (tail:=(ElevenPalettes14.second.alphabet).drop 1) g20 g68
private theorem g1 : Group ElevenPalettes14.second [] 7 ((ElevenPalettes14.second.alphabet).drop 0) 35791633 :=
  fork ElevenPalettes14.second (a:=17825792) (tail:=(ElevenPalettes14.second.alphabet).drop 1) g2 g19
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 (ElevenPalettes14.second.alphabet) (ElevenPalettes14.second.target)) : Good ElevenPalettes14.second L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SecondElevenTable14
