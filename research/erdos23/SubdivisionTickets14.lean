import SubdivisionCases14
namespace Erdos23AdjacentNine.SubdivisionTickets14
open SubdivisionPalette14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g4 : Group [] 7 ((alphabet).drop 3) 69341474 :=
  closeGroup [(1831704,71,48),(1832728,71,48),(1816376,71,48),(1832760,56,15),(1832760,56,15),(1832728,71,48),(1832728,71,48),(1832728,71,48),(1832760,56,15),(1832760,56,15),(1832760,56,15),(1832760,56,15)] (by decide +kernel)
private theorem g7 : Group [16842752] 6 ((alphabet).drop 4) 52498722 :=
  closeGroup [(1815344,71,48),(1815344,71,48),(1831728,71,48),(1831728,71,48),(1701680,71,48),(1701680,71,48)] (by decide +kernel)
private theorem g8 : Group [16842752,16777233] 5 ((alphabet).drop 3) 35721489 :=
  closeGroup [(1831728,71,48),(1831728,71,48),(1831728,71,48),(1831728,71,48),(1831728,71,48),(1831728,71,48),(1832752,56,15),(1832752,56,15),(1832752,56,15),(1832752,56,15),(1832752,56,15),(1832752,56,15)] (by decide +kernel)
private theorem g6 : Group [16842752] 6 ((alphabet).drop 3) 52498722 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g7 g8
private theorem g9 : Group [16842752,16842752] 5 ((alphabet).drop 2) 35655970 :=
  closeGroup [(1685304,71,48),(1816376,71,48),(1816376,71,48),(1816376,71,48),(1832760,44,15),(1832760,44,15)] (by decide +kernel)
private theorem g5 : Group [16842752] 6 ((alphabet).drop 2) 52498722 :=
  fork (a:=16842752) (tail:=(alphabet).drop 3) g6 g9
private theorem g3 : Group [] 7 ((alphabet).drop 2) 69341474 :=
  fork (a:=16842752) (tail:=(alphabet).drop 3) g4 g5
private theorem g13 : Group [17825792] 6 ((alphabet).drop 4) 51515682 :=
  closeGroup [(1815344,71,48),(1815344,71,48),(1831728,71,48),(1831728,71,48),(1701680,71,48),(1701680,71,48)] (by decide +kernel)
private theorem g14 : Group [17825792,16777233] 5 ((alphabet).drop 3) 34738449 :=
  closeGroup [(1831728,71,48),(1831728,71,48),(1831728,71,48),(1831728,71,48),(1831728,71,48),(1831728,71,48),(1832752,56,15),(1832752,56,15),(1832752,56,15),(1832752,56,15),(1832752,56,15),(1832752,56,15)] (by decide +kernel)
private theorem g12 : Group [17825792] 6 ((alphabet).drop 3) 51515682 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g13 g14
private theorem g18 : Group [17825792,16842752] 5 ((alphabet).drop 5) 34672930 :=
  closeGroup [(1046064,7,31),(1029680,7,31),(1037872,7,31),(1046064,7,31)] (by decide +kernel)
private theorem g19 : Group [17825792,16842752,16777232] 4 ((alphabet).drop 4) 17895698 :=
  closeGroup [(1029680,7,31),(1037872,7,31),(1946928,71,48),(1946928,71,48),(1947184,71,48),(1947184,7,31),(1947184,7,31),(2012720,7,31),(1955376,7,31),(2020912,7,31),(1046064,7,31)] (by decide +kernel)
private theorem g17 : Group [17825792,16842752] 5 ((alphabet).drop 4) 34672930 :=
  fork (a:=16777232) (tail:=(alphabet).drop 5) g18 g19
private theorem g22 : Group [17825792,16842752,16777233] 4 ((alphabet).drop 5) 17895697 :=
  closeGroup [(2078000,7,59),(2078000,7,59),(2078256,7,27),(2078256,7,27),(2078256,7,27),(2070064,7,27),(2070064,7,27),(2086448,7,27),(2078000,71,48),(2078000,71,48),(2078256,71,48),(2078256,7,27),(2078256,7,27),(2086448,7,27)] (by decide +kernel)
private theorem g23 : Group [17825792,16842752,16777233,16777232] 3 ((alphabet).drop 4) 1118465 :=
  closeGroup [(2078000,71,48),(2078000,71,48),(2078256,71,48),(2078256,7,27),(2078256,7,27),(2086448,7,27)] (by decide +kernel)
private theorem g21 : Group [17825792,16842752,16777233] 4 ((alphabet).drop 4) 17895697 :=
  fork (a:=16777232) (tail:=(alphabet).drop 5) g22 g23
private theorem g24 : Group [17825792,16842752,16777233,16777233] 3 ((alphabet).drop 3) 1118464 :=
  closeGroup [(2094384,56,15),(2094384,56,15),(2094384,56,15),(2094640,56,15),(2094640,56,15),(2094640,56,15)] (by decide +kernel)
private theorem g20 : Group [17825792,16842752,16777233] 4 ((alphabet).drop 3) 17895697 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g21 g24
private theorem g16 : Group [17825792,16842752] 5 ((alphabet).drop 3) 34672930 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g17 g20
private theorem g25 : Group [17825792,16842752,16842752] 4 ((alphabet).drop 2) 17830178 :=
  closeGroup [(1046320,7,31),(915248,7,31),(980784,7,31),(915248,7,31),(980784,7,31),(1963824,7,23),(1963824,7,23),(1963824,7,23),(1898288,7,23),(1898288,7,23),(2029360,7,23)] (by decide +kernel)
private theorem g15 : Group [17825792,16842752] 5 ((alphabet).drop 2) 34672930 :=
  fork (a:=16842752) (tail:=(alphabet).drop 3) g16 g25
private theorem g11 : Group [17825792] 6 ((alphabet).drop 2) 51515682 :=
  fork (a:=16842752) (tail:=(alphabet).drop 3) g12 g15
private theorem g28 : Group [17825792,17825792] 5 ((alphabet).drop 3) 33689890 :=
  closeGroup [(1685304,71,48),(1816376,71,48),(1816376,71,48),(1816376,71,48),(1832760,28,15),(1832760,28,15)] (by decide +kernel)
private theorem g29 : Group [17825792,17825792,16842752] 4 ((alphabet).drop 2) 16847138 :=
  closeGroup [(1042232,7,31),(911160,7,31),(976696,7,31),(911160,7,31),(976696,7,31),(1959736,7,23),(1959736,7,23),(1959736,7,23),(1894200,7,23),(1894200,7,23),(2025272,7,23),(1046328,7,15),(1046328,7,15)] (by decide +kernel)
private theorem g27 : Group [17825792,17825792] 5 ((alphabet).drop 2) 33689890 :=
  fork (a:=16842752) (tail:=(alphabet).drop 3) g28 g29
private theorem g30 : Group [17825792,17825792,17825792] 4 ((alphabet).drop 1) 15864098 :=
  closeGroup [] (by decide +kernel)
private theorem g26 : Group [17825792,17825792] 5 ((alphabet).drop 1) 33689890 :=
  fork (a:=17825792) (tail:=(alphabet).drop 2) g27 g30
private theorem g10 : Group [17825792] 6 ((alphabet).drop 1) 51515682 :=
  fork (a:=17825792) (tail:=(alphabet).drop 2) g11 g26
private theorem g2 : Group [] 7 ((alphabet).drop 1) 69341474 :=
  fork (a:=17825792) (tail:=(alphabet).drop 2) g3 g10
private theorem g36 : Group [17891328] 6 ((alphabet).drop 5) 51450146 :=
  closeGroup [(1046320,7,31),(1045296,7,31),(1045808,7,31),(1046320,7,31)] (by decide +kernel)
private theorem g39 : Group [17891328,16777232] 5 ((alphabet).drop 6) 34672914 :=
  closeGroup [(1045296,7,31),(1045808,7,31)] (by decide +kernel)
private theorem g40 : Group [17891328,16777232,16777217] 4 ((alphabet).drop 5) 17895697 :=
  closeGroup [(2077472,71,49),(2077472,71,49),(2077488,71,49),(2077488,67,49),(2077488,7,31),(2085680,7,31),(2078000,7,31),(2086192,56,46),(2093856,71,49),(2093856,71,49),(2093872,71,49),(2093872,67,49),(2093872,67,49),(2094384,56,46)] (by decide +kernel)
private theorem g38 : Group [17891328,16777232] 5 ((alphabet).drop 5) 34672914 :=
  fork (a:=16777217) (tail:=(alphabet).drop 6) g39 g40
private theorem g41 : Group [17891328,16777232,16777232] 4 ((alphabet).drop 4) 17895682 :=
  closeGroup [(1046320,7,31),(1963808,71,49),(1963808,71,49),(1963824,71,49),(1963824,67,49),(1963824,67,49),(2029360,56,46)] (by decide +kernel)
private theorem g37 : Group [17891328,16777232] 5 ((alphabet).drop 4) 34672914 :=
  fork (a:=16777232) (tail:=(alphabet).drop 5) g38 g41
private theorem g35 : Group [17891328] 6 ((alphabet).drop 4) 51450146 :=
  fork (a:=16777232) (tail:=(alphabet).drop 5) g36 g37
private theorem g44 : Group [17891328,16777233] 5 ((alphabet).drop 5) 34672913 :=
  closeGroup [(2093856,71,49),(2093856,71,49),(2093872,71,49),(2093872,7,29),(2093872,7,29),(2093360,7,29),(2093360,7,29),(2094384,7,29),(2093856,71,49),(2093856,71,49),(2093872,71,49),(2093872,67,49),(2093872,7,29),(2094384,56,46)] (by decide +kernel)
private theorem g45 : Group [17891328,16777233,16777232] 4 ((alphabet).drop 4) 17895681 :=
  closeGroup [(2093856,71,49),(2093856,71,49),(2093872,71,49),(2093872,67,49),(2093872,7,29),(2094384,56,46),(2094880,56,14),(2094880,71,49),(2094880,71,49),(2094896,71,49),(2094896,56,15),(2094896,56,46)] (by decide +kernel)
private theorem g43 : Group [17891328,16777233] 5 ((alphabet).drop 4) 34672913 :=
  fork (a:=16777232) (tail:=(alphabet).drop 5) g44 g45
private theorem g46 : Group [17891328,16777233,16777233] 4 ((alphabet).drop 3) 17895680 :=
  closeGroup [(2094880,56,14),(2094880,71,49),(2094880,71,49),(2094896,71,49),(2094896,56,15),(2094896,56,46)] (by decide +kernel)
private theorem g42 : Group [17891328,16777233] 5 ((alphabet).drop 3) 34672913 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g43 g46
private theorem g34 : Group [17891328] 6 ((alphabet).drop 3) 51450146 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g35 g42
private theorem g49 : Group [17891328,16842752] 5 ((alphabet).drop 4) 34607394 :=
  closeGroup [(1046320,7,31),(1029936,7,31),(1038128,7,31),(1046320,7,31),(1029936,7,31),(1038128,7,31),(1947440,71,49),(1947440,7,31),(1947440,7,31),(2012976,7,31),(1955632,7,31),(2021168,7,31),(1046320,7,31)] (by decide +kernel)
private theorem g51 : Group [17891328,16842752,16777233] 4 ((alphabet).drop 4) 17830161 :=
  closeGroup [(2078512,7,27),(2078512,7,27),(2078512,7,27),(2070320,7,27),(2070320,7,27),(2086704,7,27),(2078512,71,49),(2078512,7,27),(2078512,7,27),(2086704,7,27),(2078512,71,49),(2078512,7,27),(2078512,7,27),(2086704,7,27)] (by decide +kernel)
private theorem g52 : Group [17891328,16842752,16777233,16777233] 3 ((alphabet).drop 3) 1052928 :=
  closeGroup [(2094896,71,49),(2094896,44,15),(2094896,56,46)] (by decide +kernel)
private theorem g50 : Group [17891328,16842752,16777233] 4 ((alphabet).drop 3) 17830161 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g51 g52
private theorem g48 : Group [17891328,16842752] 5 ((alphabet).drop 3) 34607394 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g49 g50
private theorem g53 : Group [17891328,16842752,16842752] 4 ((alphabet).drop 2) 17764642 :=
  closeGroup [] (by decide +kernel)
private theorem g47 : Group [17891328,16842752] 5 ((alphabet).drop 2) 34607394 :=
  fork (a:=16842752) (tail:=(alphabet).drop 3) g48 g53
private theorem g33 : Group [17891328] 6 ((alphabet).drop 2) 51450146 :=
  fork (a:=16842752) (tail:=(alphabet).drop 3) g34 g47
private theorem g57 : Group [17891328,17825792] 5 ((alphabet).drop 4) 33624354 :=
  closeGroup [(1046320,7,31),(1029936,7,31),(1038128,7,31),(1046320,7,31),(1029936,7,31),(1038128,7,31),(1947440,71,49),(1947440,7,31),(1947440,7,31),(2012976,7,31),(1955632,7,31),(2021168,7,31),(1046320,7,31)] (by decide +kernel)
private theorem g59 : Group [17891328,17825792,16777233] 4 ((alphabet).drop 4) 16847121 :=
  closeGroup [(2078512,7,27),(2078512,7,27),(2078512,7,27),(2070320,7,27),(2070320,7,27),(2086704,7,27),(2078512,71,49),(2078512,7,27),(2078512,7,27),(2086704,7,27),(2078512,71,49),(2078512,7,27),(2078512,7,27),(2086704,7,27)] (by decide +kernel)
private theorem g60 : Group [17891328,17825792,16777233,16777233] 3 ((alphabet).drop 3) 69888 :=
  closeGroup [(2094896,71,49),(2094896,28,15),(2094896,56,46)] (by decide +kernel)
private theorem g58 : Group [17891328,17825792,16777233] 4 ((alphabet).drop 3) 16847121 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g59 g60
private theorem g56 : Group [17891328,17825792] 5 ((alphabet).drop 3) 33624354 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g57 g58
private theorem g61 : Group [17891328,17825792,16842752] 4 ((alphabet).drop 2) 16781602 :=
  closeGroup [(1046328,7,15),(1046328,7,15),(915256,7,15),(980792,7,15),(980792,7,15),(915256,7,15),(980792,7,15),(980792,7,15),(1963832,7,23),(1898296,7,23),(1898296,7,23),(2029368,7,23),(1898296,7,7),(2029368,7,15)] (by decide +kernel)
private theorem g55 : Group [17891328,17825792] 5 ((alphabet).drop 2) 33624354 :=
  fork (a:=16842752) (tail:=(alphabet).drop 3) g56 g61
private theorem g62 : Group [17891328,17825792,17825792] 4 ((alphabet).drop 1) 15798562 :=
  closeGroup [] (by decide +kernel)
private theorem g54 : Group [17891328,17825792] 5 ((alphabet).drop 1) 33624354 :=
  fork (a:=17825792) (tail:=(alphabet).drop 2) g55 g62
private theorem g32 : Group [17891328] 6 ((alphabet).drop 1) 51450146 :=
  fork (a:=17825792) (tail:=(alphabet).drop 2) g33 g54
private theorem g68 : Group [17891328,17891328] 5 ((alphabet).drop 5) 33558818 :=
  closeGroup [(1046328,7,15),(1046328,7,15),(1029944,7,15),(1038136,7,15),(1038136,7,15),(1046328,7,15),(1046328,7,15)] (by decide +kernel)
private theorem g69 : Group [17891328,17891328,16777232] 4 ((alphabet).drop 4) 16781586 :=
  closeGroup [(1029944,7,15),(1038136,7,15),(1038136,7,15),(1947448,7,15),(2012984,7,15),(1955640,7,15),(2021176,7,15),(1955640,7,15),(2021176,7,15),(1046328,7,15),(1046328,7,15)] (by decide +kernel)
private theorem g67 : Group [17891328,17891328] 5 ((alphabet).drop 4) 33558818 :=
  fork (a:=16777232) (tail:=(alphabet).drop 5) g68 g69
private theorem g71 : Group [17891328,17891328,16777233] 4 ((alphabet).drop 4) 16781585 :=
  closeGroup [(2078520,7,27),(2070328,7,27),(2070328,7,27),(2086712,7,27),(2070328,7,11),(2086712,7,15),(2078520,7,27),(2086712,7,27),(2086712,7,15),(2078520,7,27),(2086712,7,27),(2086712,7,15)] (by decide +kernel)
private theorem g84 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 15) 4352 :=
  closeGroup [] (by decide +kernel)
private theorem g90 : Group [17891328,17891328,16777233,16777233,4096] 2 ((alphabet).drop 19) 256 :=
  closeGroup [] (by decide +kernel)
private theorem g96 : Group [17891328,17891328,16777233,16777233,4096,256] 1 ((alphabet).drop 23) 0 :=
  closeGroup [] (by decide +kernel)
private theorem g97 : Group [17891328,17891328,16777233,16777233,4096,256,0] 0 ((alphabet).drop 22) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact SubdivisionCases14.e0
private theorem g95 : Group [17891328,17891328,16777233,16777233,4096,256] 1 ((alphabet).drop 22) 0 :=
  fork (a:=0) (tail:=(alphabet).drop 23) g96 g97
private theorem g94 : Group [17891328,17891328,16777233,16777233,4096,256] 1 ((alphabet).drop 21) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (1::(alphabet).drop 22) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g95 L m
private theorem g93 : Group [17891328,17891328,16777233,16777233,4096,256] 1 ((alphabet).drop 20) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (16::(alphabet).drop 21) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g94 L m
private theorem g92 : Group [17891328,17891328,16777233,16777233,4096,256] 1 ((alphabet).drop 19) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (17::(alphabet).drop 20) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g93 L m
private theorem g91 : Group [17891328,17891328,16777233,16777233,4096,256] 1 ((alphabet).drop 18) 0 := by
  intro L m; change L∈TraceBags15.bags 1 (256::(alphabet).drop 19) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g92 L m
private theorem g89 : Group [17891328,17891328,16777233,16777233,4096] 2 ((alphabet).drop 18) 256 :=
  fork (a:=256) (tail:=(alphabet).drop 19) g90 g91
private theorem g88 : Group [17891328,17891328,16777233,16777233,4096] 2 ((alphabet).drop 17) 256 := by
  intro L m; change L∈TraceBags15.bags 2 (257::(alphabet).drop 18) 256 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g89 L m
private theorem g87 : Group [17891328,17891328,16777233,16777233,4096] 2 ((alphabet).drop 16) 256 := by
  intro L m; change L∈TraceBags15.bags 2 (272::(alphabet).drop 17) 256 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g88 L m
private theorem g86 : Group [17891328,17891328,16777233,16777233,4096] 2 ((alphabet).drop 15) 256 := by
  intro L m; change L∈TraceBags15.bags 2 (273::(alphabet).drop 16) 256 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g87 L m
private theorem g85 : Group [17891328,17891328,16777233,16777233,4096] 2 ((alphabet).drop 14) 256 := by
  intro L m; change L∈TraceBags15.bags 2 (4096::(alphabet).drop 15) 256 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g86 L m
private theorem g83 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 14) 4352 :=
  fork (a:=4096) (tail:=(alphabet).drop 15) g84 g85
private theorem g108 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 23) 0 :=
  closeGroup [] (by decide +kernel)
private theorem g110 : Group [17891328,17891328,16777233,16777233,4352,0] 1 ((alphabet).drop 23) 0 :=
  closeGroup [] (by decide +kernel)
private theorem g111 : Group [17891328,17891328,16777233,16777233,4352,0,0] 0 ((alphabet).drop 22) 0 := by
  intro L m; change L∈[([] : List ℕ)] at m; replace m := List.mem_singleton.mp m; subst L
  exact SubdivisionCases14.e1
private theorem g109 : Group [17891328,17891328,16777233,16777233,4352,0] 1 ((alphabet).drop 22) 0 :=
  fork (a:=0) (tail:=(alphabet).drop 23) g110 g111
private theorem g107 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 22) 0 :=
  fork (a:=0) (tail:=(alphabet).drop 23) g108 g109
private theorem g106 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 21) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (1::(alphabet).drop 22) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g107 L m
private theorem g105 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 20) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (16::(alphabet).drop 21) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g106 L m
private theorem g104 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 19) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (17::(alphabet).drop 20) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g105 L m
private theorem g103 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 18) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (256::(alphabet).drop 19) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g104 L m
private theorem g102 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 17) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (257::(alphabet).drop 18) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g103 L m
private theorem g101 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 16) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (272::(alphabet).drop 17) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g102 L m
private theorem g100 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 15) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (273::(alphabet).drop 16) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g101 L m
private theorem g99 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 14) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (4096::(alphabet).drop 15) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g100 L m
private theorem g98 : Group [17891328,17891328,16777233,16777233,4352] 2 ((alphabet).drop 13) 0 := by
  intro L m; change L∈TraceBags15.bags 2 (4352::(alphabet).drop 14) 0 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g99 L m
private theorem g82 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 13) 4352 :=
  fork (a:=4352) (tail:=(alphabet).drop 14) g83 g98
private theorem g81 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 12) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (65536::(alphabet).drop 13) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g82 L m
private theorem g80 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 11) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (69632::(alphabet).drop 12) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g81 L m
private theorem g79 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 10) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (1048576::(alphabet).drop 11) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g80 L m
private theorem g78 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 9) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (1052672::(alphabet).drop 10) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g79 L m
private theorem g77 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 8) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (1114112::(alphabet).drop 9) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g78 L m
private theorem g76 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 7) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (1118208::(alphabet).drop 8) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g77 L m
private theorem g75 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 6) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (16777216::(alphabet).drop 7) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g76 L m
private theorem g74 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 5) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (16777217::(alphabet).drop 6) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g75 L m
private theorem g73 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 4) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (16777232::(alphabet).drop 5) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g74 L m
private theorem g72 : Group [17891328,17891328,16777233,16777233] 3 ((alphabet).drop 3) 4352 := by
  intro L m; change L∈TraceBags15.bags 3 (16777233::(alphabet).drop 4) 4352 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g73 L m
private theorem g70 : Group [17891328,17891328,16777233] 4 ((alphabet).drop 3) 16781585 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g71 g72
private theorem g66 : Group [17891328,17891328] 5 ((alphabet).drop 3) 33558818 :=
  fork (a:=16777233) (tail:=(alphabet).drop 4) g67 g70
private theorem g112 : Group [17891328,17891328,16842752] 4 ((alphabet).drop 2) 16716066 :=
  closeGroup [] (by decide +kernel)
private theorem g65 : Group [17891328,17891328] 5 ((alphabet).drop 2) 33558818 :=
  fork (a:=16842752) (tail:=(alphabet).drop 3) g66 g112
private theorem g113 : Group [17891328,17891328,17825792] 4 ((alphabet).drop 1) 15733026 :=
  closeGroup [] (by decide +kernel)
private theorem g64 : Group [17891328,17891328] 5 ((alphabet).drop 1) 33558818 :=
  fork (a:=17825792) (tail:=(alphabet).drop 2) g65 g113
private theorem g114 : Group [17891328,17891328,17891328] 4 ((alphabet).drop 0) 15667490 :=
  closeGroup [] (by decide +kernel)
private theorem g63 : Group [17891328,17891328] 5 ((alphabet).drop 0) 33558818 :=
  fork (a:=17891328) (tail:=(alphabet).drop 1) g64 g114
private theorem g31 : Group [17891328] 6 ((alphabet).drop 0) 51450146 :=
  fork (a:=17891328) (tail:=(alphabet).drop 1) g32 g63
private theorem g1 : Group [] 7 ((alphabet).drop 0) 69341474 :=
  fork (a:=17891328) (tail:=(alphabet).drop 1) g2 g31
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 (alphabet) (target)) : Good L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SubdivisionTickets14
