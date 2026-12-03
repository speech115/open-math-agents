import ElevenCases14
namespace Erdos23AdjacentNine.FirstElevenTable14
open TripleModel14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g4 : Group ElevenPalettes14.first [] 7 ((ElevenPalettes14.first.alphabet).drop 3) 37888273 :=
  closeGroup ElevenPalettes14.first [(1722334,88,60),(1722334,88,60),(1722270,88,60),(1722270,88,60),(1722366,7,63),(1722366,39,3),(1722366,39,3),(1722366,39,3),(1722366,39,3)] (by decide +kernel)
private theorem g5 : Group ElevenPalettes14.first [16846848] 6 ((ElevenPalettes14.first.alphabet).drop 2) 21041425 :=
  closeGroup ElevenPalettes14.first [(1722332,88,60),(1722332,88,60),(1722334,88,60),(1722334,88,60),(1722364,39,3),(1722364,39,3),(1722364,39,3),(1722364,39,3),(1722364,39,3),(1722366,39,3),(1722366,39,3),(1722366,39,3),(1722366,39,3),(1722366,39,3)] (by decide +kernel)
private theorem g3 : Group ElevenPalettes14.first [] 7 ((ElevenPalettes14.first.alphabet).drop 2) 37888273 :=
  fork ElevenPalettes14.first (a:=16846848) (tail:=(ElevenPalettes14.first.alphabet).drop 3) g4 g5
private theorem g9 : Group ElevenPalettes14.first [17825792] 6 ((ElevenPalettes14.first.alphabet).drop 4) 20062481 :=
  closeGroup ElevenPalettes14.first [(1001456,88,29),(1001456,88,29),(1009648,7,15),(1009136,88,29),(1009136,88,29),(1009584,88,29),(1009584,7,23)] (by decide +kernel)
private theorem g14 : Group ElevenPalettes14.first [17825792,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 7) 3219729 :=
  closeGroup ElevenPalettes14.first [] (by decide +kernel)
private theorem g16 : Group ElevenPalettes14.first [17825792,16842752,1052672] 4 ((ElevenPalettes14.first.alphabet).drop 7) 2167057 :=
  closeGroup ElevenPalettes14.first [(2049520,7,63),(2049520,7,55),(2049520,7,55),(2041328,88,29),(2049520,7,39),(2041328,88,29),(2049520,7,55)] (by decide +kernel)
private theorem g17 : Group ElevenPalettes14.first [17825792,16842752,1052672,1052672] 3 ((ElevenPalettes14.first.alphabet).drop 6) 1114385 :=
  closeGroup ElevenPalettes14.first [(2057712,7,31),(2057712,7,31),(2057712,7,31),(2057712,7,31),(2057712,7,31),(2057712,7,31),(2057712,7,47),(2057712,7,15)] (by decide +kernel)
private theorem g15 : Group ElevenPalettes14.first [17825792,16842752,1052672] 4 ((ElevenPalettes14.first.alphabet).drop 6) 2167057 :=
  fork ElevenPalettes14.first (a:=1052672) (tail:=(ElevenPalettes14.first.alphabet).drop 7) g16 g17
private theorem g13 : Group ElevenPalettes14.first [17825792,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 6) 3219729 :=
  fork ElevenPalettes14.first (a:=1052672) (tail:=(ElevenPalettes14.first.alphabet).drop 7) g14 g15
private theorem g12 : Group ElevenPalettes14.first [17825792,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 5) 3219729 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.first.alphabet).drop 6) 3219729 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g13 L m
private theorem g11 : Group ElevenPalettes14.first [17825792,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 4) 3219729 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::(ElevenPalettes14.first.alphabet).drop 5) 3219729 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g12 L m
private theorem g10 : Group ElevenPalettes14.first [17825792,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 3) 3219729 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::(ElevenPalettes14.first.alphabet).drop 4) 3219729 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g11 L m
private theorem g8 : Group ElevenPalettes14.first [17825792] 6 ((ElevenPalettes14.first.alphabet).drop 3) 20062481 :=
  fork ElevenPalettes14.first (a:=16842752) (tail:=(ElevenPalettes14.first.alphabet).drop 4) g9 g10
private theorem g23 : Group ElevenPalettes14.first [17825792,16846848] 5 ((ElevenPalettes14.first.alphabet).drop 7) 3215633 :=
  closeGroup ElevenPalettes14.first [(2057712,39,35),(2057712,39,35),(2057712,39,35),(2056688,88,29),(2057712,39,35),(2056688,88,29),(2057712,39,35)] (by decide +kernel)
private theorem g24 : Group ElevenPalettes14.first [17825792,16846848,1052672] 4 ((ElevenPalettes14.first.alphabet).drop 6) 2162961 :=
  closeGroup ElevenPalettes14.first [(2057648,7,31),(2057648,7,31),(2057648,7,31),(2057648,7,31),(2057648,7,31),(2057648,7,31),(2057648,7,39),(2057648,7,31),(2057648,7,55),(2057648,7,23)] (by decide +kernel)
private theorem g22 : Group ElevenPalettes14.first [17825792,16846848] 5 ((ElevenPalettes14.first.alphabet).drop 6) 3215633 :=
  fork ElevenPalettes14.first (a:=1052672) (tail:=(ElevenPalettes14.first.alphabet).drop 7) g23 g24
private theorem g21 : Group ElevenPalettes14.first [17825792,16846848] 5 ((ElevenPalettes14.first.alphabet).drop 5) 3215633 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.first.alphabet).drop 6) 3215633 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g22 L m
private theorem g20 : Group ElevenPalettes14.first [17825792,16846848] 5 ((ElevenPalettes14.first.alphabet).drop 4) 3215633 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::(ElevenPalettes14.first.alphabet).drop 5) 3215633 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g21 L m
private theorem g19 : Group ElevenPalettes14.first [17825792,16846848] 5 ((ElevenPalettes14.first.alphabet).drop 3) 3215633 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::(ElevenPalettes14.first.alphabet).drop 4) 3215633 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g20 L m
private theorem g18 : Group ElevenPalettes14.first [17825792,16846848] 5 ((ElevenPalettes14.first.alphabet).drop 2) 3215633 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::(ElevenPalettes14.first.alphabet).drop 3) 3215633 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g19 L m
private theorem g7 : Group ElevenPalettes14.first [17825792] 6 ((ElevenPalettes14.first.alphabet).drop 2) 20062481 :=
  fork ElevenPalettes14.first (a:=16846848) (tail:=(ElevenPalettes14.first.alphabet).drop 3) g8 g18
private theorem g31 : Group ElevenPalettes14.first [17825792,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 7) 2236689 :=
  closeGroup ElevenPalettes14.first [(1832760,7,63),(1832760,7,59),(1832760,7,59),(1308472,88,15),(1832760,7,51),(1308472,88,15),(1832760,7,59)] (by decide +kernel)
private theorem g32 : Group ElevenPalettes14.first [17825792,17825792,1052672] 4 ((ElevenPalettes14.first.alphabet).drop 6) 1184017 :=
  closeGroup ElevenPalettes14.first [(1828664,7,31),(1828664,7,31),(1828664,7,31),(1828664,7,31),(1828664,7,31),(1828664,7,31),(1816376,104,56),(1828664,7,55),(1828664,7,23),(1832760,7,15),(1832760,7,15)] (by decide +kernel)
private theorem g30 : Group ElevenPalettes14.first [17825792,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 6) 2236689 :=
  fork ElevenPalettes14.first (a:=1052672) (tail:=(ElevenPalettes14.first.alphabet).drop 7) g31 g32
private theorem g29 : Group ElevenPalettes14.first [17825792,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 5) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.first.alphabet).drop 6) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g30 L m
private theorem g28 : Group ElevenPalettes14.first [17825792,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 4) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::(ElevenPalettes14.first.alphabet).drop 5) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g29 L m
private theorem g27 : Group ElevenPalettes14.first [17825792,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 3) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::(ElevenPalettes14.first.alphabet).drop 4) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g28 L m
private theorem g26 : Group ElevenPalettes14.first [17825792,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 2) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::(ElevenPalettes14.first.alphabet).drop 3) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g27 L m
private theorem g25 : Group ElevenPalettes14.first [17825792,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 1) 2236689 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::(ElevenPalettes14.first.alphabet).drop 2) 2236689 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g26 L m
private theorem g6 : Group ElevenPalettes14.first [17825792] 6 ((ElevenPalettes14.first.alphabet).drop 1) 20062481 :=
  fork ElevenPalettes14.first (a:=17825792) (tail:=(ElevenPalettes14.first.alphabet).drop 2) g7 g25
private theorem g2 : Group ElevenPalettes14.first [] 7 ((ElevenPalettes14.first.alphabet).drop 1) 37888273 :=
  fork ElevenPalettes14.first (a:=17825792) (tail:=(ElevenPalettes14.first.alphabet).drop 2) g3 g6
private theorem g37 : Group ElevenPalettes14.first [17829888] 6 ((ElevenPalettes14.first.alphabet).drop 4) 20058385 :=
  closeGroup ElevenPalettes14.first [(1009632,88,28),(1009632,88,28),(1009648,88,28),(1009648,7,23),(1009648,88,28),(1009648,88,28)] (by decide +kernel)
private theorem g42 : Group ElevenPalettes14.first [17829888,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 7) 3215633 :=
  closeGroup ElevenPalettes14.first [(2057696,39,35),(2057696,39,35),(2057696,39,35),(2057680,88,28),(2057696,39,35),(2057680,88,28),(2057696,39,35)] (by decide +kernel)
private theorem g43 : Group ElevenPalettes14.first [17829888,16842752,1052672] 4 ((ElevenPalettes14.first.alphabet).drop 6) 2162961 :=
  closeGroup ElevenPalettes14.first [(2057712,7,31),(2057712,7,31),(2057712,7,31),(2057712,7,31),(2057712,7,31),(2057712,7,31),(2057712,39,35),(2057712,7,31),(2057712,7,55),(2057712,7,23)] (by decide +kernel)
private theorem g41 : Group ElevenPalettes14.first [17829888,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 6) 3215633 :=
  fork ElevenPalettes14.first (a:=1052672) (tail:=(ElevenPalettes14.first.alphabet).drop 7) g42 g43
private theorem g40 : Group ElevenPalettes14.first [17829888,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 5) 3215633 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.first.alphabet).drop 6) 3215633 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g41 L m
private theorem g39 : Group ElevenPalettes14.first [17829888,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 4) 3215633 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::(ElevenPalettes14.first.alphabet).drop 5) 3215633 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g40 L m
private theorem g38 : Group ElevenPalettes14.first [17829888,16842752] 5 ((ElevenPalettes14.first.alphabet).drop 3) 3215633 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::(ElevenPalettes14.first.alphabet).drop 4) 3215633 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g39 L m
private theorem g36 : Group ElevenPalettes14.first [17829888] 6 ((ElevenPalettes14.first.alphabet).drop 3) 20058385 :=
  fork ElevenPalettes14.first (a:=16842752) (tail:=(ElevenPalettes14.first.alphabet).drop 4) g37 g38
private theorem g44 : Group ElevenPalettes14.first [17829888,16846848] 5 ((ElevenPalettes14.first.alphabet).drop 2) 3211537 :=
  closeGroup ElevenPalettes14.first [(2057712,7,31),(2057712,7,31),(2057712,39,35),(2057712,7,31),(2057712,39,35),(2057712,7,31),(2057712,39,35),(2057712,39,35),(2057712,39,35),(2057712,39,35)] (by decide +kernel)
private theorem g35 : Group ElevenPalettes14.first [17829888] 6 ((ElevenPalettes14.first.alphabet).drop 2) 20058385 :=
  fork ElevenPalettes14.first (a:=16846848) (tail:=(ElevenPalettes14.first.alphabet).drop 3) g36 g44
private theorem g51 : Group ElevenPalettes14.first [17829888,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 7) 2232593 :=
  closeGroup ElevenPalettes14.first [(1832752,7,31),(1832752,7,31),(1832752,7,31),(1832752,7,31),(1832752,7,31),(1832752,7,31),(1832728,88,14),(1832752,7,51),(1832752,7,31),(1832728,104,52),(1832752,7,59),(1832752,7,27)] (by decide +kernel)
private theorem g52 : Group ElevenPalettes14.first [17829888,17825792,1052672] 4 ((ElevenPalettes14.first.alphabet).drop 6) 1179921 :=
  closeGroup ElevenPalettes14.first [(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,55),(1832760,7,15)] (by decide +kernel)
private theorem g50 : Group ElevenPalettes14.first [17829888,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 6) 2232593 :=
  fork ElevenPalettes14.first (a:=1052672) (tail:=(ElevenPalettes14.first.alphabet).drop 7) g51 g52
private theorem g49 : Group ElevenPalettes14.first [17829888,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 5) 2232593 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::(ElevenPalettes14.first.alphabet).drop 6) 2232593 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g50 L m
private theorem g48 : Group ElevenPalettes14.first [17829888,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 4) 2232593 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::(ElevenPalettes14.first.alphabet).drop 5) 2232593 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g49 L m
private theorem g47 : Group ElevenPalettes14.first [17829888,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 3) 2232593 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::(ElevenPalettes14.first.alphabet).drop 4) 2232593 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g48 L m
private theorem g46 : Group ElevenPalettes14.first [17829888,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 2) 2232593 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::(ElevenPalettes14.first.alphabet).drop 3) 2232593 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g47 L m
private theorem g45 : Group ElevenPalettes14.first [17829888,17825792] 5 ((ElevenPalettes14.first.alphabet).drop 1) 2232593 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::(ElevenPalettes14.first.alphabet).drop 2) 2232593 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g46 L m
private theorem g34 : Group ElevenPalettes14.first [17829888] 6 ((ElevenPalettes14.first.alphabet).drop 1) 20058385 :=
  fork ElevenPalettes14.first (a:=17825792) (tail:=(ElevenPalettes14.first.alphabet).drop 2) g35 g45
private theorem g53 : Group ElevenPalettes14.first [17829888,17829888] 5 ((ElevenPalettes14.first.alphabet).drop 0) 2228497 :=
  closeGroup ElevenPalettes14.first [(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,15),(1832760,7,59),(1832760,7,15)] (by decide +kernel)
private theorem g33 : Group ElevenPalettes14.first [17829888] 6 ((ElevenPalettes14.first.alphabet).drop 0) 20058385 :=
  fork ElevenPalettes14.first (a:=17829888) (tail:=(ElevenPalettes14.first.alphabet).drop 1) g34 g53
private theorem g1 : Group ElevenPalettes14.first [] 7 ((ElevenPalettes14.first.alphabet).drop 0) 37888273 :=
  fork ElevenPalettes14.first (a:=17829888) (tail:=(ElevenPalettes14.first.alphabet).drop 1) g2 g33
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 (ElevenPalettes14.first.alphabet) (ElevenPalettes14.first.target)) : Good ElevenPalettes14.first L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.FirstElevenTable14
