import PairPalette14
namespace Erdos23AdjacentNine.PairCutForm14_0
open PairPalette14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group 0 [] 6 ((alphabet 0).drop 4) 572662306 :=
  closeGroup [(15870,49,15)] (by decide +kernel)
private theorem g6 : Group 0 [268435728] 5 ((alphabet 0).drop 3) 304226578 :=
  closeGroup [(14698,165,12),(15868,49,15),(14842,113,11),(15870,49,15),(14846,89,3),(15870,89,3)] (by decide +kernel)
private theorem g4 : Group 0 [] 6 ((alphabet 0).drop 3) 572662306 :=
  fork (a:=268435728) (tail:=(alphabet 0).drop 4) g5 g6
private theorem g10 : Group 0 [269484032] 5 ((alphabet 0).drop 5) 303178274 :=
  closeGroup [] (by decide +kernel)
private theorem g11 : Group 0 [269484032,268435712] 4 ((alphabet 0).drop 4) 34742562 :=
  closeGroup [(22774,78,21)] (by decide +kernel)
private theorem g9 : Group 0 [269484032] 5 ((alphabet 0).drop 4) 303178274 :=
  fork (a:=268435712) (tail:=(alphabet 0).drop 5) g10 g11
private theorem g12 : Group 0 [269484032,268435728] 4 ((alphabet 0).drop 3) 34742546 :=
  closeGroup [(22774,78,21),(22710,78,21),(24822,142,28),(25846,142,28)] (by decide +kernel)
private theorem g8 : Group 0 [269484032] 5 ((alphabet 0).drop 3) 303178274 :=
  fork (a:=268435728) (tail:=(alphabet 0).drop 4) g9 g12
private theorem g13 : Group 0 [269484032,269484032] 4 ((alphabet 0).drop 2) 33694242 :=
  closeGroup [(15870,14,15)] (by decide +kernel)
private theorem g7 : Group 0 [269484032] 5 ((alphabet 0).drop 2) 303178274 :=
  fork (a:=269484032) (tail:=(alphabet 0).drop 3) g8 g13
private theorem g3 : Group 0 [] 6 ((alphabet 0).drop 2) 572662306 :=
  fork (a:=269484032) (tail:=(alphabet 0).drop 3) g4 g7
private theorem g18 : Group 0 [269484033] 5 ((alphabet 0).drop 5) 303178273 :=
  closeGroup [(13554,166,12)] (by decide +kernel)
private theorem g19 : Group 0 [269484033,268435712] 4 ((alphabet 0).drop 4) 34742561 :=
  closeGroup [(22774,78,19),(22772,78,21),(20726,78,19),(22774,78,19)] (by decide +kernel)
private theorem g17 : Group 0 [269484033] 5 ((alphabet 0).drop 4) 303178273 :=
  fork (a:=268435712) (tail:=(alphabet 0).drop 5) g18 g19
private theorem g26 : Group 0 [269484033,268435728] 4 ((alphabet 0).drop 9) 34742545 :=
  closeGroup [(22774,78,21),(22710,78,21),(22772,78,21),(21812,89,19),(22708,78,21)] (by decide +kernel)
private theorem g27 : Group 0 [269484033,268435728,16846848] 3 ((alphabet 0).drop 8) 17895697 :=
  closeGroup [(28918,78,17),(28914,142,29),(28854,78,17),(30966,166,28),(29990,89,19),(30902,78,17),(29942,90,19),(29938,142,29),(29810,89,19),(31990,90,19)] (by decide +kernel)
private theorem g25 : Group 0 [269484033,268435728] 4 ((alphabet 0).drop 8) 34742545 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 9) g26 g27
private theorem g24 : Group 0 [269484033,268435728] 4 ((alphabet 0).drop 7) 34742545 := by
  intro L m; change L∈TraceBags15.bags 4 (268435456::(alphabet 0).drop 8) 34742545 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g25 L m
private theorem g23 : Group 0 [269484033,268435728] 4 ((alphabet 0).drop 6) 34742545 := by
  intro L m; change L∈TraceBags15.bags 4 (268435457::(alphabet 0).drop 7) 34742545 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g24 L m
private theorem g22 : Group 0 [269484033,268435728] 4 ((alphabet 0).drop 5) 34742545 := by
  intro L m; change L∈TraceBags15.bags 4 (268435472::(alphabet 0).drop 6) 34742545 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g23 L m
private theorem g21 : Group 0 [269484033,268435728] 4 ((alphabet 0).drop 4) 34742545 := by
  intro L m; change L∈TraceBags15.bags 4 (268435712::(alphabet 0).drop 5) 34742545 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g22 L m
private theorem g20 : Group 0 [269484033,268435728] 4 ((alphabet 0).drop 3) 34742545 := by
  intro L m; change L∈TraceBags15.bags 4 (268435728::(alphabet 0).drop 4) 34742545 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g21 L m
private theorem g16 : Group 0 [269484033] 5 ((alphabet 0).drop 3) 303178273 :=
  fork (a:=268435728) (tail:=(alphabet 0).drop 4) g17 g20
private theorem g28 : Group 0 [269484033,269484032] 4 ((alphabet 0).drop 2) 33694241 :=
  closeGroup [(15868,14,15),(14842,78,11)] (by decide +kernel)
private theorem g15 : Group 0 [269484033] 5 ((alphabet 0).drop 2) 303178273 :=
  fork (a:=269484032) (tail:=(alphabet 0).drop 3) g16 g28
private theorem g29 : Group 0 [269484033,269484033] 4 ((alphabet 0).drop 1) 33694240 :=
  closeGroup [(15870,14,15),(14846,78,3),(15870,78,3)] (by decide +kernel)
private theorem g14 : Group 0 [269484033] 5 ((alphabet 0).drop 1) 303178273 :=
  fork (a:=269484033) (tail:=(alphabet 0).drop 2) g15 g29
private theorem g2 : Group 0 [] 6 ((alphabet 0).drop 1) 572662306 :=
  fork (a:=269484033) (tail:=(alphabet 0).drop 2) g3 g14
private theorem g35 : Group 0 [269484288] 5 ((alphabet 0).drop 5) 303178018 :=
  closeGroup [(23014,78,23),(22886,78,19),(22982,78,23),(20838,78,19),(22886,78,19),(22758,142,28),(22950,142,20),(24806,142,28),(25830,142,28)] (by decide +kernel)
private theorem g36 : Group 0 [269484288,268435712] 4 ((alphabet 0).drop 4) 34742306 :=
  closeGroup [(15862,90,19),(23030,90,19)] (by decide +kernel)
private theorem g34 : Group 0 [269484288] 5 ((alphabet 0).drop 4) 303178018 :=
  fork (a:=268435712) (tail:=(alphabet 0).drop 5) g35 g36
private theorem g37 : Group 0 [269484288,268435728] 4 ((alphabet 0).drop 3) 34742290 :=
  closeGroup [(9686,89,3),(15830,177,14),(22774,142,28),(20918,89,19),(22966,89,3),(24822,142,28),(13750,89,19),(14774,89,3),(25846,89,19)] (by decide +kernel)
private theorem g33 : Group 0 [269484288] 5 ((alphabet 0).drop 3) 303178018 :=
  fork (a:=268435728) (tail:=(alphabet 0).drop 4) g34 g37
private theorem g38 : Group 0 [269484288,269484032] 4 ((alphabet 0).drop 2) 33693986 :=
  closeGroup [(23022,166,28),(15862,89,19)] (by decide +kernel)
private theorem g32 : Group 0 [269484288] 5 ((alphabet 0).drop 2) 303178018 :=
  fork (a:=269484032) (tail:=(alphabet 0).drop 3) g33 g38
private theorem g39 : Group 0 [269484288,269484033] 4 ((alphabet 0).drop 1) 33693985 :=
  closeGroup [(22894,78,19),(6606,90,3),(22990,78,23),(18894,165,28),(15830,142,14),(20846,78,19),(22894,78,19),(14766,165,28),(14774,90,3)] (by decide +kernel)
private theorem g31 : Group 0 [269484288] 5 ((alphabet 0).drop 1) 303178018 :=
  fork (a:=269484033) (tail:=(alphabet 0).drop 2) g32 g39
private theorem g40 : Group 0 [269484288,269484288] 4 ((alphabet 0).drop 0) 33693730 :=
  closeGroup [(15870,89,3),(23038,89,3),(15870,89,3)] (by decide +kernel)
private theorem g30 : Group 0 [269484288] 5 ((alphabet 0).drop 0) 303178018 :=
  fork (a:=269484288) (tail:=(alphabet 0).drop 1) g31 g40
private theorem g1 : Group 0 [] 6 ((alphabet 0).drop 0) 572662306 :=
  fork (a:=269484288) (tail:=(alphabet 0).drop 1) g2 g30
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 6 (alphabet 0) (target 0)) : Good 0 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.PairCutForm14_0
