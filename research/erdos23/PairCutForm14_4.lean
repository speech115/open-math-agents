import PairPalette14
namespace Erdos23AdjacentNine.PairCutForm14_4
open PairPalette14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group 4 [] 6 ((alphabet 4).drop 4) 572793376 :=
  closeGroup [(510,30,3),(502,30,14),(510,30,3)] (by decide +kernel)
private theorem g6 : Group 4 [268435712] 5 ((alphabet 4).drop 3) 304357664 :=
  closeGroup [(502,30,14),(238,142,28),(246,30,12),(374,113,19),(510,30,3)] (by decide +kernel)
private theorem g4 : Group 4 [] 6 ((alphabet 4).drop 3) 572793376 :=
  fork (a:=268435712) (tail:=(alphabet 4).drop 4) g5 g6
private theorem g7 : Group 4 [268435728] 5 ((alphabet 4).drop 2) 304357648 :=
  closeGroup [(494,142,28),(486,30,14),(502,30,14),(494,142,28),(502,113,19),(494,142,28),(502,113,19),(510,113,3),(510,113,3),(510,113,3)] (by decide +kernel)
private theorem g3 : Group 4 [] 6 ((alphabet 4).drop 2) 572793376 :=
  fork (a:=268435728) (tail:=(alphabet 4).drop 3) g4 g7
private theorem g10 : Group 4 [269484032] 5 ((alphabet 4).drop 3) 303309344 :=
  closeGroup [(508,30,7),(508,30,7),(380,30,7),(252,30,7),(380,30,7),(380,30,7),(252,30,7),(380,30,7)] (by decide +kernel)
private theorem g11 : Group 4 [269484032,268435728] 4 ((alphabet 4).drop 2) 34873616 :=
  closeGroup [(246,30,3),(246,30,3),(124,30,5),(380,30,5),(252,30,5),(124,30,5),(124,30,5),(380,30,5)] (by decide +kernel)
private theorem g9 : Group 4 [269484032] 5 ((alphabet 4).drop 2) 303309344 :=
  fork (a:=268435728) (tail:=(alphabet 4).drop 3) g10 g11
private theorem g12 : Group 4 [269484032,269484032] 4 ((alphabet 4).drop 1) 33825312 :=
  closeGroup [(510,30,3),(510,30,3),(510,30,3)] (by decide +kernel)
private theorem g8 : Group 4 [269484032] 5 ((alphabet 4).drop 1) 303309344 :=
  fork (a:=269484032) (tail:=(alphabet 4).drop 2) g9 g12
private theorem g2 : Group 4 [] 6 ((alphabet 4).drop 1) 572793376 :=
  fork (a:=269484032) (tail:=(alphabet 4).drop 2) g3 g8
private theorem g13 : Group 4 [269484033] 5 ((alphabet 4).drop 0) 303309343 :=
  closeGroup [] (by decide +kernel)
private theorem g1 : Group 4 [] 6 ((alphabet 4).drop 0) 572793376 :=
  fork (a:=269484033) (tail:=(alphabet 4).drop 1) g2 g13
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 6 (alphabet 4) (target 4)) : Good 4 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.PairCutForm14_4
