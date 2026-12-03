import PairPalette14
namespace Erdos23AdjacentNine.PairCutForm14_2
open PairPalette14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group 2 [] 6 ((alphabet 2).drop 4) 1109664256 :=
  closeGroup [] (by decide +kernel)
private theorem g6 : Group 2 [285212672] 5 ((alphabet 2).drop 3) 824451584 :=
  closeGroup [] (by decide +kernel)
private theorem g4 : Group 2 [] 6 ((alphabet 2).drop 3) 1109664256 :=
  fork (a:=285212672) (tail:=(alphabet 2).drop 4) g5 g6
private theorem g8 : Group 2 [285212673] 5 ((alphabet 2).drop 3) 824451583 :=
  closeGroup [] (by decide +kernel)
private theorem g9 : Group 2 [285212673,285212673] 4 ((alphabet 2).drop 2) 539238910 :=
  closeGroup [] (by decide +kernel)
private theorem g7 : Group 2 [285212673] 5 ((alphabet 2).drop 2) 824451583 :=
  fork (a:=285212673) (tail:=(alphabet 2).drop 3) g8 g9
private theorem g3 : Group 2 [] 6 ((alphabet 2).drop 2) 1109664256 :=
  fork (a:=285212673) (tail:=(alphabet 2).drop 3) g4 g7
private theorem g11 : Group 2 [286261248] 5 ((alphabet 2).drop 2) 823403008 :=
  closeGroup [] (by decide +kernel)
private theorem g12 : Group 2 [286261248,286261248] 4 ((alphabet 2).drop 1) 537141760 :=
  closeGroup [] (by decide +kernel)
private theorem g10 : Group 2 [286261248] 5 ((alphabet 2).drop 1) 823403008 :=
  fork (a:=286261248) (tail:=(alphabet 2).drop 2) g11 g12
private theorem g2 : Group 2 [] 6 ((alphabet 2).drop 1) 1109664256 :=
  fork (a:=286261248) (tail:=(alphabet 2).drop 2) g3 g10
private theorem g15 : Group 2 [286261249] 5 ((alphabet 2).drop 2) 823403007 :=
  closeGroup [] (by decide +kernel)
private theorem g16 : Group 2 [286261249,286261248] 4 ((alphabet 2).drop 1) 537141759 :=
  closeGroup [] (by decide +kernel)
private theorem g14 : Group 2 [286261249] 5 ((alphabet 2).drop 1) 823403007 :=
  fork (a:=286261248) (tail:=(alphabet 2).drop 2) g15 g16
private theorem g17 : Group 2 [286261249,286261249] 4 ((alphabet 2).drop 0) 537141758 :=
  closeGroup [] (by decide +kernel)
private theorem g13 : Group 2 [286261249] 5 ((alphabet 2).drop 0) 823403007 :=
  fork (a:=286261249) (tail:=(alphabet 2).drop 1) g14 g17
private theorem g1 : Group 2 [] 6 ((alphabet 2).drop 0) 1109664256 :=
  fork (a:=286261249) (tail:=(alphabet 2).drop 1) g2 g13
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 6 (alphabet 2) (target 2)) : Good 2 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.PairCutForm14_2
