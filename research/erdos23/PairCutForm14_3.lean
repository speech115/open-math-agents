import PairPalette14
namespace Erdos23AdjacentNine.PairCutForm14_3
open PairPalette14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g6 : Group 3 [] 6 ((alphabet 3).drop 5) 1109664256 :=
  closeGroup [] (by decide +kernel)
private theorem g7 : Group 3 [269549568] 5 ((alphabet 3).drop 4) 840114688 :=
  closeGroup [(15768,14,15)] (by decide +kernel)
private theorem g5 : Group 3 [] 6 ((alphabet 3).drop 4) 1109664256 :=
  fork (a:=269549568) (tail:=(alphabet 3).drop 5) g6 g7
private theorem g9 : Group 3 [285212672] 5 ((alphabet 3).drop 4) 824451584 :=
  closeGroup [(5264,30,7)] (by decide +kernel)
private theorem g10 : Group 3 [285212672,285212672] 4 ((alphabet 3).drop 3) 539238912 :=
  closeGroup [(408,30,15)] (by decide +kernel)
private theorem g8 : Group 3 [285212672] 5 ((alphabet 3).drop 3) 824451584 :=
  fork (a:=285212672) (tail:=(alphabet 3).drop 4) g9 g10
private theorem g4 : Group 3 [] 6 ((alphabet 3).drop 3) 1109664256 :=
  fork (a:=285212672) (tail:=(alphabet 3).drop 4) g5 g8
private theorem g13 : Group 3 [285212673] 5 ((alphabet 3).drop 4) 824451583 :=
  closeGroup [] (by decide +kernel)
private theorem g14 : Group 3 [285212673,285212672] 4 ((alphabet 3).drop 3) 539238911 :=
  closeGroup [] (by decide +kernel)
private theorem g12 : Group 3 [285212673] 5 ((alphabet 3).drop 3) 824451583 :=
  fork (a:=285212672) (tail:=(alphabet 3).drop 4) g13 g14
private theorem g15 : Group 3 [285212673,285212673] 4 ((alphabet 3).drop 2) 539238910 :=
  closeGroup [] (by decide +kernel)
private theorem g11 : Group 3 [285212673] 5 ((alphabet 3).drop 2) 824451583 :=
  fork (a:=285212673) (tail:=(alphabet 3).drop 3) g12 g15
private theorem g3 : Group 3 [] 6 ((alphabet 3).drop 2) 1109664256 :=
  fork (a:=285212673) (tail:=(alphabet 3).drop 3) g4 g11
private theorem g18 : Group 3 [286261248] 5 ((alphabet 3).drop 3) 823403008 :=
  closeGroup [(5264,30,11),(5264,30,19),(408,30,7),(408,30,7)] (by decide +kernel)
private theorem g19 : Group 3 [286261248,285212673] 4 ((alphabet 3).drop 2) 538190335 :=
  closeGroup [] (by decide +kernel)
private theorem g17 : Group 3 [286261248] 5 ((alphabet 3).drop 2) 823403008 :=
  fork (a:=285212673) (tail:=(alphabet 3).drop 3) g18 g19
private theorem g20 : Group 3 [286261248,286261248] 4 ((alphabet 3).drop 1) 537141760 :=
  closeGroup [(408,30,3),(408,30,3),(408,30,3)] (by decide +kernel)
private theorem g16 : Group 3 [286261248] 5 ((alphabet 3).drop 1) 823403008 :=
  fork (a:=286261248) (tail:=(alphabet 3).drop 2) g17 g20
private theorem g2 : Group 3 [] 6 ((alphabet 3).drop 1) 1109664256 :=
  fork (a:=286261248) (tail:=(alphabet 3).drop 2) g3 g16
private theorem g24 : Group 3 [286261249] 5 ((alphabet 3).drop 3) 823403007 :=
  closeGroup [] (by decide +kernel)
private theorem g25 : Group 3 [286261249,285212673] 4 ((alphabet 3).drop 2) 538190334 :=
  closeGroup [] (by decide +kernel)
private theorem g23 : Group 3 [286261249] 5 ((alphabet 3).drop 2) 823403007 :=
  fork (a:=285212673) (tail:=(alphabet 3).drop 3) g24 g25
private theorem g26 : Group 3 [286261249,286261248] 4 ((alphabet 3).drop 1) 537141759 :=
  closeGroup [] (by decide +kernel)
private theorem g22 : Group 3 [286261249] 5 ((alphabet 3).drop 1) 823403007 :=
  fork (a:=286261248) (tail:=(alphabet 3).drop 2) g23 g26
private theorem g27 : Group 3 [286261249,286261249] 4 ((alphabet 3).drop 0) 537141758 :=
  closeGroup [] (by decide +kernel)
private theorem g21 : Group 3 [286261249] 5 ((alphabet 3).drop 0) 823403007 :=
  fork (a:=286261249) (tail:=(alphabet 3).drop 1) g22 g27
private theorem g1 : Group 3 [] 6 ((alphabet 3).drop 0) 1109664256 :=
  fork (a:=286261249) (tail:=(alphabet 3).drop 1) g2 g21
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 6 (alphabet 3) (target 3)) : Good 3 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.PairCutForm14_3
