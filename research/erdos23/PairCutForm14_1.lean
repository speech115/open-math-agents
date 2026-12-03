import PairPalette14
namespace Erdos23AdjacentNine.PairCutForm14_1
open PairPalette14
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g7 : Group 1 [] 6 ((alphabet 1).drop 6) 1109671936 :=
  closeGroup [(15768,97,15)] (by decide +kernel)
private theorem g8 : Group 1 [269549568] 5 ((alphabet 1).drop 5) 840122368 :=
  closeGroup [(5264,30,17),(408,30,3)] (by decide +kernel)
private theorem g6 : Group 1 [] 6 ((alphabet 1).drop 5) 1109671936 :=
  fork (a:=269549568) (tail:=(alphabet 1).drop 6) g7 g8
private theorem g10 : Group 1 [285212672] 5 ((alphabet 1).drop 5) 824459264 :=
  closeGroup [] (by decide +kernel)
private theorem g11 : Group 1 [285212672,285212672] 4 ((alphabet 1).drop 4) 539246592 :=
  closeGroup [] (by decide +kernel)
private theorem g9 : Group 1 [285212672] 5 ((alphabet 1).drop 4) 824459264 :=
  fork (a:=285212672) (tail:=(alphabet 1).drop 5) g10 g11
private theorem g5 : Group 1 [] 6 ((alphabet 1).drop 4) 1109671936 :=
  fork (a:=285212672) (tail:=(alphabet 1).drop 5) g6 g9
private theorem g14 : Group 1 [285212673] 5 ((alphabet 1).drop 5) 824459263 :=
  closeGroup [] (by decide +kernel)
private theorem g15 : Group 1 [285212673,285212672] 4 ((alphabet 1).drop 4) 539246591 :=
  closeGroup [] (by decide +kernel)
private theorem g13 : Group 1 [285212673] 5 ((alphabet 1).drop 4) 824459263 :=
  fork (a:=285212672) (tail:=(alphabet 1).drop 5) g14 g15
private theorem g16 : Group 1 [285212673,285212673] 4 ((alphabet 1).drop 3) 539246590 :=
  closeGroup [] (by decide +kernel)
private theorem g12 : Group 1 [285212673] 5 ((alphabet 1).drop 3) 824459263 :=
  fork (a:=285212673) (tail:=(alphabet 1).drop 4) g13 g16
private theorem g4 : Group 1 [] 6 ((alphabet 1).drop 3) 1109671936 :=
  fork (a:=285212673) (tail:=(alphabet 1).drop 4) g5 g12
private theorem g20 : Group 1 [285216768] 5 ((alphabet 1).drop 5) 824455168 :=
  closeGroup [(5264,30,17),(16528,30,3),(21504,30,19),(1152,30,7)] (by decide +kernel)
private theorem g21 : Group 1 [285216768,285212672] 4 ((alphabet 1).drop 4) 539242496 :=
  closeGroup [] (by decide +kernel)
private theorem g19 : Group 1 [285216768] 5 ((alphabet 1).drop 4) 824455168 :=
  fork (a:=285212672) (tail:=(alphabet 1).drop 5) g20 g21
private theorem g22 : Group 1 [285216768,285212673] 4 ((alphabet 1).drop 3) 539242495 :=
  closeGroup [] (by decide +kernel)
private theorem g18 : Group 1 [285216768] 5 ((alphabet 1).drop 3) 824455168 :=
  fork (a:=285212673) (tail:=(alphabet 1).drop 4) g19 g22
private theorem g23 : Group 1 [285216768,285216768] 4 ((alphabet 1).drop 2) 539238400 :=
  closeGroup [(408,30,3),(136,30,7),(0,30,15)] (by decide +kernel)
private theorem g17 : Group 1 [285216768] 5 ((alphabet 1).drop 2) 824455168 :=
  fork (a:=285216768) (tail:=(alphabet 1).drop 3) g18 g23
private theorem g3 : Group 1 [] 6 ((alphabet 1).drop 2) 1109671936 :=
  fork (a:=285216768) (tail:=(alphabet 1).drop 3) g4 g17
private theorem g27 : Group 1 [286261248] 5 ((alphabet 1).drop 4) 823410688 :=
  closeGroup [(16384,30,17),(21648,30,17),(144,30,3)] (by decide +kernel)
private theorem g28 : Group 1 [286261248,285212673] 4 ((alphabet 1).drop 3) 538198015 :=
  closeGroup [] (by decide +kernel)
private theorem g26 : Group 1 [286261248] 5 ((alphabet 1).drop 3) 823410688 :=
  fork (a:=285212673) (tail:=(alphabet 1).drop 4) g27 g28
private theorem g29 : Group 1 [286261248,285216768] 4 ((alphabet 1).drop 2) 538193920 :=
  closeGroup [(144,30,3),(24,30,7)] (by decide +kernel)
private theorem g25 : Group 1 [286261248] 5 ((alphabet 1).drop 2) 823410688 :=
  fork (a:=285216768) (tail:=(alphabet 1).drop 3) g26 g29
private theorem g30 : Group 1 [286261248,286261248] 4 ((alphabet 1).drop 1) 537149440 :=
  closeGroup [(408,30,3)] (by decide +kernel)
private theorem g24 : Group 1 [286261248] 5 ((alphabet 1).drop 1) 823410688 :=
  fork (a:=286261248) (tail:=(alphabet 1).drop 2) g25 g30
private theorem g2 : Group 1 [] 6 ((alphabet 1).drop 1) 1109671936 :=
  fork (a:=286261248) (tail:=(alphabet 1).drop 2) g3 g24
private theorem g35 : Group 1 [286261249] 5 ((alphabet 1).drop 4) 823410687 :=
  closeGroup [] (by decide +kernel)
private theorem g36 : Group 1 [286261249,285212673] 4 ((alphabet 1).drop 3) 538198014 :=
  closeGroup [] (by decide +kernel)
private theorem g34 : Group 1 [286261249] 5 ((alphabet 1).drop 3) 823410687 :=
  fork (a:=285212673) (tail:=(alphabet 1).drop 4) g35 g36
private theorem g37 : Group 1 [286261249,285216768] 4 ((alphabet 1).drop 2) 538193919 :=
  closeGroup [] (by decide +kernel)
private theorem g33 : Group 1 [286261249] 5 ((alphabet 1).drop 2) 823410687 :=
  fork (a:=285216768) (tail:=(alphabet 1).drop 3) g34 g37
private theorem g38 : Group 1 [286261249,286261248] 4 ((alphabet 1).drop 1) 537149439 :=
  closeGroup [] (by decide +kernel)
private theorem g32 : Group 1 [286261249] 5 ((alphabet 1).drop 1) 823410687 :=
  fork (a:=286261248) (tail:=(alphabet 1).drop 2) g33 g38
private theorem g39 : Group 1 [286261249,286261249] 4 ((alphabet 1).drop 0) 537149438 :=
  closeGroup [] (by decide +kernel)
private theorem g31 : Group 1 [286261249] 5 ((alphabet 1).drop 0) 823410687 :=
  fork (a:=286261249) (tail:=(alphabet 1).drop 1) g32 g39
private theorem g1 : Group 1 [] 6 ((alphabet 1).drop 0) 1109671936 :=
  fork (a:=286261249) (tail:=(alphabet 1).drop 1) g2 g31
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 6 (alphabet 1) (target 1)) : Good 1 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.PairCutForm14_1
