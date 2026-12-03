import NinePalette15
namespace Erdos23AdjacentNine.NineCutForm3
open NinePalette15
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g4 : Group 3 [] 8 ((alphabet 3).drop 3) 71451170 :=
  closeGroup [] (by decide +kernel)
private theorem g5 : Group 3 [16777488] 7 ((alphabet 3).drop 2) 54673682 :=
  closeGroup [(4185720,56,15)] (by decide +kernel)
private theorem g3 : Group 3 [] 8 ((alphabet 3).drop 2) 71451170 :=
  fork (a:=16777488) (tail:=(alphabet 3).drop 3) g4 g5
private theorem g9 : Group 3 [17825792] 7 ((alphabet 3).drop 4) 53625378 :=
  closeGroup [] (by decide +kernel)
private theorem g10 : Group 3 [17825792,16777472] 6 ((alphabet 3).drop 3) 36847906 :=
  closeGroup [] (by decide +kernel)
private theorem g8 : Group 3 [17825792] 7 ((alphabet 3).drop 3) 53625378 :=
  fork (a:=16777472) (tail:=(alphabet 3).drop 4) g9 g10
private theorem g12 : Group 3 [17825792,16777488] 6 ((alphabet 3).drop 3) 36847890 :=
  closeGroup [(4181568,56,15)] (by decide +kernel)
private theorem g13 : Group 3 [17825792,16777488,16777488] 5 ((alphabet 3).drop 2) 20070402 :=
  closeGroup [] (by decide +kernel)
private theorem g11 : Group 3 [17825792,16777488] 6 ((alphabet 3).drop 2) 36847890 :=
  fork (a:=16777488) (tail:=(alphabet 3).drop 3) g12 g13
private theorem g7 : Group 3 [17825792] 7 ((alphabet 3).drop 2) 53625378 :=
  fork (a:=16777488) (tail:=(alphabet 3).drop 3) g8 g11
private theorem g15 : Group 3 [17825792,17825792] 6 ((alphabet 3).drop 2) 35799586 :=
  closeGroup [(4184160,14,15)] (by decide +kernel)
private theorem g16 : Group 3 [17825792,17825792,17825792] 5 ((alphabet 3).drop 1) 17973794 :=
  closeGroup [] (by decide +kernel)
private theorem g14 : Group 3 [17825792,17825792] 6 ((alphabet 3).drop 1) 35799586 :=
  fork (a:=17825792) (tail:=(alphabet 3).drop 2) g15 g16
private theorem g6 : Group 3 [17825792] 7 ((alphabet 3).drop 1) 53625378 :=
  fork (a:=17825792) (tail:=(alphabet 3).drop 2) g7 g14
private theorem g2 : Group 3 [] 8 ((alphabet 3).drop 1) 71451170 :=
  fork (a:=17825792) (tail:=(alphabet 3).drop 2) g3 g6
private theorem g21 : Group 3 [17825793] 7 ((alphabet 3).drop 4) 53625377 :=
  closeGroup [] (by decide +kernel)
private theorem g22 : Group 3 [17825793,16777472] 6 ((alphabet 3).drop 3) 36847905 :=
  closeGroup [(4050496,70,113)] (by decide +kernel)
private theorem g20 : Group 3 [17825793] 7 ((alphabet 3).drop 3) 53625377 :=
  fork (a:=16777472) (tail:=(alphabet 3).drop 4) g21 g22
private theorem g24 : Group 3 [17825793,16777488] 6 ((alphabet 3).drop 3) 36847889 :=
  closeGroup [(4181568,70,113),(4181568,57,14),(4181568,57,14)] (by decide +kernel)
private theorem g25 : Group 3 [17825793,16777488,16777488] 5 ((alphabet 3).drop 2) 20070401 :=
  closeGroup [(4185664,57,14),(4185664,57,14)] (by decide +kernel)
private theorem g23 : Group 3 [17825793,16777488] 6 ((alphabet 3).drop 2) 36847889 :=
  fork (a:=16777488) (tail:=(alphabet 3).drop 3) g24 g25
private theorem g19 : Group 3 [17825793] 7 ((alphabet 3).drop 2) 53625377 :=
  fork (a:=16777488) (tail:=(alphabet 3).drop 3) g20 g23
private theorem g27 : Group 3 [17825793,17825792] 6 ((alphabet 3).drop 2) 35799585 :=
  closeGroup [(4184160,14,15),(4118624,14,59),(4118624,14,59),(4053088,14,27),(3987552,14,59),(4118624,14,59)] (by decide +kernel)
private theorem g28 : Group 3 [17825793,17825792,17825792] 5 ((alphabet 3).drop 1) 17973793 :=
  closeGroup [(4168816,14,31)] (by decide +kernel)
private theorem g26 : Group 3 [17825793,17825792] 6 ((alphabet 3).drop 1) 35799585 :=
  fork (a:=17825792) (tail:=(alphabet 3).drop 2) g27 g28
private theorem g18 : Group 3 [17825793] 7 ((alphabet 3).drop 1) 53625377 :=
  fork (a:=17825792) (tail:=(alphabet 3).drop 2) g19 g26
private theorem g32 : Group 3 [17825793,17825793] 6 ((alphabet 3).drop 3) 35799584 :=
  closeGroup [(4184160,14,15),(4118624,14,59),(4184160,14,15),(4118624,14,59),(1955936,70,115),(2021472,14,51),(3070048,57,76),(4184160,14,15)] (by decide +kernel)
private theorem g33 : Group 3 [17825793,17825793,16777488] 5 ((alphabet 3).drop 2) 19022096 :=
  closeGroup [(4053088,70,115),(3987552,14,59),(4118624,14,59),(4053088,70,115),(4118624,57,76),(4053088,70,115),(4118624,57,76),(4184160,56,15),(4184160,56,15),(4184160,56,15)] (by decide +kernel)
private theorem g31 : Group 3 [17825793,17825793] 6 ((alphabet 3).drop 2) 35799584 :=
  fork (a:=16777488) (tail:=(alphabet 3).drop 3) g32 g33
private theorem g34 : Group 3 [17825793,17825793,17825792] 5 ((alphabet 3).drop 1) 17973792 :=
  closeGroup [(4168816,14,31),(3120240,14,31),(3120240,14,31),(2071664,14,15),(1023088,14,23),(3120240,14,23),(4185720,14,15)] (by decide +kernel)
private theorem g30 : Group 3 [17825793,17825793] 6 ((alphabet 3).drop 1) 35799584 :=
  fork (a:=17825792) (tail:=(alphabet 3).drop 2) g31 g34
private theorem g35 : Group 3 [17825793,17825793,17825793] 5 ((alphabet 3).drop 0) 17973791 :=
  closeGroup [] (by decide +kernel)
private theorem g29 : Group 3 [17825793,17825793] 6 ((alphabet 3).drop 0) 35799584 :=
  fork (a:=17825793) (tail:=(alphabet 3).drop 1) g30 g35
private theorem g17 : Group 3 [17825793] 7 ((alphabet 3).drop 0) 53625377 :=
  fork (a:=17825793) (tail:=(alphabet 3).drop 1) g18 g29
private theorem g1 : Group 3 [] 8 ((alphabet 3).drop 0) 71451170 :=
  fork (a:=17825793) (tail:=(alphabet 3).drop 1) g2 g17
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 8 (alphabet 3) (target 3)) : Good 3 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.NineCutForm3
