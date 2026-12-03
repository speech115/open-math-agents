import NinePalette15
namespace Erdos23AdjacentNine.NineCutForm1
open NinePalette15
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g4 : Group 1 [] 8 ((alphabet 1).drop 3) 69485600 :=
  closeGroup [(837144,30,15)] (by decide +kernel)
private theorem g6 : Group 1 [16781568] 7 ((alphabet 1).drop 3) 52704032 :=
  closeGroup [(3982872,30,14),(3065368,30,14),(972312,30,14)] (by decide +kernel)
private theorem g7 : Group 1 [16781568,16781568] 6 ((alphabet 1).drop 2) 35922464 :=
  closeGroup [(4179480,30,12),(4113944,30,56),(4179480,26,15),(4113944,30,56),(2016792,30,48),(3069528,49,79),(4179480,22,15),(3982872,30,56),(4118104,49,79),(4118104,49,79),(4118104,49,79),(4185720,49,15)] (by decide +kernel)
private theorem g5 : Group 1 [16781568] 7 ((alphabet 1).drop 2) 52704032 :=
  fork (a:=16781568) (tail:=(alphabet 1).drop 3) g6 g7
private theorem g3 : Group 1 [] 8 ((alphabet 1).drop 2) 69485600 :=
  fork (a:=16781568) (tail:=(alphabet 1).drop 3) g4 g5
private theorem g10 : Group 1 [17825792] 7 ((alphabet 1).drop 3) 51659808 :=
  closeGroup [(3949168,30,15),(2507376,30,15),(2507376,30,15),(414320,30,15),(414320,30,15)] (by decide +kernel)
private theorem g12 : Group 1 [17825792,16781568] 6 ((alphabet 1).drop 3) 34878240 :=
  closeGroup [(4178544,30,13),(4080240,30,13),(4080240,30,13),(3621488,30,13),(3621488,30,13),(4080240,30,13),(4080240,30,13),(1458800,30,13),(1458800,30,13),(1458800,30,13),(2511472,30,13),(2511472,30,13),(3621488,30,13),(3621488,30,13)] (by decide +kernel)
private theorem g15 : Group 1 [17825792,16781568,16781568] 5 ((alphabet 1).drop 4) 18096672 :=
  closeGroup [(3949168,30,25),(3949168,30,25),(3949168,30,25),(4084336,30,25),(4084336,30,25),(1852016,30,25),(1852016,30,25),(3560048,30,25),(3560048,30,25),(3560048,30,25)] (by decide +kernel)
private theorem g16 : Group 1 [17825792,16781568,16781568,16781312] 4 ((alphabet 1).drop 3) 1315360 :=
  closeGroup [(3424880,30,25),(3424880,30,25),(3560048,30,25),(3560048,30,25),(3560048,30,25)] (by decide +kernel)
private theorem g14 : Group 1 [17825792,16781568,16781568] 5 ((alphabet 1).drop 3) 18096672 :=
  fork (a:=16781312) (tail:=(alphabet 1).drop 4) g15 g16
private theorem g17 : Group 1 [17825792,16781568,16781568,16781568] 4 ((alphabet 1).drop 2) 1315104 :=
  closeGroup [(2511472,30,17),(2511472,30,17),(2511472,30,17),(3627632,30,15),(3627632,30,15)] (by decide +kernel)
private theorem g13 : Group 1 [17825792,16781568,16781568] 5 ((alphabet 1).drop 2) 18096672 :=
  fork (a:=16781568) (tail:=(alphabet 1).drop 3) g14 g17
private theorem g11 : Group 1 [17825792,16781568] 6 ((alphabet 1).drop 2) 34878240 :=
  fork (a:=16781568) (tail:=(alphabet 1).drop 3) g12 g13
private theorem g9 : Group 1 [17825792] 7 ((alphabet 1).drop 2) 51659808 :=
  fork (a:=16781568) (tail:=(alphabet 1).drop 3) g10 g11
private theorem g21 : Group 1 [17825792,17825792] 6 ((alphabet 1).drop 4) 33834016 :=
  closeGroup [(4185720,30,15),(4071032,30,15),(4071032,30,15),(3350136,30,15),(3350136,30,15),(3350136,30,15)] (by decide +kernel)
private theorem g22 : Group 1 [17825792,17825792,16781312] 5 ((alphabet 1).drop 3) 17052704 :=
  closeGroup [(4071032,30,15),(4071032,30,15),(1187448,30,15),(1187448,30,15),(1187448,30,15),(2236024,30,15),(1187448,30,15),(2236024,30,15),(3350136,30,15),(3350136,30,15),(3350136,30,15)] (by decide +kernel)
private theorem g20 : Group 1 [17825792,17825792] 6 ((alphabet 1).drop 3) 33834016 :=
  fork (a:=16781312) (tail:=(alphabet 1).drop 4) g21 g22
private theorem g25 : Group 1 [17825792,17825792,16781568] 5 ((alphabet 1).drop 4) 17052448 :=
  closeGroup [(3939960,30,11),(3939960,30,11),(3939960,30,11),(4071032,30,11),(3939960,30,11),(4071032,30,11),(1580664,30,11),(1580664,30,11),(3284600,30,11),(1580664,30,11),(1580664,30,11),(3284600,30,11),(3284600,30,11),(3284600,30,11)] (by decide +kernel)
private theorem g26 : Group 1 [17825792,17825792,16781568,16781312] 4 ((alphabet 1).drop 3) 271136 :=
  closeGroup [(3153528,30,11),(3153528,30,11),(3284600,30,11),(3153528,30,11),(3153528,30,11),(3284600,30,11),(3284600,30,11),(3284600,30,11)] (by decide +kernel)
private theorem g24 : Group 1 [17825792,17825792,16781568] 5 ((alphabet 1).drop 3) 17052448 :=
  fork (a:=16781312) (tail:=(alphabet 1).drop 4) g25 g26
private theorem g27 : Group 1 [17825792,17825792,16781568,16781568] 4 ((alphabet 1).drop 2) 270880 :=
  closeGroup [(7800,30,3),(7800,30,3),(7800,30,3),(2236024,30,3),(2236024,30,3),(2236024,30,3),(3350136,30,3),(2236024,30,3),(2236024,30,3),(2236024,30,3),(3350136,30,3),(3350136,30,3)] (by decide +kernel)
private theorem g23 : Group 1 [17825792,17825792,16781568] 5 ((alphabet 1).drop 2) 17052448 :=
  fork (a:=16781568) (tail:=(alphabet 1).drop 3) g24 g27
private theorem g19 : Group 1 [17825792,17825792] 6 ((alphabet 1).drop 2) 33834016 :=
  fork (a:=16781568) (tail:=(alphabet 1).drop 3) g20 g23
private theorem g28 : Group 1 [17825792,17825792,17825792] 5 ((alphabet 1).drop 1) 16008224 :=
  closeGroup [] (by decide +kernel)
private theorem g18 : Group 1 [17825792,17825792] 6 ((alphabet 1).drop 1) 33834016 :=
  fork (a:=17825792) (tail:=(alphabet 1).drop 2) g19 g28
private theorem g8 : Group 1 [17825792] 7 ((alphabet 1).drop 1) 51659808 :=
  fork (a:=17825792) (tail:=(alphabet 1).drop 2) g9 g18
private theorem g2 : Group 1 [] 8 ((alphabet 1).drop 1) 69485600 :=
  fork (a:=17825792) (tail:=(alphabet 1).drop 2) g3 g8
private theorem g30 : Group 1 [17825793] 7 ((alphabet 1).drop 1) 51659807 :=
  closeGroup [] (by decide +kernel)
private theorem g31 : Group 1 [17825793,17825793] 6 ((alphabet 1).drop 0) 33834014 :=
  closeGroup [] (by decide +kernel)
private theorem g29 : Group 1 [17825793] 7 ((alphabet 1).drop 0) 51659807 :=
  fork (a:=17825793) (tail:=(alphabet 1).drop 1) g30 g31
private theorem g1 : Group 1 [] 8 ((alphabet 1).drop 0) 69485600 :=
  fork (a:=17825793) (tail:=(alphabet 1).drop 1) g2 g29
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 8 (alphabet 1) (target 1)) : Good 1 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.NineCutForm1
