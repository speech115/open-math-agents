import CommonLeavesShape15
open Finset
namespace Erdos23AdjacentNine.CommonLeavesOpposite15
open SixTraceLabels15 SixTraceBound15 CommonLeavesShape15
open PentagonTraceCodes15 (Palette digit)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

/- The supplied palettes are checked against every completion of a trace prefix. -/
private def c0 : Palette := (10,[65792,1048832,1114112,1114128,1114368,1118208])
private def c1 : Palette := (26,[1048576,1048832,1114368])
private def c2 : Palette := (5,[1048592,1052672,1052688,1114128,1114368,1118208])
private def c3 : Palette := (5,[65552,69632,1052688,1114128,1114368,1118208])
private def c4 : Palette := (5,[65536,69648,1052688,1114128,1114368,1118208])
private def c5 : Palette := (5,[69648,1048592,1052672,1114128,1114368,1118208])
private def c6 : Palette := (5,[69648,1048576,1052688,1114128,1114368,1118208])
private theorem g3 : Group 2 [] 9 (alphabet.drop 2) 6698032 :=
  closeGroup [] (by decide +kernel)
private theorem g5 : Group 2 [1114368] 8 (alphabet.drop 2) 5583664 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c1,c1,c2,c1,c2,c2] (by decide +kernel)
private theorem g8 : Group 2 [1114368,1114368] 7 (alphabet.drop 3) 4469296 :=
  closeGroup [c1,c0,c0,c0,c1,c0,c0,c0,c0,c0,c0,c0,c0,c4,c0,c2,c0,c0,c0] (by decide +kernel)
private theorem g10 : Group 2 [1114368,1114368,1114128] 6 (alphabet.drop 3) 3355168 :=
  closeGroup [c1,c1,c1,c5,c1,c1,c2,c5,c1,c3,c1,c1,c6,c2,c3,c4,c2,c3,c3,c2,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g11 : Group 2 [1114368,1114368,1114128,1114128] 5 (alphabet.drop 2) 2241040 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g9 : Group 2 [1114368,1114368,1114128] 6 (alphabet.drop 2) 3355168 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g10 g11
private theorem g7 : Group 2 [1114368,1114368] 7 (alphabet.drop 2) 4469296 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g8 g9
private theorem g15 : Group 2 [1114368,1114368,1114368] 6 (alphabet.drop 4) 3354928 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g16 : Group 2 [1114368,1114368,1114368,1114112] 5 (alphabet.drop 3) 2240816 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g14 : Group 2 [1114368,1114368,1114368] 6 (alphabet.drop 3) 3354928 :=
  fork (a:=1114112) (tail:=alphabet.drop 4) g15 g16
private theorem g17 : Group 2 [1114368,1114368,1114368,1114128] 5 (alphabet.drop 2) 2240800 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g13 : Group 2 [1114368,1114368,1114368] 6 (alphabet.drop 2) 3354928 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g14 g17
private theorem g21 : Group 2 [1114368,1114368,1114368,1114368] 5 (alphabet.drop 4) 2240560 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g22 : Group 2 [1114368,1114368,1114368,1114368,1114112] 4 (alphabet.drop 3) 1126448 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g20 : Group 2 [1114368,1114368,1114368,1114368] 5 (alphabet.drop 3) 2240560 :=
  fork (a:=1114112) (tail:=alphabet.drop 4) g21 g22
private theorem g23 : Group 2 [1114368,1114368,1114368,1114368,1114128] 4 (alphabet.drop 2) 1126432 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g19 : Group 2 [1114368,1114368,1114368,1114368] 5 (alphabet.drop 2) 2240560 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g20 g23
private theorem g24 : Group 2 [1114368,1114368,1114368,1114368,1114368] 4 (alphabet.drop 1) 1126192 :=
  closeGroup [] (by decide +kernel)
private theorem g18 : Group 2 [1114368,1114368,1114368,1114368] 5 (alphabet.drop 1) 2240560 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g19 g24
private theorem g12 : Group 2 [1114368,1114368,1114368] 6 (alphabet.drop 1) 3354928 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g13 g18
private theorem g6 : Group 2 [1114368,1114368] 7 (alphabet.drop 1) 4469296 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g7 g12
private theorem g4 : Group 2 [1114368] 8 (alphabet.drop 1) 5583664 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g5 g6
private theorem g2 : Group 2 [] 9 (alphabet.drop 1) 6698032 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g3 g4
private theorem g27 : Group 2 [1118208] 8 (alphabet.drop 2) 5579824 :=
  closeGroup [c0,c0,c0,c1,c2,c2,c2] (by decide +kernel)
private theorem g29 : Group 2 [1118208,1114368] 7 (alphabet.drop 2) 4465456 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c1,c1,c1,c1,c2,c1,c4,c2,c1,c1,c2,c2,c2,c2,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g32 : Group 2 [1118208,1114368,1114368] 6 (alphabet.drop 3) 3351088 :=
  closeGroup [c1,c5,c1,c1,c1,c2,c5,c1,c6,c2,c1,c3,c4,c1,c1,c2,c3,c3,c2,c3,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g33 : Group 2 [1118208,1114368,1114368,1114128] 5 (alphabet.drop 2) 2236960 :=
  closeGroup [c1,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c4,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g31 : Group 2 [1118208,1114368,1114368] 6 (alphabet.drop 2) 3351088 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g32 g33
private theorem g36 : Group 2 [1118208,1114368,1114368,1114368] 5 (alphabet.drop 3) 2236720 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g37 : Group 2 [1118208,1114368,1114368,1114368,1114128] 4 (alphabet.drop 2) 1122592 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g35 : Group 2 [1118208,1114368,1114368,1114368] 5 (alphabet.drop 2) 2236720 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g36 g37
private theorem g38 : Group 2 [1118208,1114368,1114368,1114368,1114368] 4 (alphabet.drop 1) 1122352 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g34 : Group 2 [1118208,1114368,1114368,1114368] 5 (alphabet.drop 1) 2236720 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g35 g38
private theorem g30 : Group 2 [1118208,1114368,1114368] 6 (alphabet.drop 1) 3351088 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g31 g34
private theorem g28 : Group 2 [1118208,1114368] 7 (alphabet.drop 1) 4465456 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g29 g30
private theorem g26 : Group 2 [1118208] 8 (alphabet.drop 1) 5579824 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g27 g28
private theorem g40 : Group 2 [1118208,1118208] 7 (alphabet.drop 1) 4461616 :=
  closeGroup [c2,c1,c2,c2,c0,c2,c1,c1,c2,c2,c1,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g41 : Group 2 [1118208,1118208,1118208] 6 (alphabet.drop 0) 3343408 :=
  closeGroup [] (by decide +kernel)
private theorem g39 : Group 2 [1118208,1118208] 7 (alphabet.drop 0) 4461616 :=
  fork (a:=1118208) (tail:=alphabet.drop 1) g40 g41
private theorem g25 : Group 2 [1118208] 8 (alphabet.drop 0) 5579824 :=
  fork (a:=1118208) (tail:=alphabet.drop 1) g26 g39
private theorem g1 : Group 2 [] 9 (alphabet.drop 0) 6698032 :=
  fork (a:=1118208) (tail:=alphabet.drop 1) g2 g25

theorem certificate : Group 2 [] 9 alphabet (columns (row 2) (digit 2)) := by
  have h : columns (row 2) (digit 2)=6698032 := by decide +kernel
  rw [h]; exact g1

#print axioms certificate
end Erdos23AdjacentNine.CommonLeavesOpposite15
