import CommonLeavesShape15
open Finset
namespace Erdos23AdjacentNine.CommonLeavesCentre15
open SixTraceLabels15 SixTraceBound15 CommonLeavesShape15
open PentagonTraceCodes15 (Palette digit)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

/- The supplied palettes are checked against every completion of a trace prefix. -/
private def c0 : Palette := (26,[1048576,1048832,1114368])
private def c1 : Palette := (21,[4112,1048592,1052672,1052688])
private def c2 : Palette := (5,[16,65552,69632,1052688,1114368,1118208])
private def c3 : Palette := (5,[69648,1048576,1048592,1052672,1052688,1114368])
private def c4 : Palette := (5,[4096,65552,69632,1052688,1114128,1114368])
private def c5 : Palette := (5,[4112,65552,69632,1114128,1118208])
private def c6 : Palette := (5,[16,69648,1048592,1052672,1114368,1118208])
private def c7 : Palette := (10,[65792,1048576,1048832,1114112,1114368])
private def c8 : Palette := (5,[4096,69648,1048592,1052672,1114128,1114368])
private def c9 : Palette := (5,[4112,1048576,1048592,1052688,1114368,1118208])
private def c10 : Palette := (5,[4112,65536,69648,1052672,1114128,1114368])
private def c11 : Palette := (26,[1048832,1114112,1114368])
private def c12 : Palette := (3,[65792,1048832,1052672,1114368,1118208])
private def c13 : Palette := (5,[4096,4112,1052688,1114112,1114128])
private def c14 : Palette := (5,[4096,1048592,1052672,1052688,1114128,1114368])
private def c15 : Palette := (5,[4112,69632,1048592,1052672,1114128,1114368])
private def c16 : Palette := (5,[16,65536,69648,1052688,1114368,1118208])
private def c17 : Palette := (5,[4096,69648,1052688,1114112,1114128])
private def c18 : Palette := (5,[4112,65536,65552,1052688,1114368,1118208])
private def c19 : Palette := (5,[65552,69648,1052672,1052688,1114112])
private def c20 : Palette := (5,[16,4096,4112,1114128,1118208])
private def c21 : Palette := (5,[16,69632,1052688,1114128,1118208])
private def c22 : Palette := (5,[4112,65536,69632,69648,1048592,1114368])
private def c23 : Palette := (5,[4112,65536,69648,1052688,1114112,1114368])
private def c24 : Palette := (5,[16,69632,69648,1114128,1118208])
private def c25 : Palette := (5,[4112,65536,69632,1052688,1114128,1114368])
private def c26 : Palette := (5,[4112,65552,69632,1048592,1114368,1118208])
private def c27 : Palette := (5,[4112,65552,69632,1052672,1114128,1114368])
private def c28 : Palette := (5,[4112,69632,69648,1048592,1114112,1114368])
private def c29 : Palette := (5,[65552,69632,69648,1048592,1118208])
private def c30 : Palette := (5,[65552,1048592,1052672,1052688,1118208])
private def c31 : Palette := (3,[65792,1048832,1114112,1114368,1118208])
private def c32 : Palette := (9,[65792,1048832,1114112,1114128,1114368])
private theorem g4 : Group 0 [] 9 (alphabet.drop 3) 5583920 :=
  closeGroup [c0,c0,c0,c0,c3,c0,c0,c28,c0,c0,c1,c19,c3,c1,c2,c3,c1,c1,c1,c1,c0,c7,c1] (by decide +kernel)
private theorem g6 : Group 0 [1114128] 8 (alphabet.drop 3) 4469792 :=
  closeGroup [c0,c0,c0,c0,c0,c8,c0,c0,c1,c8,c0,c4,c0,c0,c3,c1,c4,c10,c1,c1,c4,c4,c1,c1,c0,c0,c10,c13,c17,c1,c4] (by decide +kernel)
private theorem g7 : Group 0 [1114128,1114128] 7 (alphabet.drop 2) 3355664 :=
  closeGroup [c0,c0,c5,c8,c1,c4,c4] (by decide +kernel)
private theorem g5 : Group 0 [1114128] 8 (alphabet.drop 2) 4469792 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g6 g7
private theorem g3 : Group 0 [] 9 (alphabet.drop 2) 5583920 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g4 g5
private theorem g12 : Group 0 [1114368] 8 (alphabet.drop 5) 4469552 :=
  closeGroup [c0,c0,c22,c0,c0,c0,c0,c3,c3,c0,c29,c3,c0,c0,c1,c3,c19] (by decide +kernel)
private theorem g13 : Group 0 [1114368,1052688] 7 (alphabet.drop 4) 3416864 :=
  closeGroup [c0,c3,c1,c0,c0,c2,c22,c0,c0,c0,c3,c1,c3,c1,c1,c2,c19,c1,c1,c3,c1,c2,c3,c1,c2,c3,c1,c1,c1,c1,c1] (by decide +kernel)
private theorem g11 : Group 0 [1114368] 8 (alphabet.drop 4) 4469552 :=
  fork (a:=1052688) (tail:=alphabet.drop 5) g12 g13
private theorem g14 : Group 0 [1114368,1114112] 7 (alphabet.drop 3) 3355440 :=
  closeGroup [c0,c11,c8,c0,c0,c0,c0,c1,c11,c6,c23,c1,c17,c0,c23,c11,c11,c1,c1,c19,c1,c1,c1,c4,c2,c1,c7,c1] (by decide +kernel)
private theorem g10 : Group 0 [1114368] 8 (alphabet.drop 3) 4469552 :=
  fork (a:=1114112) (tail:=alphabet.drop 4) g11 g14
private theorem g18 : Group 0 [1114368,1114128] 7 (alphabet.drop 5) 3355424 :=
  closeGroup [c0,c0,c5,c8,c0,c0,c0,c0,c0,c10,c1,c8,c0,c10,c8,c24,c1,c1,c6] (by decide +kernel)
private theorem g19 : Group 0 [1114368,1114128,1052688] 6 (alphabet.drop 4) 2302736 :=
  closeGroup [c25,c17,c4,c25,c4,c2,c17,c1,c14,c1,c4,c21,c14,c4,c4] (by decide +kernel)
private theorem g17 : Group 0 [1114368,1114128] 7 (alphabet.drop 4) 3355424 :=
  fork (a:=1052688) (tail:=alphabet.drop 5) g18 g19
private theorem g20 : Group 0 [1114368,1114128,1114112] 6 (alphabet.drop 3) 2241312 :=
  closeGroup [c5,c11,c1,c13] (by decide +kernel)
private theorem g16 : Group 0 [1114368,1114128] 7 (alphabet.drop 3) 3355424 :=
  fork (a:=1114112) (tail:=alphabet.drop 4) g17 g20
private theorem g21 : Group 0 [1114368,1114128,1114128] 6 (alphabet.drop 2) 2241296 :=
  closeGroup [c5,c8,c10,c4] (by decide +kernel)
private theorem g15 : Group 0 [1114368,1114128] 7 (alphabet.drop 2) 3355424 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g16 g21
private theorem g9 : Group 0 [1114368] 8 (alphabet.drop 2) 4469552 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g10 g15
private theorem g26 : Group 0 [1114368,1114368] 7 (alphabet.drop 5) 3355184 :=
  closeGroup [c0,c0,c0,c15,c3,c0,c0,c0,c0,c0,c0,c0,c0,c0,c3,c1,c3,c0,c0,c15,c10,c8,c6,c0,c0,c0,c0,c0,c1,c3,c27,c3] (by decide +kernel)
private theorem g28 : Group 0 [1114368,1114368,1052688] 6 (alphabet.drop 5) 2302496 :=
  closeGroup [c3,c1,c3,c3,c0,c23,c0,c0,c1,c4,c2,c3,c0,c0,c0,c0,c0,c0,c1,c3,c1,c3,c3,c1,c2,c2,c3,c3] (by decide +kernel)
private theorem g29 : Group 0 [1114368,1114368,1052688,1052688] 5 (alphabet.drop 4) 1249808 :=
  closeGroup [c1,c2,c2,c1,c1,c2,c2,c1] (by decide +kernel)
private theorem g27 : Group 0 [1114368,1114368,1052688] 6 (alphabet.drop 4) 2302496 :=
  fork (a:=1052688) (tail:=alphabet.drop 5) g28 g29
private theorem g25 : Group 0 [1114368,1114368] 7 (alphabet.drop 4) 3355184 :=
  fork (a:=1052688) (tail:=alphabet.drop 5) g26 g27
private theorem g30 : Group 0 [1114368,1114368,1114112] 6 (alphabet.drop 3) 2241072 :=
  closeGroup [c7,c1,c7,c0,c0,c0,c0,c0,c1,c1,c7,c1,c7,c1,c7,c7,c7,c7,c7,c1] (by decide +kernel)
private theorem g24 : Group 0 [1114368,1114368] 7 (alphabet.drop 3) 3355184 :=
  fork (a:=1114112) (tail:=alphabet.drop 4) g25 g30
private theorem g31 : Group 0 [1114368,1114368,1114128] 6 (alphabet.drop 2) 2241056 :=
  closeGroup [c0,c0,c15,c8,c0,c0,c0,c0,c0,c0,c10,c15,c1,c27,c15,c8,c10,c13,c14,c13,c4,c4,c14,c7,c13] (by decide +kernel)
private theorem g23 : Group 0 [1114368,1114368] 7 (alphabet.drop 2) 3355184 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g24 g31
private theorem g36 : Group 0 [1114368,1114368,1114368] 6 (alphabet.drop 5) 2240816 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g37 : Group 0 [1114368,1114368,1114368,1052688] 5 (alphabet.drop 4) 1188128 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g35 : Group 0 [1114368,1114368,1114368] 6 (alphabet.drop 4) 2240816 :=
  fork (a:=1052688) (tail:=alphabet.drop 5) g36 g37
private theorem g38 : Group 0 [1114368,1114368,1114368,1114112] 5 (alphabet.drop 3) 1126704 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g34 : Group 0 [1114368,1114368,1114368] 6 (alphabet.drop 3) 2240816 :=
  fork (a:=1114112) (tail:=alphabet.drop 4) g35 g38
private theorem g39 : Group 0 [1114368,1114368,1114368,1114128] 5 (alphabet.drop 2) 1126688 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0] (by decide +kernel)
private theorem g33 : Group 0 [1114368,1114368,1114368] 6 (alphabet.drop 2) 2240816 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g34 g39
private theorem g40 : Group 0 [1114368,1114368,1114368,1114368] 5 (alphabet.drop 1) 1126448 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c7,c32] (by decide +kernel)
private theorem g32 : Group 0 [1114368,1114368,1114368] 6 (alphabet.drop 1) 2240816 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g33 g40
private theorem g22 : Group 0 [1114368,1114368] 7 (alphabet.drop 1) 3355184 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g23 g32
private theorem g8 : Group 0 [1114368] 8 (alphabet.drop 1) 4469552 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g9 g22
private theorem g2 : Group 0 [] 9 (alphabet.drop 1) 5583920 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g3 g8
private theorem g44 : Group 0 [1118208] 8 (alphabet.drop 3) 4465712 :=
  closeGroup [c0,c6,c0,c0,c0,c0,c0,c1,c6,c0,c3,c1,c0,c2,c16,c0,c0,c1,c1,c2,c1,c2,c1,c2,c28,c0,c0,c1,c18,c16,c2] (by decide +kernel)
private theorem g45 : Group 0 [1118208,1114128] 7 (alphabet.drop 2) 3351584 :=
  closeGroup [c0,c5,c8,c0,c0,c0,c0,c1,c5,c6,c9,c14,c18,c4,c2,c21,c5,c5] (by decide +kernel)
private theorem g43 : Group 0 [1118208] 8 (alphabet.drop 2) 4465712 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g44 g45
private theorem g50 : Group 0 [1118208,1114368] 7 (alphabet.drop 5) 3351344 :=
  closeGroup [c9,c1,c6,c0,c0,c0,c22,c29,c6,c0,c0,c0,c0,c0,c1,c1,c6,c5,c6] (by decide +kernel)
private theorem g51 : Group 0 [1118208,1114368,1052688] 6 (alphabet.drop 4) 2298656 :=
  closeGroup [c1,c9,c9,c16,c1,c30,c2,c18,c2,c2,c16,c30,c2,c2,c2] (by decide +kernel)
private theorem g49 : Group 0 [1118208,1114368] 7 (alphabet.drop 4) 3351344 :=
  fork (a:=1052688) (tail:=alphabet.drop 5) g50 g51
private theorem g52 : Group 0 [1118208,1114368,1114112] 6 (alphabet.drop 3) 2237232 :=
  closeGroup [c1,c5,c11,c31] (by decide +kernel)
private theorem g48 : Group 0 [1118208,1114368] 7 (alphabet.drop 3) 3351344 :=
  fork (a:=1114112) (tail:=alphabet.drop 4) g49 g52
private theorem g53 : Group 0 [1118208,1114368,1114128] 6 (alphabet.drop 2) 2237216 :=
  closeGroup [c5,c20,c5,c5,c5,c24,c20,c21] (by decide +kernel)
private theorem g47 : Group 0 [1118208,1114368] 7 (alphabet.drop 2) 3351344 :=
  fork (a:=1114128) (tail:=alphabet.drop 3) g48 g53
private theorem g55 : Group 0 [1118208,1114368,1114368] 6 (alphabet.drop 2) 2236976 :=
  closeGroup [c9,c9,c0,c0,c1,c26,c26,c6,c0,c0,c0,c0,c0,c0,c12,c12,c6,c9,c9,c18,c2,c2,c12,c7,c20] (by decide +kernel)
private theorem g56 : Group 0 [1118208,1114368,1114368,1114368] 5 (alphabet.drop 1) 1122608 :=
  closeGroup [c0,c0,c0,c0,c0,c0,c0,c0,c12] (by decide +kernel)
private theorem g54 : Group 0 [1118208,1114368,1114368] 6 (alphabet.drop 1) 2236976 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g55 g56
private theorem g46 : Group 0 [1118208,1114368] 7 (alphabet.drop 1) 3351344 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g47 g54
private theorem g42 : Group 0 [1118208] 8 (alphabet.drop 1) 4465712 :=
  fork (a:=1114368) (tail:=alphabet.drop 2) g43 g46
private theorem g57 : Group 0 [1118208,1118208] 7 (alphabet.drop 0) 3347504 :=
  closeGroup [c1,c5,c6,c0,c0,c2,c2,c5,c9,c5,c6,c2,c12] (by decide +kernel)
private theorem g41 : Group 0 [1118208] 8 (alphabet.drop 0) 4465712 :=
  fork (a:=1118208) (tail:=alphabet.drop 1) g42 g57
private theorem g1 : Group 0 [] 9 (alphabet.drop 0) 5583920 :=
  fork (a:=1118208) (tail:=alphabet.drop 1) g2 g41

theorem certificate : Group 0 [] 9 alphabet (columns (row 0) (digit 0)) := by
  have h : columns (row 0) (digit 0)=5583920 := by decide +kernel
  rw [h]; exact g1

#print axioms certificate
end Erdos23AdjacentNine.CommonLeavesCentre15
