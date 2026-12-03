import SeparateLeaves15
namespace Erdos23AdjacentNine.OppositeLeavesTable15
open SixTraceLabels15 SixTraceBound15 SeparateLeaves15
open PentagonTraceCodes15 (digit Palette)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

section
/- Certificates for the triple class at physical label 0. -/
private def c0_0 : Palette := (5,[65536,1048576,1052688,1114112,1114128,1118208,1118224])
private def c0_1 : Palette := (5,[65536,1048592,1052672,1114112,1114128,1118208,1118224])
private def c0_2 : Palette := (5,[1048577,1052688,1114112,1114128,1118208,1118224])
private def c0_3 : Palette := (5,[1048577,1048592,1052672,1114128,1118208,1118224])
private def c0_4 : Palette := (5,[65792,69648,1052688,1114112,1114128,1118208])
private def c0_5 : Palette := (5,[65552,65792,1052688,1114112,1118208,1118224])
private def c0_6 : Palette := (5,[65792,69632,1052688,1114112,1114128,1118224])
private def c0_7 : Palette := (5,[65792,69648,1048592,1114112,1118208,1118224])
private def c0_8 : Palette := (5,[65792,69648,1052672,1114112,1114128,1118224])
private def c0_9 : Palette := (5,[4112,65792,1114112,1114128,1118208,1118224])
private def c0_10 : Palette := (5,[65792,69648,1048576,1114128,1118208,1118224])
private def c0_11 : Palette := (5,[65552,1048576,1052672,1114112,1114128,1118208,1118224])
private def c0_12 : Palette := (5,[65792,69648,1052688,1114112,1118224])
private def c0_13 : Palette := (5,[69632,1048576,1048592,1114112,1114128,1118208,1118224])
private def c0_14 : Palette := (5,[4112,1048592,1114112,1118208,1118224])
private def c0_15 : Palette := (5,[4112,1052672,1114112,1114128,1118224])
private def c0_16 : Palette := (5,[4112,1052688,1114112,1114128,1118208])
private def c0_17 : Palette := (5,[4112,1052688,1114112,1118224])
private def c0_18 : Palette := (5,[65536,1048592,1052688,1114112,1118208,1118224])
private def c0_19 : Palette := (5,[65536,1052672,1052688,1114112,1114128,1118224])
private def c0_20 : Palette := (5,[65552,65792,1052688,1114128,1118208])
private def c0_21 : Palette := (5,[65792,69632,1052688,1114128,1118208])
private def c0_22 : Palette := (5,[65792,69648,1048592,1114128,1118208])
private theorem g0_4 : Group true 0 [] 9 ((alphabet true).drop 3) 6631986 :=
  closeGroup [c0_4,c0_0,c0_0] (by decide +kernel)
private theorem g0_6 : Group true 0 [1114128] 8 ((alphabet true).drop 3) 5517858 :=
  closeGroup [c0_4,c0_2,c0_4,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_7 : Group true 0 [1114128,1114128] 7 ((alphabet true).drop 2) 4403730 :=
  closeGroup [c0_8,c0_6,c0_1,c0_6,c0_1,c0_0,c0_1,c0_1] (by decide +kernel)
private theorem g0_5 : Group true 0 [1114128] 8 ((alphabet true).drop 2) 5517858 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_6 g0_7
private theorem g0_3 : Group true 0 [] 9 ((alphabet true).drop 2) 6631986 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_4 g0_5
private theorem g0_10 : Group true 0 [1118208] 8 ((alphabet true).drop 3) 5513778 :=
  closeGroup [c0_4,c0_2,c0_4,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_12 : Group true 0 [1118208,1114128] 7 ((alphabet true).drop 3) 4399650 :=
  closeGroup [c0_22,c0_4,c0_21,c0_20,c0_0,c0_1,c0_0,c0_16,c0_4,c0_13,c0_11,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_13 : Group true 0 [1118208,1114128,1114128] 6 ((alphabet true).drop 2) 3285522 :=
  closeGroup [c0_4,c0_9,c0_4,c0_1,c0_1,c0_0,c0_2,c0_2,c0_0,c0_4,c0_0,c0_1,c0_1,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_1,c0_0,c0_1,c0_0] (by decide +kernel)
private theorem g0_11 : Group true 0 [1118208,1114128] 7 ((alphabet true).drop 2) 4399650 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_12 g0_13
private theorem g0_9 : Group true 0 [1118208] 8 ((alphabet true).drop 2) 5513778 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_10 g0_11
private theorem g0_16 : Group true 0 [1118208,1118208] 7 ((alphabet true).drop 3) 4395570 :=
  closeGroup [c0_7,c0_5,c0_1,c0_5,c0_1,c0_0] (by decide +kernel)
private theorem g0_18 : Group true 0 [1118208,1118208,1114128] 6 ((alphabet true).drop 3) 3281442 :=
  closeGroup [c0_4,c0_9,c0_4,c0_1,c0_1,c0_0,c0_2,c0_2,c0_0,c0_4,c0_0,c0_1,c0_1,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_19 : Group true 0 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 2167314 :=
  closeGroup [c0_0,c0_0,c0_0,c0_2,c0_2,c0_0,c0_1,c0_1,c0_0,c0_1,c0_1,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_17 : Group true 0 [1118208,1118208,1114128] 6 ((alphabet true).drop 2) 3281442 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_18 g0_19
private theorem g0_15 : Group true 0 [1118208,1118208] 7 ((alphabet true).drop 2) 4395570 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_16 g0_17
private theorem g0_20 : Group true 0 [1118208,1118208,1118208] 6 ((alphabet true).drop 1) 3277362 :=
  closeGroup [c0_1,c0_1,c0_0,c0_1,c0_1,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_14 : Group true 0 [1118208,1118208] 7 ((alphabet true).drop 1) 4395570 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g0_15 g0_20
private theorem g0_8 : Group true 0 [1118208] 8 ((alphabet true).drop 1) 5513778 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g0_9 g0_14
private theorem g0_2 : Group true 0 [] 9 ((alphabet true).drop 1) 6631986 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g0_3 g0_8
private theorem g0_24 : Group true 0 [1118224] 8 ((alphabet true).drop 3) 5513762 :=
  closeGroup [c0_7,c0_12,c0_6,c0_5,c0_0,c0_1,c0_0,c0_17,c0_12,c0_6,c0_5,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_26 : Group true 0 [1118224,1114128] 7 ((alphabet true).drop 3) 4399634 :=
  closeGroup [c0_8,c0_3,c0_3,c0_6,c0_19,c0_8,c0_15,c0_8,c0_1,c0_1,c0_0,c0_2,c0_2,c0_0,c0_6,c0_0,c0_1,c0_1,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_27 : Group true 0 [1118224,1114128,1114128] 6 ((alphabet true).drop 2) 3285506 :=
  closeGroup [c0_6,c0_3,c0_3,c0_1,c0_1,c0_0,c0_1,c0_1,c0_0,c0_1,c0_0] (by decide +kernel)
private theorem g0_25 : Group true 0 [1118224,1114128] 7 ((alphabet true).drop 2) 4399634 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_26 g0_27
private theorem g0_23 : Group true 0 [1118224] 8 ((alphabet true).drop 2) 5513762 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_24 g0_25
private theorem g0_30 : Group true 0 [1118224,1118208] 7 ((alphabet true).drop 3) 4395554 :=
  closeGroup [c0_7,c0_3,c0_3,c0_5,c0_18,c0_7,c0_14,c0_7,c0_1,c0_1,c0_0,c0_2,c0_2,c0_0,c0_5,c0_0,c0_1,c0_1,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_33 : Group true 0 [1118224,1118208,1114128] 6 ((alphabet true).drop 4) 3281426 :=
  closeGroup [c0_0,c0_9,c0_10,c0_13,c0_3,c0_3,c0_11,c0_3,c0_3,c0_1,c0_1,c0_0,c0_0,c0_0,c0_2] (by decide +kernel)
private theorem g0_34 : Group true 0 [1118224,1118208,1114128,1114112] 5 ((alphabet true).drop 3) 2167314 :=
  closeGroup [c0_0,c0_0,c0_0,c0_2,c0_2,c0_0,c0_1,c0_1,c0_0,c0_1,c0_1,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_32 : Group true 0 [1118224,1118208,1114128] 6 ((alphabet true).drop 3) 3281426 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g0_33 g0_34
private theorem g0_35 : Group true 0 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 2167298 :=
  closeGroup [c0_0,c0_0,c0_0,c0_2,c0_2,c0_0,c0_0,c0_0,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_31 : Group true 0 [1118224,1118208,1114128] 6 ((alphabet true).drop 2) 3281426 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_32 g0_35
private theorem g0_29 : Group true 0 [1118224,1118208] 7 ((alphabet true).drop 2) 4395554 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_30 g0_31
private theorem g0_36 : Group true 0 [1118224,1118208,1118208] 6 ((alphabet true).drop 1) 3277346 :=
  closeGroup [c0_5,c0_3,c0_3,c0_1,c0_1,c0_0,c0_1,c0_1,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_2,c0_2,c0_0,c0_0,c0_0,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_28 : Group true 0 [1118224,1118208] 7 ((alphabet true).drop 1) 4395554 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g0_29 g0_36
private theorem g0_22 : Group true 0 [1118224] 8 ((alphabet true).drop 1) 5513762 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g0_23 g0_28
private theorem g0_41 : Group true 0 [1118224,1118224] 7 ((alphabet true).drop 4) 4395538 :=
  closeGroup [c0_7,c0_6,c0_5,c0_1,c0_0] (by decide +kernel)
private theorem g0_43 : Group true 0 [1118224,1118224,1114112] 6 ((alphabet true).drop 4) 3281426 :=
  closeGroup [c0_0,c0_9,c0_7,c0_6,c0_7,c0_6,c0_5,c0_5,c0_8,c0_1,c0_1,c0_0,c0_0,c0_0,c0_2] (by decide +kernel)
private theorem g0_44 : Group true 0 [1118224,1118224,1114112,1114112] 5 ((alphabet true).drop 3) 2167314 :=
  closeGroup [c0_0,c0_0,c0_0,c0_2,c0_2,c0_0,c0_1,c0_1,c0_0,c0_1,c0_1,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_42 : Group true 0 [1118224,1118224,1114112] 6 ((alphabet true).drop 3) 3281426 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g0_43 g0_44
private theorem g0_40 : Group true 0 [1118224,1118224] 7 ((alphabet true).drop 3) 4395538 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g0_41 g0_42
private theorem g0_45 : Group true 0 [1118224,1118224,1114128] 6 ((alphabet true).drop 2) 3281410 :=
  closeGroup [c0_0,c0_10,c0_6,c0_0,c0_3,c0_1,c0_3,c0_0,c0_0,c0_0,c0_2,c0_2,c0_0,c0_0,c0_0,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_39 : Group true 0 [1118224,1118224] 7 ((alphabet true).drop 2) 4395538 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_40 g0_45
private theorem g0_48 : Group true 0 [1118224,1118224,1118208] 6 ((alphabet true).drop 3) 3277330 :=
  closeGroup [c0_0,c0_5,c0_10,c0_0,c0_3,c0_1,c0_3,c0_0,c0_0,c0_0,c0_2,c0_2,c0_0,c0_0,c0_0,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_49 : Group true 0 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 2) 2163202 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_2,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_47 : Group true 0 [1118224,1118224,1118208] 6 ((alphabet true).drop 2) 3277330 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g0_48 g0_49
private theorem g0_50 : Group true 0 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 1) 2159122 :=
  closeGroup [] (by decide +kernel)
private theorem g0_46 : Group true 0 [1118224,1118224,1118208] 6 ((alphabet true).drop 1) 3277330 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g0_47 g0_50
private theorem g0_38 : Group true 0 [1118224,1118224] 7 ((alphabet true).drop 1) 4395538 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g0_39 g0_46
private theorem g0_51 : Group true 0 [1118224,1118224,1118224] 6 ((alphabet true).drop 0) 3277314 :=
  closeGroup [c0_0,c0_0,c0_0,c0_5,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_2,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_37 : Group true 0 [1118224,1118224] 7 ((alphabet true).drop 0) 4395538 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g0_38 g0_51
private theorem g0_21 : Group true 0 [1118224] 8 ((alphabet true).drop 0) 5513762 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g0_22 g0_37
private theorem g0_1 : Group true 0 [] 9 ((alphabet true).drop 0) 6631986 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g0_2 g0_21
private theorem pos0 : Group true 0 [] 9 (alphabet true) (columns (row true 0) (digit 0)) := by
  have h : columns (row true 0) (digit 0)=6631986 := by decide +kernel
  rw [h]; exact g0_1
end

section
/- Certificates for the triple class at physical label 1. -/
private def c1_0 : Palette := (5,[65536,69648,1048592,1052672,1114112,1114128,1118208,1118224])
private def c1_1 : Palette := (5,[65552,69632,1048576,1052688,1114112,1114128,1118208,1118224])
private def c1_2 : Palette := (5,[69648,1048577,1052688,1114112,1114128,1118208,1118224])
private def c1_3 : Palette := (5,[65552,69632,1048592,1052672,1114112,1114128,1118208,1118224])
private def c1_4 : Palette := (5,[4112,69648,1048576,1114112,1114128,1118208,1118224])
private def c1_5 : Palette := (5,[65536,69632,1048592,1052688,1114112,1114128,1118208,1118224])
private def c1_6 : Palette := (5,[65552,69648,1048576,1052672,1114112,1114128,1118208,1118224])
private def c1_7 : Palette := (5,[65536,65552,1048592,1052688,1114112,1118208,1118224])
private theorem g1_4 : Group true 1 [] 9 ((alphabet true).drop 3) 6701377 :=
  closeGroup [c1_2,c1_2] (by decide +kernel)
private theorem g1_5 : Group true 1 [1114128] 8 ((alphabet true).drop 2) 5587249 :=
  closeGroup [c1_0,c1_1,c1_0,c1_1,c1_0,c1_2,c1_1,c1_0,c1_0,c1_1,c1_0,c1_1,c1_0,c1_1,c1_0] (by decide +kernel)
private theorem g1_3 : Group true 1 [] 9 ((alphabet true).drop 2) 6701377 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_4 g1_5
private theorem g1_8 : Group true 1 [1118208] 8 ((alphabet true).drop 3) 5583169 :=
  closeGroup [c1_0,c1_1,c1_0,c1_1] (by decide +kernel)
private theorem g1_10 : Group true 1 [1118208,1114128] 7 ((alphabet true).drop 3) 4469041 :=
  closeGroup [c1_0,c1_2,c1_5,c1_6,c1_1,c1_2,c1_0,c1_0,c1_2,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0] (by decide +kernel)
private theorem g1_12 : Group true 1 [1118208,1114128,1114128] 6 ((alphabet true).drop 3) 3354913 :=
  closeGroup [c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_2,c1_1,c1_1,c1_1,c1_0,c1_0,c1_1,c1_1,c1_0,c1_1,c1_0] (by decide +kernel)
private theorem g1_13 : Group true 1 [1118208,1114128,1114128,1114128] 5 ((alphabet true).drop 2) 2240785 :=
  closeGroup [c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_1,c1_0,c1_0,c1_1,c1_0] (by decide +kernel)
private theorem g1_11 : Group true 1 [1118208,1114128,1114128] 6 ((alphabet true).drop 2) 3354913 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_12 g1_13
private theorem g1_9 : Group true 1 [1118208,1114128] 7 ((alphabet true).drop 2) 4469041 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_10 g1_11
private theorem g1_7 : Group true 1 [1118208] 8 ((alphabet true).drop 2) 5583169 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_8 g1_9
private theorem g1_16 : Group true 1 [1118208,1118208] 7 ((alphabet true).drop 3) 4464961 :=
  closeGroup [c1_0,c1_7,c1_1,c1_0,c1_0,c1_1] (by decide +kernel)
private theorem g1_18 : Group true 1 [1118208,1118208,1114128] 6 ((alphabet true).drop 3) 3350833 :=
  closeGroup [c1_0,c1_0,c1_0,c1_1,c1_1,c1_0,c1_1,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_2,c1_1,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_1,c1_0] (by decide +kernel)
private theorem g1_22 : Group true 1 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 5) 2236705 :=
  closeGroup [c1_0,c1_4,c1_0,c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_23 : Group true 1 [1118208,1118208,1114128,1114128,1052688] 4 ((alphabet true).drop 4) 1184017 :=
  closeGroup [c1_1,c1_0,c1_1,c1_2,c1_1,c1_1,c1_1,c1_0,c1_2,c1_0,c1_1,c1_1,c1_1,c1_1,c1_1] (by decide +kernel)
private theorem g1_21 : Group true 1 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 4) 2236705 :=
  fork (a:=1052688) (tail:=(alphabet true).drop 5) g1_22 g1_23
private theorem g1_24 : Group true 1 [1118208,1118208,1114128,1114128,1114112] 4 ((alphabet true).drop 3) 1122593 :=
  closeGroup [c1_0,c1_4,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_20 : Group true 1 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 3) 2236705 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_21 g1_24
private theorem g1_25 : Group true 1 [1118208,1118208,1114128,1114128,1114128] 4 ((alphabet true).drop 2) 1122577 :=
  closeGroup [c1_1,c1_0,c1_2,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_0] (by decide +kernel)
private theorem g1_19 : Group true 1 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 2236705 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_20 g1_25
private theorem g1_17 : Group true 1 [1118208,1118208,1114128] 6 ((alphabet true).drop 2) 3350833 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_18 g1_19
private theorem g1_15 : Group true 1 [1118208,1118208] 7 ((alphabet true).drop 2) 4464961 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_16 g1_17
private theorem g1_28 : Group true 1 [1118208,1118208,1118208] 6 ((alphabet true).drop 3) 3346753 :=
  closeGroup [c1_0,c1_1,c1_0,c1_1] (by decide +kernel)
private theorem g1_30 : Group true 1 [1118208,1118208,1118208,1114128] 5 ((alphabet true).drop 3) 2232625 :=
  closeGroup [c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_1,c1_1,c1_0,c1_0,c1_1] (by decide +kernel)
private theorem g1_31 : Group true 1 [1118208,1118208,1118208,1114128,1114128] 4 ((alphabet true).drop 2) 1118497 :=
  closeGroup [c1_1,c1_0,c1_1,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_29 : Group true 1 [1118208,1118208,1118208,1114128] 5 ((alphabet true).drop 2) 2232625 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_30 g1_31
private theorem g1_27 : Group true 1 [1118208,1118208,1118208] 6 ((alphabet true).drop 2) 3346753 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_28 g1_29
private theorem g1_32 : Group true 1 [1118208,1118208,1118208,1118208] 5 ((alphabet true).drop 1) 2228545 :=
  closeGroup [c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_26 : Group true 1 [1118208,1118208,1118208] 6 ((alphabet true).drop 1) 3346753 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_27 g1_32
private theorem g1_14 : Group true 1 [1118208,1118208] 7 ((alphabet true).drop 1) 4464961 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_15 g1_26
private theorem g1_6 : Group true 1 [1118208] 8 ((alphabet true).drop 1) 5583169 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_7 g1_14
private theorem g1_2 : Group true 1 [] 9 ((alphabet true).drop 1) 6701377 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_3 g1_6
private theorem g1_36 : Group true 1 [1118224] 8 ((alphabet true).drop 3) 5583153 :=
  closeGroup [c1_0,c1_2,c1_5,c1_6,c1_1,c1_2,c1_0,c1_0,c1_2,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0] (by decide +kernel)
private theorem g1_38 : Group true 1 [1118224,1114128] 7 ((alphabet true).drop 3) 4469025 :=
  closeGroup [c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_2,c1_1,c1_1,c1_1,c1_0,c1_0,c1_1,c1_1,c1_0,c1_1,c1_0] (by decide +kernel)
private theorem g1_39 : Group true 1 [1118224,1114128,1114128] 6 ((alphabet true).drop 2) 3354897 :=
  closeGroup [c1_0,c1_3,c1_3,c1_0,c1_1,c1_1,c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_1,c1_0,c1_0,c1_1,c1_1,c1_0,c1_1,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_37 : Group true 1 [1118224,1114128] 7 ((alphabet true).drop 2) 4469025 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_38 g1_39
private theorem g1_35 : Group true 1 [1118224] 8 ((alphabet true).drop 2) 5583153 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_36 g1_37
private theorem g1_42 : Group true 1 [1118224,1118208] 7 ((alphabet true).drop 3) 4464945 :=
  closeGroup [c1_0,c1_0,c1_0,c1_1,c1_1,c1_0,c1_1,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_2,c1_1,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_1,c1_0] (by decide +kernel)
private theorem g1_45 : Group true 1 [1118224,1118208,1114128] 6 ((alphabet true).drop 4) 3350817 :=
  closeGroup [c1_0,c1_0,c1_3,c1_6,c1_3,c1_0,c1_3,c1_1,c1_2,c1_5,c1_1,c1_1] (by decide +kernel)
private theorem g1_48 : Group true 1 [1118224,1118208,1114128,1114112] 5 ((alphabet true).drop 5) 2236705 :=
  closeGroup [c1_0,c1_4,c1_0,c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_49 : Group true 1 [1118224,1118208,1114128,1114112,1052688] 4 ((alphabet true).drop 4) 1184017 :=
  closeGroup [c1_1,c1_0,c1_1,c1_2,c1_1,c1_1,c1_1,c1_0,c1_2,c1_0,c1_1,c1_1,c1_1,c1_1,c1_1] (by decide +kernel)
private theorem g1_47 : Group true 1 [1118224,1118208,1114128,1114112] 5 ((alphabet true).drop 4) 2236705 :=
  fork (a:=1052688) (tail:=(alphabet true).drop 5) g1_48 g1_49
private theorem g1_50 : Group true 1 [1118224,1118208,1114128,1114112,1114112] 4 ((alphabet true).drop 3) 1122593 :=
  closeGroup [c1_0,c1_4,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_46 : Group true 1 [1118224,1118208,1114128,1114112] 5 ((alphabet true).drop 3) 2236705 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_47 g1_50
private theorem g1_44 : Group true 1 [1118224,1118208,1114128] 6 ((alphabet true).drop 3) 3350817 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_45 g1_46
private theorem g1_53 : Group true 1 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 4) 2236689 :=
  closeGroup [c1_0,c1_1,c1_0,c1_0,c1_1,c1_0,c1_1,c1_1,c1_0,c1_0,c1_0,c1_1,c1_1,c1_3,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_1,c1_1,c1_0,c1_0] (by decide +kernel)
private theorem g1_54 : Group true 1 [1118224,1118208,1114128,1114128,1114112] 4 ((alphabet true).drop 3) 1122577 :=
  closeGroup [c1_1,c1_0,c1_2,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0] (by decide +kernel)
private theorem g1_52 : Group true 1 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 3) 2236689 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_53 g1_54
private theorem g1_55 : Group true 1 [1118224,1118208,1114128,1114128,1114128] 4 ((alphabet true).drop 2) 1122561 :=
  closeGroup [c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_51 : Group true 1 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 2236689 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_52 g1_55
private theorem g1_43 : Group true 1 [1118224,1118208,1114128] 6 ((alphabet true).drop 2) 3350817 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_44 g1_51
private theorem g1_41 : Group true 1 [1118224,1118208] 7 ((alphabet true).drop 2) 4464945 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_42 g1_43
private theorem g1_58 : Group true 1 [1118224,1118208,1118208] 6 ((alphabet true).drop 3) 3346737 :=
  closeGroup [c1_6,c1_3,c1_0,c1_3,c1_1,c1_5,c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_1,c1_1,c1_0,c1_0,c1_1] (by decide +kernel)
private theorem g1_61 : Group true 1 [1118224,1118208,1118208,1114128] 5 ((alphabet true).drop 4) 2232609 :=
  closeGroup [c1_0,c1_1,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_3,c1_1,c1_3,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_3,c1_0,c1_0,c1_1,c1_1,c1_1,c1_1,c1_1,c1_0,c1_0] (by decide +kernel)
private theorem g1_62 : Group true 1 [1118224,1118208,1118208,1114128,1114112] 4 ((alphabet true).drop 3) 1118497 :=
  closeGroup [c1_1,c1_0,c1_1,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0] (by decide +kernel)
private theorem g1_60 : Group true 1 [1118224,1118208,1118208,1114128] 5 ((alphabet true).drop 3) 2232609 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_61 g1_62
private theorem g1_63 : Group true 1 [1118224,1118208,1118208,1114128,1114128] 4 ((alphabet true).drop 2) 1118481 :=
  closeGroup [c1_0,c1_1,c1_1,c1_1,c1_0,c1_0,c1_0,c1_1,c1_2,c1_2,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_59 : Group true 1 [1118224,1118208,1118208,1114128] 5 ((alphabet true).drop 2) 2232609 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_60 g1_63
private theorem g1_57 : Group true 1 [1118224,1118208,1118208] 6 ((alphabet true).drop 2) 3346737 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_58 g1_59
private theorem g1_64 : Group true 1 [1118224,1118208,1118208,1118208] 5 ((alphabet true).drop 1) 2228529 :=
  closeGroup [c1_1,c1_1,c1_3,c1_0,c1_0,c1_0,c1_1,c1_1,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_56 : Group true 1 [1118224,1118208,1118208] 6 ((alphabet true).drop 1) 3346737 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_57 g1_64
private theorem g1_40 : Group true 1 [1118224,1118208] 7 ((alphabet true).drop 1) 4464945 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_41 g1_56
private theorem g1_34 : Group true 1 [1118224] 8 ((alphabet true).drop 1) 5583153 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_35 g1_40
private theorem g1_69 : Group true 1 [1118224,1118224] 7 ((alphabet true).drop 4) 4464929 :=
  closeGroup [] (by decide +kernel)
private theorem g1_71 : Group true 1 [1118224,1118224,1114112] 6 ((alphabet true).drop 4) 3350817 :=
  closeGroup [c1_0,c1_0,c1_3,c1_6,c1_3,c1_0,c1_3,c1_1,c1_2,c1_5,c1_1,c1_1] (by decide +kernel)
private theorem g1_74 : Group true 1 [1118224,1118224,1114112,1114112] 5 ((alphabet true).drop 5) 2236705 :=
  closeGroup [c1_0,c1_4,c1_0,c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_3,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_75 : Group true 1 [1118224,1118224,1114112,1114112,1052688] 4 ((alphabet true).drop 4) 1184017 :=
  closeGroup [c1_1,c1_0,c1_1,c1_2,c1_1,c1_1,c1_1,c1_0,c1_2,c1_0,c1_1,c1_1,c1_1,c1_1,c1_1] (by decide +kernel)
private theorem g1_73 : Group true 1 [1118224,1118224,1114112,1114112] 5 ((alphabet true).drop 4) 2236705 :=
  fork (a:=1052688) (tail:=(alphabet true).drop 5) g1_74 g1_75
private theorem g1_76 : Group true 1 [1118224,1118224,1114112,1114112,1114112] 4 ((alphabet true).drop 3) 1122593 :=
  closeGroup [c1_0,c1_4,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_72 : Group true 1 [1118224,1118224,1114112,1114112] 5 ((alphabet true).drop 3) 2236705 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_73 g1_76
private theorem g1_70 : Group true 1 [1118224,1118224,1114112] 6 ((alphabet true).drop 3) 3350817 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_71 g1_72
private theorem g1_68 : Group true 1 [1118224,1118224] 7 ((alphabet true).drop 3) 4464929 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_69 g1_70
private theorem g1_79 : Group true 1 [1118224,1118224,1114128] 6 ((alphabet true).drop 4) 3350801 :=
  closeGroup [c1_4,c1_1,c1_1,c1_0,c1_0,c1_0,c1_1,c1_5] (by decide +kernel)
private theorem g1_81 : Group true 1 [1118224,1118224,1114128,1114112] 5 ((alphabet true).drop 4) 2236689 :=
  closeGroup [c1_0,c1_1,c1_0,c1_0,c1_1,c1_0,c1_1,c1_1,c1_0,c1_0,c1_0,c1_1,c1_1,c1_3,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_1,c1_1,c1_0,c1_0] (by decide +kernel)
private theorem g1_82 : Group true 1 [1118224,1118224,1114128,1114112,1114112] 4 ((alphabet true).drop 3) 1122577 :=
  closeGroup [c1_1,c1_0,c1_2,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0] (by decide +kernel)
private theorem g1_80 : Group true 1 [1118224,1118224,1114128,1114112] 5 ((alphabet true).drop 3) 2236689 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_81 g1_82
private theorem g1_78 : Group true 1 [1118224,1118224,1114128] 6 ((alphabet true).drop 3) 3350801 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_79 g1_80
private theorem g1_83 : Group true 1 [1118224,1118224,1114128,1114128] 5 ((alphabet true).drop 2) 2236673 :=
  closeGroup [c1_1,c1_1,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_77 : Group true 1 [1118224,1118224,1114128] 6 ((alphabet true).drop 2) 3350801 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_78 g1_83
private theorem g1_67 : Group true 1 [1118224,1118224] 7 ((alphabet true).drop 2) 4464929 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_68 g1_77
private theorem g1_87 : Group true 1 [1118224,1118224,1118208] 6 ((alphabet true).drop 4) 3346721 :=
  closeGroup [c1_4,c1_1,c1_0,c1_0,c1_1,c1_0,c1_1,c1_5] (by decide +kernel)
private theorem g1_89 : Group true 1 [1118224,1118224,1118208,1114112] 5 ((alphabet true).drop 4) 2232609 :=
  closeGroup [c1_0,c1_1,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_3,c1_1,c1_3,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_3,c1_0,c1_0,c1_1,c1_1,c1_1,c1_1,c1_1,c1_0,c1_0] (by decide +kernel)
private theorem g1_90 : Group true 1 [1118224,1118224,1118208,1114112,1114112] 4 ((alphabet true).drop 3) 1118497 :=
  closeGroup [c1_1,c1_0,c1_1,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_1,c1_0] (by decide +kernel)
private theorem g1_88 : Group true 1 [1118224,1118224,1118208,1114112] 5 ((alphabet true).drop 3) 2232609 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_89 g1_90
private theorem g1_86 : Group true 1 [1118224,1118224,1118208] 6 ((alphabet true).drop 3) 3346721 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_87 g1_88
private theorem g1_93 : Group true 1 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 4) 2232593 :=
  closeGroup [c1_1,c1_0,c1_0,c1_4,c1_1,c1_1,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_1,c1_0,c1_1] (by decide +kernel)
private theorem g1_94 : Group true 1 [1118224,1118224,1118208,1114128,1114112] 4 ((alphabet true).drop 3) 1118481 :=
  closeGroup [c1_0,c1_1,c1_1,c1_1,c1_0,c1_0,c1_0,c1_1,c1_2,c1_2,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_92 : Group true 1 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 3) 2232593 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_93 g1_94
private theorem g1_95 : Group true 1 [1118224,1118224,1118208,1114128,1114128] 4 ((alphabet true).drop 2) 1118465 :=
  closeGroup [c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_91 : Group true 1 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 2) 2232593 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_92 g1_95
private theorem g1_85 : Group true 1 [1118224,1118224,1118208] 6 ((alphabet true).drop 2) 3346721 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_86 g1_91
private theorem g1_98 : Group true 1 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 3) 2228513 :=
  closeGroup [c1_1,c1_1,c1_1,c1_0,c1_0,c1_0,c1_0,c1_3,c1_0,c1_0,c1_1,c1_1,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_99 : Group true 1 [1118224,1118224,1118208,1118208,1114128] 4 ((alphabet true).drop 2) 1114385 :=
  closeGroup [c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_97 : Group true 1 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 2) 2228513 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_98 g1_99
private theorem g1_100 : Group true 1 [1118224,1118224,1118208,1118208,1118208] 4 ((alphabet true).drop 1) 1110305 :=
  closeGroup [] (by decide +kernel)
private theorem g1_96 : Group true 1 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 1) 2228513 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_97 g1_100
private theorem g1_84 : Group true 1 [1118224,1118224,1118208] 6 ((alphabet true).drop 1) 3346721 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_85 g1_96
private theorem g1_66 : Group true 1 [1118224,1118224] 7 ((alphabet true).drop 1) 4464929 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_67 g1_84
private theorem g1_105 : Group true 1 [1118224,1118224,1118224] 6 ((alphabet true).drop 4) 3346705 :=
  closeGroup [c1_1,c1_0,c1_3,c1_3,c1_0,c1_1] (by decide +kernel)
private theorem g1_107 : Group true 1 [1118224,1118224,1118224,1114112] 5 ((alphabet true).drop 4) 2232593 :=
  closeGroup [c1_1,c1_0,c1_0,c1_4,c1_1,c1_1,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_1,c1_0,c1_1] (by decide +kernel)
private theorem g1_108 : Group true 1 [1118224,1118224,1118224,1114112,1114112] 4 ((alphabet true).drop 3) 1118481 :=
  closeGroup [c1_0,c1_1,c1_1,c1_1,c1_0,c1_0,c1_0,c1_1,c1_2,c1_2,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_106 : Group true 1 [1118224,1118224,1118224,1114112] 5 ((alphabet true).drop 3) 2232593 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_107 g1_108
private theorem g1_104 : Group true 1 [1118224,1118224,1118224] 6 ((alphabet true).drop 3) 3346705 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g1_105 g1_106
private theorem g1_109 : Group true 1 [1118224,1118224,1118224,1114128] 5 ((alphabet true).drop 2) 2232577 :=
  closeGroup [c1_0,c1_1,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_103 : Group true 1 [1118224,1118224,1118224] 6 ((alphabet true).drop 2) 3346705 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g1_104 g1_109
private theorem g1_110 : Group true 1 [1118224,1118224,1118224,1118208] 5 ((alphabet true).drop 1) 2228497 :=
  closeGroup [c1_0,c1_1,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_102 : Group true 1 [1118224,1118224,1118224] 6 ((alphabet true).drop 1) 3346705 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g1_103 g1_110
private theorem g1_111 : Group true 1 [1118224,1118224,1118224,1118224] 5 ((alphabet true).drop 0) 2228481 :=
  closeGroup [c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_101 : Group true 1 [1118224,1118224,1118224] 6 ((alphabet true).drop 0) 3346705 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g1_102 g1_111
private theorem g1_65 : Group true 1 [1118224,1118224] 7 ((alphabet true).drop 0) 4464929 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g1_66 g1_101
private theorem g1_33 : Group true 1 [1118224] 8 ((alphabet true).drop 0) 5583153 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g1_34 g1_65
private theorem g1_1 : Group true 1 [] 9 ((alphabet true).drop 0) 6701377 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g1_2 g1_33
private theorem pos1 : Group true 1 [] 9 (alphabet true) (columns (row true 1) (digit 1)) := by
  have h : columns (row true 1) (digit 1)=6701377 := by decide +kernel
  rw [h]; exact g1_1
end

section
/- Certificates for the triple class at physical label 2. -/
private def c2_0 : Palette := (5,[65536,69648,1048576,1114112,1114128,1118208,1118224])
private def c2_1 : Palette := (5,[65552,69632,1048576,1114112,1114128,1118208,1118224])
private def c2_2 : Palette := (5,[65552,65792,69632,1114128,1118208,1118224])
private def c2_3 : Palette := (5,[69648,1048577,1048592,1114112,1118208,1118224])
private def c2_4 : Palette := (5,[69648,1048577,1052672,1114112,1114128,1118224])
private def c2_5 : Palette := (5,[69648,1048577,1052688,1114112,1114128,1118208])
private def c2_6 : Palette := (5,[65552,1048577,1052688,1114112,1118208,1118224])
private def c2_7 : Palette := (5,[4112,1048577,1114112,1114128,1118208,1118224])
private def c2_8 : Palette := (5,[65536,65792,69648,1114128,1118208,1118224])
private def c2_9 : Palette := (5,[69632,1048577,1052688,1114112,1114128,1118224])
private def c2_10 : Palette := (5,[65536,65552,1052672,1114112,1114128,1118208,1118224])
private def c2_11 : Palette := (5,[65536,69632,1048592,1114112,1114128,1118208,1118224])
private def c2_12 : Palette := (5,[65536,69648,1052688,1114112,1118224])
private def c2_13 : Palette := (5,[65536,1048577,1052688,1114128,1118208,1118224])
private def c2_14 : Palette := (5,[4112,65552,1114112,1118208,1118224])
private def c2_15 : Palette := (5,[4112,69632,1114112,1114128,1118224])
private def c2_16 : Palette := (5,[4112,69648,1114112,1114128,1118208])
private def c2_17 : Palette := (5,[4112,69648,1114112,1118224])
private def c2_18 : Palette := (5,[65552,65792,69648,1114112,1118208,1118224])
private def c2_19 : Palette := (5,[65552,65792,69648,1114128,1118208])
private def c2_20 : Palette := (5,[65552,69632,1052688,1114112,1114128,1118208])
private def c2_21 : Palette := (5,[65792,69632,69648,1114112,1114128,1118224])
private def c2_22 : Palette := (5,[65792,69632,69648,1114128,1118208])
private theorem g2_4 : Group true 2 [] 9 ((alphabet true).drop 3) 5648946 :=
  closeGroup [c2_5,c2_0,c2_0] (by decide +kernel)
private theorem g2_6 : Group true 2 [1114128] 8 ((alphabet true).drop 3) 4534818 :=
  closeGroup [c2_4,c2_5,c2_0,c2_5,c2_0,c2_0] (by decide +kernel)
private theorem g2_7 : Group true 2 [1114128,1114128] 7 ((alphabet true).drop 2) 3420690 :=
  closeGroup [c2_4,c2_9,c2_4,c2_1,c2_0,c2_1,c2_1,c2_1] (by decide +kernel)
private theorem g2_5 : Group true 2 [1114128] 8 ((alphabet true).drop 2) 4534818 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_6 g2_7
private theorem g2_3 : Group true 2 [] 9 ((alphabet true).drop 2) 5648946 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_4 g2_5
private theorem g2_10 : Group true 2 [1118208] 8 ((alphabet true).drop 3) 4530738 :=
  closeGroup [c2_3,c2_5,c2_0,c2_5,c2_0,c2_0] (by decide +kernel)
private theorem g2_12 : Group true 2 [1118208,1114128] 7 ((alphabet true).drop 3) 3416610 :=
  closeGroup [c2_0,c2_22,c2_19,c2_20,c2_5,c2_0,c2_16,c2_0,c2_11,c2_10,c2_1,c2_0,c2_5,c2_0,c2_0,c2_0,c2_0,c2_0,c2_1,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_13 : Group true 2 [1118208,1114128,1114128] 6 ((alphabet true).drop 2) 2302482 :=
  closeGroup [c2_0,c2_7,c2_5,c2_5,c2_1,c2_1,c2_0,c2_8,c2_5,c2_5,c2_0,c2_1,c2_0,c2_0,c2_1,c2_1,c2_0,c2_0,c2_0,c2_1,c2_0,c2_0,c2_0,c2_1,c2_1,c2_0,c2_1,c2_0] (by decide +kernel)
private theorem g2_11 : Group true 2 [1118208,1114128] 7 ((alphabet true).drop 2) 3416610 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_12 g2_13
private theorem g2_9 : Group true 2 [1118208] 8 ((alphabet true).drop 2) 4530738 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_10 g2_11
private theorem g2_16 : Group true 2 [1118208,1118208] 7 ((alphabet true).drop 3) 3412530 :=
  closeGroup [c2_3,c2_6,c2_3,c2_1,c2_0,c2_1] (by decide +kernel)
private theorem g2_18 : Group true 2 [1118208,1118208,1114128] 6 ((alphabet true).drop 3) 2298402 :=
  closeGroup [c2_0,c2_7,c2_5,c2_5,c2_1,c2_0,c2_8,c2_1,c2_5,c2_5,c2_0,c2_1,c2_0,c2_0,c2_1,c2_0,c2_0,c2_1,c2_0,c2_1,c2_0,c2_0] (by decide +kernel)
private theorem g2_19 : Group true 2 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 1184274 :=
  closeGroup [c2_0,c2_0,c2_0,c2_0,c2_1,c2_2,c2_1,c2_1,c2_0,c2_0,c2_0,c2_0,c2_1,c2_0,c2_1,c2_0,c2_0,c2_2,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_17 : Group true 2 [1118208,1118208,1114128] 6 ((alphabet true).drop 2) 2298402 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_18 g2_19
private theorem g2_15 : Group true 2 [1118208,1118208] 7 ((alphabet true).drop 2) 3412530 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_16 g2_17
private theorem g2_20 : Group true 2 [1118208,1118208,1118208] 6 ((alphabet true).drop 1) 2294322 :=
  closeGroup [c2_1,c2_1,c2_0,c2_1,c2_1,c2_0,c2_1,c2_0,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_14 : Group true 2 [1118208,1118208] 7 ((alphabet true).drop 1) 3412530 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g2_15 g2_20
private theorem g2_8 : Group true 2 [1118208] 8 ((alphabet true).drop 1) 4530738 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g2_9 g2_14
private theorem g2_2 : Group true 2 [] 9 ((alphabet true).drop 1) 5648946 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g2_3 g2_8
private theorem g2_24 : Group true 2 [1118224] 8 ((alphabet true).drop 3) 4530722 :=
  closeGroup [c2_0,c2_3,c2_4,c2_6,c2_12,c2_0,c2_17,c2_0,c2_3,c2_4,c2_1,c2_0,c2_12,c2_0,c2_0,c2_0,c2_0,c2_0,c2_1,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_26 : Group true 2 [1118224,1114128] 7 ((alphabet true).drop 3) 3416594 :=
  closeGroup [c2_21,c2_2,c2_2,c2_4,c2_9,c2_0,c2_15,c2_4,c2_4,c2_1,c2_1,c2_0,c2_4,c2_9,c2_9,c2_0,c2_1,c2_0,c2_0,c2_1,c2_1,c2_0,c2_0,c2_0,c2_1,c2_0,c2_0] (by decide +kernel)
private theorem g2_27 : Group true 2 [1118224,1114128,1114128] 6 ((alphabet true).drop 2) 2302466 :=
  closeGroup [c2_1,c2_2,c2_1,c2_4,c2_2,c2_0,c2_1,c2_1,c2_0,c2_1,c2_0] (by decide +kernel)
private theorem g2_25 : Group true 2 [1118224,1114128] 7 ((alphabet true).drop 2) 3416594 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_26 g2_27
private theorem g2_23 : Group true 2 [1118224] 8 ((alphabet true).drop 2) 4530722 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_24 g2_25
private theorem g2_30 : Group true 2 [1118224,1118208] 7 ((alphabet true).drop 3) 3412514 :=
  closeGroup [c2_18,c2_2,c2_3,c2_2,c2_6,c2_0,c2_14,c2_3,c2_3,c2_1,c2_0,c2_3,c2_1,c2_6,c2_6,c2_0,c2_1,c2_0,c2_0,c2_1,c2_0,c2_0,c2_1,c2_0,c2_1,c2_0,c2_0] (by decide +kernel)
private theorem g2_33 : Group true 2 [1118224,1118208,1114128] 6 ((alphabet true).drop 4) 2298386 :=
  closeGroup [c2_1,c2_0,c2_0,c2_7,c2_2,c2_1,c2_2,c2_0,c2_8,c2_11,c2_2,c2_10,c2_2,c2_0,c2_13] (by decide +kernel)
private theorem g2_34 : Group true 2 [1118224,1118208,1114128,1114112] 5 ((alphabet true).drop 3) 1184274 :=
  closeGroup [c2_0,c2_0,c2_0,c2_0,c2_1,c2_7,c2_1,c2_1,c2_0,c2_0,c2_0,c2_0,c2_1,c2_0,c2_1,c2_0,c2_0,c2_13,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_32 : Group true 2 [1118224,1118208,1114128] 6 ((alphabet true).drop 3) 2298386 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g2_33 g2_34
private theorem g2_35 : Group true 2 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 1184258 :=
  closeGroup [c2_0,c2_0,c2_0,c2_2,c2_0,c2_1,c2_1,c2_0,c2_0,c2_2,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_31 : Group true 2 [1118224,1118208,1114128] 6 ((alphabet true).drop 2) 2298386 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_32 g2_35
private theorem g2_29 : Group true 2 [1118224,1118208] 7 ((alphabet true).drop 2) 3412514 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_30 g2_31
private theorem g2_36 : Group true 2 [1118224,1118208,1118208] 6 ((alphabet true).drop 1) 2294306 :=
  closeGroup [c2_1,c2_1,c2_2,c2_3,c2_2,c2_0,c2_1,c2_1,c2_0,c2_1,c2_0,c2_0,c2_0,c2_0,c2_0,c2_1,c2_1,c2_2,c2_0,c2_0,c2_2,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_28 : Group true 2 [1118224,1118208] 7 ((alphabet true).drop 1) 3412514 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g2_29 g2_36
private theorem g2_22 : Group true 2 [1118224] 8 ((alphabet true).drop 1) 4530722 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g2_23 g2_28
private theorem g2_41 : Group true 2 [1118224,1118224] 7 ((alphabet true).drop 4) 3412498 :=
  closeGroup [c2_1,c2_0,c2_3,c2_4,c2_6] (by decide +kernel)
private theorem g2_43 : Group true 2 [1118224,1118224,1114112] 6 ((alphabet true).drop 4) 2298386 :=
  closeGroup [c2_1,c2_0,c2_0,c2_7,c2_6,c2_1,c2_9,c2_0,c2_3,c2_3,c2_3,c2_4,c2_4,c2_0,c2_6] (by decide +kernel)
private theorem g2_44 : Group true 2 [1118224,1118224,1114112,1114112] 5 ((alphabet true).drop 3) 1184274 :=
  closeGroup [c2_0,c2_0,c2_0,c2_0,c2_1,c2_7,c2_1,c2_1,c2_0,c2_0,c2_0,c2_0,c2_1,c2_0,c2_1,c2_0,c2_0,c2_6,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_42 : Group true 2 [1118224,1118224,1114112] 6 ((alphabet true).drop 3) 2298386 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g2_43 g2_44
private theorem g2_40 : Group true 2 [1118224,1118224] 7 ((alphabet true).drop 3) 3412498 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g2_41 g2_42
private theorem g2_45 : Group true 2 [1118224,1118224,1114128] 6 ((alphabet true).drop 2) 2298370 :=
  closeGroup [c2_0,c2_1,c2_8,c2_2,c2_2,c2_0,c2_4,c2_0,c2_0,c2_0,c2_4,c2_0,c2_1,c2_1,c2_0,c2_0,c2_4,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_39 : Group true 2 [1118224,1118224] 7 ((alphabet true).drop 2) 3412498 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_40 g2_45
private theorem g2_48 : Group true 2 [1118224,1118224,1118208] 6 ((alphabet true).drop 3) 2294290 :=
  closeGroup [c2_0,c2_1,c2_2,c2_8,c2_2,c2_0,c2_3,c2_0,c2_0,c2_0,c2_0,c2_1,c2_1,c2_3,c2_0,c2_0,c2_3,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_49 : Group true 2 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 2) 1180162 :=
  closeGroup [c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_2,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_47 : Group true 2 [1118224,1118224,1118208] 6 ((alphabet true).drop 2) 2294290 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g2_48 g2_49
private theorem g2_50 : Group true 2 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 1) 1176082 :=
  closeGroup [] (by decide +kernel)
private theorem g2_46 : Group true 2 [1118224,1118224,1118208] 6 ((alphabet true).drop 1) 2294290 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g2_47 g2_50
private theorem g2_38 : Group true 2 [1118224,1118224] 7 ((alphabet true).drop 1) 3412498 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g2_39 g2_46
private theorem g2_51 : Group true 2 [1118224,1118224,1118224] 6 ((alphabet true).drop 0) 2294274 :=
  closeGroup [c2_0,c2_0,c2_0,c2_3,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_3,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_37 : Group true 2 [1118224,1118224] 7 ((alphabet true).drop 0) 3412498 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g2_38 g2_51
private theorem g2_21 : Group true 2 [1118224] 8 ((alphabet true).drop 0) 4530722 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g2_22 g2_37
private theorem g2_1 : Group true 2 [] 9 ((alphabet true).drop 0) 5648946 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g2_2 g2_21
private theorem pos2 : Group true 2 [] 9 (alphabet true) (columns (row true 2) (digit 2)) := by
  have h : columns (row true 2) (digit 2)=5648946 := by decide +kernel
  rw [h]; exact g2_1
end

section
/- Certificates for the triple class at physical label 3. -/
private def c3_0 : Palette := (5,[65536,69648,1048592,1052672,1114112,1114128,1118208,1118224])
private def c3_1 : Palette := (5,[65552,69632,1048576,1052688,1114112,1114128,1118208,1118224])
private def c3_2 : Palette := (5,[69648,1048577,1052688,1114112,1114128,1118208,1118224])
private def c3_3 : Palette := (5,[65552,69632,1048592,1052672,1114112,1114128,1118208,1118224])
private def c3_4 : Palette := (5,[4112,69648,1048576,1114112,1114128,1118208,1118224])
private def c3_5 : Palette := (5,[65536,65552,1052672,1052688,1114112,1114128,1118208,1118224])
private def c3_6 : Palette := (5,[69632,69648,1048576,1048592,1114112,1114128,1118208,1118224])
private def c3_7 : Palette := (5,[65536,69632,1052672,1052688,1114112,1114128,1118224])
private theorem g3_4 : Group true 3 [] 9 ((alphabet true).drop 3) 6701377 :=
  closeGroup [c3_2,c3_2] (by decide +kernel)
private theorem g3_5 : Group true 3 [1114128] 8 ((alphabet true).drop 2) 5587249 :=
  closeGroup [c3_0,c3_1,c3_0,c3_1,c3_0,c3_7,c3_1,c3_0,c3_0,c3_1,c3_0,c3_1,c3_0,c3_1,c3_0] (by decide +kernel)
private theorem g3_3 : Group true 3 [] 9 ((alphabet true).drop 2) 6701377 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_4 g3_5
private theorem g3_8 : Group true 3 [1118208] 8 ((alphabet true).drop 3) 5583169 :=
  closeGroup [c3_0,c3_1,c3_0,c3_1] (by decide +kernel)
private theorem g3_10 : Group true 3 [1118208,1114128] 7 ((alphabet true).drop 3) 4469041 :=
  closeGroup [c3_0,c3_2,c3_6,c3_5,c3_1,c3_2,c3_0,c3_0,c3_2,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0] (by decide +kernel)
private theorem g3_12 : Group true 3 [1118208,1114128,1114128] 6 ((alphabet true).drop 3) 3354913 :=
  closeGroup [c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_2,c3_1,c3_1,c3_1,c3_0,c3_0,c3_1,c3_1,c3_0,c3_1,c3_0] (by decide +kernel)
private theorem g3_13 : Group true 3 [1118208,1114128,1114128,1114128] 5 ((alphabet true).drop 2) 2240785 :=
  closeGroup [c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_1,c3_1,c3_0,c3_0,c3_1,c3_0] (by decide +kernel)
private theorem g3_11 : Group true 3 [1118208,1114128,1114128] 6 ((alphabet true).drop 2) 3354913 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_12 g3_13
private theorem g3_9 : Group true 3 [1118208,1114128] 7 ((alphabet true).drop 2) 4469041 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_10 g3_11
private theorem g3_7 : Group true 3 [1118208] 8 ((alphabet true).drop 2) 5583169 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_8 g3_9
private theorem g3_16 : Group true 3 [1118208,1118208] 7 ((alphabet true).drop 3) 4464961 :=
  closeGroup [c3_0,c3_2,c3_1,c3_0,c3_0,c3_1] (by decide +kernel)
private theorem g3_18 : Group true 3 [1118208,1118208,1114128] 6 ((alphabet true).drop 3) 3350833 :=
  closeGroup [c3_0,c3_0,c3_0,c3_1,c3_1,c3_0,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_2,c3_1,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_1,c3_0] (by decide +kernel)
private theorem g3_22 : Group true 3 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 5) 2236705 :=
  closeGroup [c3_0,c3_4,c3_0,c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_23 : Group true 3 [1118208,1118208,1114128,1114128,1052688] 4 ((alphabet true).drop 4) 1184017 :=
  closeGroup [c3_1,c3_0,c3_1,c3_2,c3_1,c3_1,c3_1,c3_0,c3_2,c3_1,c3_1,c3_0,c3_1,c3_1,c3_1] (by decide +kernel)
private theorem g3_21 : Group true 3 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 4) 2236705 :=
  fork (a:=1052688) (tail:=(alphabet true).drop 5) g3_22 g3_23
private theorem g3_24 : Group true 3 [1118208,1118208,1114128,1114128,1114112] 4 ((alphabet true).drop 3) 1122593 :=
  closeGroup [c3_0,c3_4,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_20 : Group true 3 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 3) 2236705 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_21 g3_24
private theorem g3_25 : Group true 3 [1118208,1118208,1114128,1114128,1114128] 4 ((alphabet true).drop 2) 1122577 :=
  closeGroup [c3_1,c3_0,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_0] (by decide +kernel)
private theorem g3_19 : Group true 3 [1118208,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 2236705 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_20 g3_25
private theorem g3_17 : Group true 3 [1118208,1118208,1114128] 6 ((alphabet true).drop 2) 3350833 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_18 g3_19
private theorem g3_15 : Group true 3 [1118208,1118208] 7 ((alphabet true).drop 2) 4464961 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_16 g3_17
private theorem g3_28 : Group true 3 [1118208,1118208,1118208] 6 ((alphabet true).drop 3) 3346753 :=
  closeGroup [c3_0,c3_1,c3_0,c3_1] (by decide +kernel)
private theorem g3_30 : Group true 3 [1118208,1118208,1118208,1114128] 5 ((alphabet true).drop 3) 2232625 :=
  closeGroup [c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_1,c3_0,c3_0,c3_1] (by decide +kernel)
private theorem g3_31 : Group true 3 [1118208,1118208,1118208,1114128,1114128] 4 ((alphabet true).drop 2) 1118497 :=
  closeGroup [c3_1,c3_0,c3_1,c3_2,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_29 : Group true 3 [1118208,1118208,1118208,1114128] 5 ((alphabet true).drop 2) 2232625 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_30 g3_31
private theorem g3_27 : Group true 3 [1118208,1118208,1118208] 6 ((alphabet true).drop 2) 3346753 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_28 g3_29
private theorem g3_32 : Group true 3 [1118208,1118208,1118208,1118208] 5 ((alphabet true).drop 1) 2228545 :=
  closeGroup [c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_26 : Group true 3 [1118208,1118208,1118208] 6 ((alphabet true).drop 1) 3346753 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_27 g3_32
private theorem g3_14 : Group true 3 [1118208,1118208] 7 ((alphabet true).drop 1) 4464961 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_15 g3_26
private theorem g3_6 : Group true 3 [1118208] 8 ((alphabet true).drop 1) 5583169 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_7 g3_14
private theorem g3_2 : Group true 3 [] 9 ((alphabet true).drop 1) 6701377 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_3 g3_6
private theorem g3_36 : Group true 3 [1118224] 8 ((alphabet true).drop 3) 5583153 :=
  closeGroup [c3_0,c3_2,c3_6,c3_5,c3_1,c3_2,c3_0,c3_0,c3_2,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0] (by decide +kernel)
private theorem g3_38 : Group true 3 [1118224,1114128] 7 ((alphabet true).drop 3) 4469025 :=
  closeGroup [c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_2,c3_1,c3_1,c3_1,c3_0,c3_0,c3_1,c3_1,c3_0,c3_1,c3_0] (by decide +kernel)
private theorem g3_39 : Group true 3 [1118224,1114128,1114128] 6 ((alphabet true).drop 2) 3354897 :=
  closeGroup [c3_6,c3_3,c3_3,c3_0,c3_1,c3_5,c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_1,c3_1,c3_0,c3_0,c3_1,c3_1,c3_3,c3_1,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_37 : Group true 3 [1118224,1114128] 7 ((alphabet true).drop 2) 4469025 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_38 g3_39
private theorem g3_35 : Group true 3 [1118224] 8 ((alphabet true).drop 2) 5583153 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_36 g3_37
private theorem g3_42 : Group true 3 [1118224,1118208] 7 ((alphabet true).drop 3) 4464945 :=
  closeGroup [c3_0,c3_0,c3_0,c3_1,c3_1,c3_0,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_2,c3_1,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_1,c3_0] (by decide +kernel)
private theorem g3_45 : Group true 3 [1118224,1118208,1114128] 6 ((alphabet true).drop 4) 3350817 :=
  closeGroup [c3_0,c3_6,c3_3,c3_0,c3_3,c3_0,c3_3,c3_1,c3_2,c3_1,c3_5,c3_1] (by decide +kernel)
private theorem g3_48 : Group true 3 [1118224,1118208,1114128,1114112] 5 ((alphabet true).drop 5) 2236705 :=
  closeGroup [c3_0,c3_4,c3_0,c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_49 : Group true 3 [1118224,1118208,1114128,1114112,1052688] 4 ((alphabet true).drop 4) 1184017 :=
  closeGroup [c3_1,c3_0,c3_1,c3_2,c3_1,c3_1,c3_1,c3_0,c3_2,c3_1,c3_1,c3_0,c3_1,c3_1,c3_1] (by decide +kernel)
private theorem g3_47 : Group true 3 [1118224,1118208,1114128,1114112] 5 ((alphabet true).drop 4) 2236705 :=
  fork (a:=1052688) (tail:=(alphabet true).drop 5) g3_48 g3_49
private theorem g3_50 : Group true 3 [1118224,1118208,1114128,1114112,1114112] 4 ((alphabet true).drop 3) 1122593 :=
  closeGroup [c3_0,c3_4,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_46 : Group true 3 [1118224,1118208,1114128,1114112] 5 ((alphabet true).drop 3) 2236705 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_47 g3_50
private theorem g3_44 : Group true 3 [1118224,1118208,1114128] 6 ((alphabet true).drop 3) 3350817 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_45 g3_46
private theorem g3_53 : Group true 3 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 4) 2236689 :=
  closeGroup [c3_0,c3_1,c3_0,c3_0,c3_1,c3_3,c3_1,c3_1,c3_0,c3_0,c3_0,c3_3,c3_1,c3_3,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_1,c3_1,c3_0,c3_0] (by decide +kernel)
private theorem g3_54 : Group true 3 [1118224,1118208,1114128,1114128,1114112] 4 ((alphabet true).drop 3) 1122577 :=
  closeGroup [c3_1,c3_0,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0] (by decide +kernel)
private theorem g3_52 : Group true 3 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 3) 2236689 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_53 g3_54
private theorem g3_55 : Group true 3 [1118224,1118208,1114128,1114128,1114128] 4 ((alphabet true).drop 2) 1122561 :=
  closeGroup [c3_1,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_51 : Group true 3 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 2236689 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_52 g3_55
private theorem g3_43 : Group true 3 [1118224,1118208,1114128] 6 ((alphabet true).drop 2) 3350817 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_44 g3_51
private theorem g3_41 : Group true 3 [1118224,1118208] 7 ((alphabet true).drop 2) 4464945 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_42 g3_43
private theorem g3_58 : Group true 3 [1118224,1118208,1118208] 6 ((alphabet true).drop 3) 3346737 :=
  closeGroup [c3_0,c3_3,c3_0,c3_3,c3_1,c3_1,c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_1,c3_0,c3_0,c3_1] (by decide +kernel)
private theorem g3_61 : Group true 3 [1118224,1118208,1118208,1114128] 5 ((alphabet true).drop 4) 2232609 :=
  closeGroup [c3_0,c3_1,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_3,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_1,c3_1,c3_0,c3_0] (by decide +kernel)
private theorem g3_62 : Group true 3 [1118224,1118208,1118208,1114128,1114112] 4 ((alphabet true).drop 3) 1118497 :=
  closeGroup [c3_1,c3_0,c3_1,c3_2,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0] (by decide +kernel)
private theorem g3_60 : Group true 3 [1118224,1118208,1118208,1114128] 5 ((alphabet true).drop 3) 2232609 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_61 g3_62
private theorem g3_63 : Group true 3 [1118224,1118208,1118208,1114128,1114128] 4 ((alphabet true).drop 2) 1118481 :=
  closeGroup [c3_0,c3_1,c3_1,c3_1,c3_0,c3_0,c3_0,c3_1,c3_2,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_59 : Group true 3 [1118224,1118208,1118208,1114128] 5 ((alphabet true).drop 2) 2232609 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_60 g3_63
private theorem g3_57 : Group true 3 [1118224,1118208,1118208] 6 ((alphabet true).drop 2) 3346737 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_58 g3_59
private theorem g3_64 : Group true 3 [1118224,1118208,1118208,1118208] 5 ((alphabet true).drop 1) 2228529 :=
  closeGroup [c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_56 : Group true 3 [1118224,1118208,1118208] 6 ((alphabet true).drop 1) 3346737 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_57 g3_64
private theorem g3_40 : Group true 3 [1118224,1118208] 7 ((alphabet true).drop 1) 4464945 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_41 g3_56
private theorem g3_34 : Group true 3 [1118224] 8 ((alphabet true).drop 1) 5583153 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_35 g3_40
private theorem g3_69 : Group true 3 [1118224,1118224] 7 ((alphabet true).drop 4) 4464929 :=
  closeGroup [] (by decide +kernel)
private theorem g3_71 : Group true 3 [1118224,1118224,1114112] 6 ((alphabet true).drop 4) 3350817 :=
  closeGroup [c3_0,c3_6,c3_3,c3_0,c3_3,c3_0,c3_3,c3_1,c3_2,c3_1,c3_5,c3_1] (by decide +kernel)
private theorem g3_74 : Group true 3 [1118224,1118224,1114112,1114112] 5 ((alphabet true).drop 5) 2236705 :=
  closeGroup [c3_0,c3_4,c3_0,c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_3,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_75 : Group true 3 [1118224,1118224,1114112,1114112,1052688] 4 ((alphabet true).drop 4) 1184017 :=
  closeGroup [c3_1,c3_0,c3_1,c3_2,c3_1,c3_1,c3_1,c3_0,c3_2,c3_1,c3_1,c3_0,c3_1,c3_1,c3_1] (by decide +kernel)
private theorem g3_73 : Group true 3 [1118224,1118224,1114112,1114112] 5 ((alphabet true).drop 4) 2236705 :=
  fork (a:=1052688) (tail:=(alphabet true).drop 5) g3_74 g3_75
private theorem g3_76 : Group true 3 [1118224,1118224,1114112,1114112,1114112] 4 ((alphabet true).drop 3) 1122593 :=
  closeGroup [c3_0,c3_4,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_72 : Group true 3 [1118224,1118224,1114112,1114112] 5 ((alphabet true).drop 3) 2236705 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_73 g3_76
private theorem g3_70 : Group true 3 [1118224,1118224,1114112] 6 ((alphabet true).drop 3) 3350817 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_71 g3_72
private theorem g3_68 : Group true 3 [1118224,1118224] 7 ((alphabet true).drop 3) 4464929 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_69 g3_70
private theorem g3_79 : Group true 3 [1118224,1118224,1114128] 6 ((alphabet true).drop 4) 3350801 :=
  closeGroup [c3_4,c3_1,c3_1,c3_0,c3_0,c3_0,c3_1,c3_5] (by decide +kernel)
private theorem g3_81 : Group true 3 [1118224,1118224,1114128,1114112] 5 ((alphabet true).drop 4) 2236689 :=
  closeGroup [c3_0,c3_1,c3_0,c3_0,c3_1,c3_3,c3_1,c3_1,c3_0,c3_0,c3_0,c3_3,c3_1,c3_3,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_1,c3_1,c3_0,c3_0] (by decide +kernel)
private theorem g3_82 : Group true 3 [1118224,1118224,1114128,1114112,1114112] 4 ((alphabet true).drop 3) 1122577 :=
  closeGroup [c3_1,c3_0,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0] (by decide +kernel)
private theorem g3_80 : Group true 3 [1118224,1118224,1114128,1114112] 5 ((alphabet true).drop 3) 2236689 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_81 g3_82
private theorem g3_78 : Group true 3 [1118224,1118224,1114128] 6 ((alphabet true).drop 3) 3350801 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_79 g3_80
private theorem g3_83 : Group true 3 [1118224,1118224,1114128,1114128] 5 ((alphabet true).drop 2) 2236673 :=
  closeGroup [c3_1,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_3,c3_0,c3_0,c3_1,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_77 : Group true 3 [1118224,1118224,1114128] 6 ((alphabet true).drop 2) 3350801 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_78 g3_83
private theorem g3_67 : Group true 3 [1118224,1118224] 7 ((alphabet true).drop 2) 4464929 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_68 g3_77
private theorem g3_87 : Group true 3 [1118224,1118224,1118208] 6 ((alphabet true).drop 4) 3346721 :=
  closeGroup [c3_4,c3_1,c3_0,c3_0,c3_1,c3_0,c3_1,c3_5] (by decide +kernel)
private theorem g3_89 : Group true 3 [1118224,1118224,1118208,1114112] 5 ((alphabet true).drop 4) 2232609 :=
  closeGroup [c3_0,c3_1,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_3,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_1,c3_1,c3_0,c3_0] (by decide +kernel)
private theorem g3_90 : Group true 3 [1118224,1118224,1118208,1114112,1114112] 4 ((alphabet true).drop 3) 1118497 :=
  closeGroup [c3_1,c3_0,c3_1,c3_2,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_0] (by decide +kernel)
private theorem g3_88 : Group true 3 [1118224,1118224,1118208,1114112] 5 ((alphabet true).drop 3) 2232609 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_89 g3_90
private theorem g3_86 : Group true 3 [1118224,1118224,1118208] 6 ((alphabet true).drop 3) 3346721 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_87 g3_88
private theorem g3_93 : Group true 3 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 4) 2232593 :=
  closeGroup [c3_1,c3_0,c3_0,c3_4,c3_1,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_1] (by decide +kernel)
private theorem g3_94 : Group true 3 [1118224,1118224,1118208,1114128,1114112] 4 ((alphabet true).drop 3) 1118481 :=
  closeGroup [c3_0,c3_1,c3_1,c3_1,c3_0,c3_0,c3_0,c3_1,c3_2,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_92 : Group true 3 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 3) 2232593 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_93 g3_94
private theorem g3_95 : Group true 3 [1118224,1118224,1118208,1114128,1114128] 4 ((alphabet true).drop 2) 1118465 :=
  closeGroup [c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_91 : Group true 3 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 2) 2232593 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_92 g3_95
private theorem g3_85 : Group true 3 [1118224,1118224,1118208] 6 ((alphabet true).drop 2) 3346721 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_86 g3_91
private theorem g3_98 : Group true 3 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 3) 2228513 :=
  closeGroup [c3_1,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_99 : Group true 3 [1118224,1118224,1118208,1118208,1114128] 4 ((alphabet true).drop 2) 1114385 :=
  closeGroup [c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_97 : Group true 3 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 2) 2228513 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_98 g3_99
private theorem g3_100 : Group true 3 [1118224,1118224,1118208,1118208,1118208] 4 ((alphabet true).drop 1) 1110305 :=
  closeGroup [] (by decide +kernel)
private theorem g3_96 : Group true 3 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 1) 2228513 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_97 g3_100
private theorem g3_84 : Group true 3 [1118224,1118224,1118208] 6 ((alphabet true).drop 1) 3346721 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_85 g3_96
private theorem g3_66 : Group true 3 [1118224,1118224] 7 ((alphabet true).drop 1) 4464929 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_67 g3_84
private theorem g3_105 : Group true 3 [1118224,1118224,1118224] 6 ((alphabet true).drop 4) 3346705 :=
  closeGroup [c3_1,c3_0,c3_3,c3_3,c3_0,c3_1] (by decide +kernel)
private theorem g3_107 : Group true 3 [1118224,1118224,1118224,1114112] 5 ((alphabet true).drop 4) 2232593 :=
  closeGroup [c3_1,c3_0,c3_0,c3_4,c3_1,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_1] (by decide +kernel)
private theorem g3_108 : Group true 3 [1118224,1118224,1118224,1114112,1114112] 4 ((alphabet true).drop 3) 1118481 :=
  closeGroup [c3_0,c3_1,c3_1,c3_1,c3_0,c3_0,c3_0,c3_1,c3_2,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_106 : Group true 3 [1118224,1118224,1118224,1114112] 5 ((alphabet true).drop 3) 2232593 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_107 g3_108
private theorem g3_104 : Group true 3 [1118224,1118224,1118224] 6 ((alphabet true).drop 3) 3346705 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g3_105 g3_106
private theorem g3_109 : Group true 3 [1118224,1118224,1118224,1114128] 5 ((alphabet true).drop 2) 2232577 :=
  closeGroup [c3_0,c3_1,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_103 : Group true 3 [1118224,1118224,1118224] 6 ((alphabet true).drop 2) 3346705 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g3_104 g3_109
private theorem g3_110 : Group true 3 [1118224,1118224,1118224,1118208] 5 ((alphabet true).drop 1) 2228497 :=
  closeGroup [c3_0,c3_1,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_102 : Group true 3 [1118224,1118224,1118224] 6 ((alphabet true).drop 1) 3346705 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g3_103 g3_110
private theorem g3_111 : Group true 3 [1118224,1118224,1118224,1118224] 5 ((alphabet true).drop 0) 2228481 :=
  closeGroup [c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_101 : Group true 3 [1118224,1118224,1118224] 6 ((alphabet true).drop 0) 3346705 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g3_102 g3_111
private theorem g3_65 : Group true 3 [1118224,1118224] 7 ((alphabet true).drop 0) 4464929 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g3_66 g3_101
private theorem g3_33 : Group true 3 [1118224] 8 ((alphabet true).drop 0) 5583153 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g3_34 g3_65
private theorem g3_1 : Group true 3 [] 9 ((alphabet true).drop 0) 6701377 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g3_2 g3_33
private theorem pos3 : Group true 3 [] 9 (alphabet true) (columns (row true 3) (digit 3)) := by
  have h : columns (row true 3) (digit 3)=6701377 := by decide +kernel
  rw [h]; exact g3_1
end

section
/- Certificates for the triple class at physical label 4. -/
private def c4_0 : Palette := (5,[65552,1052672,1052688,1114112,1114128,1118208,1118224])
private def c4_1 : Palette := (5,[69648,1048577,1048592,1052672,1114128,1118208,1118224])
private def c4_2 : Palette := (5,[69648,1048577,1048592,1052688,1114112,1118208,1118224])
private def c4_3 : Palette := (5,[69648,1048576,1048577,1052688,1114128,1118208,1118224])
private def c4_4 : Palette := (5,[69632,1048592,1052688,1114112,1114128,1118208,1118224])
private def c4_5 : Palette := (5,[69648,1048577,1052672,1052688,1114112,1114128,1118224])
private def c4_6 : Palette := (5,[4112,1048577,1052688,1114112,1114128,1118208,1118224])
private def c4_7 : Palette := (5,[65552,1048576,1048577,1052672,1118224])
private def c4_8 : Palette := (5,[69632,1048576,1048577,1048592,1118224])
private def c4_9 : Palette := (5,[69648,1048577,1048592,1052688,1114128,1118208])
private def c4_10 : Palette := (5,[69648,1048577,1052672,1052688,1114128,1118208])
private theorem g4_4 : Group true 4 [] 9 ((alphabet true).drop 3) 6701633 :=
  closeGroup [] (by decide +kernel)
private theorem g4_5 : Group true 4 [1114128] 8 ((alphabet true).drop 2) 5587505 :=
  closeGroup [] (by decide +kernel)
private theorem g4_3 : Group true 4 [] 9 ((alphabet true).drop 2) 6701633 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g4_4 g4_5
private theorem g4_7 : Group true 4 [1118208] 8 ((alphabet true).drop 2) 5583425 :=
  closeGroup [c4_3,c4_0,c4_10,c4_3,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_9 : Group true 4 [1118208,1118208] 7 ((alphabet true).drop 2) 4465217 :=
  closeGroup [c4_9,c4_0,c4_2,c4_0,c4_1,c4_3,c4_3,c4_1,c4_4,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_10 : Group true 4 [1118208,1118208,1118208] 6 ((alphabet true).drop 1) 3347009 :=
  closeGroup [c4_1,c4_0,c4_1,c4_1,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_8 : Group true 4 [1118208,1118208] 7 ((alphabet true).drop 1) 4465217 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g4_9 g4_10
private theorem g4_6 : Group true 4 [1118208] 8 ((alphabet true).drop 1) 5583425 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g4_7 g4_8
private theorem g4_2 : Group true 4 [] 9 ((alphabet true).drop 1) 6701633 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g4_3 g4_6
private theorem g4_13 : Group true 4 [1118224] 8 ((alphabet true).drop 2) 5583409 :=
  closeGroup [c4_2,c4_0,c4_5,c4_4,c4_0,c4_0,c4_1,c4_5,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_16 : Group true 4 [1118224,1118208] 7 ((alphabet true).drop 3) 4465201 :=
  closeGroup [c4_2,c4_0,c4_2,c4_0] (by decide +kernel)
private theorem g4_18 : Group true 4 [1118224,1118208,1114128] 6 ((alphabet true).drop 3) 3351073 :=
  closeGroup [c4_1,c4_3,c4_4,c4_0,c4_0,c4_1,c4_3,c4_6,c4_2,c4_4,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_19 : Group true 4 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 2236945 :=
  closeGroup [c4_1,c4_1,c4_1,c4_1,c4_0,c4_0,c4_3,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_17 : Group true 4 [1118224,1118208,1114128] 6 ((alphabet true).drop 2) 3351073 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g4_18 g4_19
private theorem g4_15 : Group true 4 [1118224,1118208] 7 ((alphabet true).drop 2) 4465201 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g4_16 g4_17
private theorem g4_22 : Group true 4 [1118224,1118208,1118208] 6 ((alphabet true).drop 3) 3346993 :=
  closeGroup [c4_1,c4_2,c4_1,c4_0] (by decide +kernel)
private theorem g4_23 : Group true 4 [1118224,1118208,1118208,1114128] 5 ((alphabet true).drop 2) 2232865 :=
  closeGroup [c4_1,c4_1,c4_1,c4_1,c4_0,c4_0,c4_0,c4_3,c4_0,c4_4,c4_4,c4_1,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_21 : Group true 4 [1118224,1118208,1118208] 6 ((alphabet true).drop 2) 3346993 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g4_22 g4_23
private theorem g4_24 : Group true 4 [1118224,1118208,1118208,1118208] 5 ((alphabet true).drop 1) 2228785 :=
  closeGroup [c4_1,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_20 : Group true 4 [1118224,1118208,1118208] 6 ((alphabet true).drop 1) 3346993 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g4_21 g4_24
private theorem g4_14 : Group true 4 [1118224,1118208] 7 ((alphabet true).drop 1) 4465201 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g4_15 g4_20
private theorem g4_12 : Group true 4 [1118224] 8 ((alphabet true).drop 1) 5583409 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g4_13 g4_14
private theorem g4_28 : Group true 4 [1118224,1118224] 7 ((alphabet true).drop 3) 4465185 :=
  closeGroup [c4_1,c4_2,c4_2,c4_0,c4_0,c4_2,c4_2,c4_2,c4_2,c4_2,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_29 : Group true 4 [1118224,1118224,1114128] 6 ((alphabet true).drop 2) 3351057 :=
  closeGroup [c4_1,c4_1,c4_0,c4_3,c4_0,c4_1,c4_5,c4_1,c4_4,c4_0,c4_0,c4_5,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_1,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_27 : Group true 4 [1118224,1118224] 7 ((alphabet true).drop 2) 4465185 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g4_28 g4_29
private theorem g4_32 : Group true 4 [1118224,1118224,1118208] 6 ((alphabet true).drop 3) 3346977 :=
  closeGroup [c4_1,c4_1,c4_1,c4_0,c4_2,c4_1,c4_2,c4_1,c4_2,c4_0,c4_0,c4_0,c4_2,c4_0,c4_2,c4_2,c4_1,c4_0,c4_0] (by decide +kernel)
private theorem g4_34 : Group true 4 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 3) 2232849 :=
  closeGroup [c4_1,c4_3,c4_1,c4_1,c4_1,c4_1,c4_0,c4_0,c4_1,c4_0,c4_1,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_35 : Group true 4 [1118224,1118224,1118208,1114128,1114128] 4 ((alphabet true).drop 2) 1118721 :=
  closeGroup [c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_33 : Group true 4 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 2) 2232849 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g4_34 g4_35
private theorem g4_31 : Group true 4 [1118224,1118224,1118208] 6 ((alphabet true).drop 2) 3346977 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g4_32 g4_33
private theorem g4_36 : Group true 4 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 1) 2228769 :=
  closeGroup [c4_0,c4_0,c4_1,c4_1,c4_1,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_30 : Group true 4 [1118224,1118224,1118208] 6 ((alphabet true).drop 1) 3346977 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g4_31 g4_36
private theorem g4_26 : Group true 4 [1118224,1118224] 7 ((alphabet true).drop 1) 4465185 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g4_27 g4_30
private theorem g4_41 : Group true 4 [1118224,1118224,1118224] 6 ((alphabet true).drop 4) 3346961 :=
  closeGroup [c4_3,c4_8,c4_7,c4_1,c4_3] (by decide +kernel)
private theorem g4_42 : Group true 4 [1118224,1118224,1118224,1114112] 5 ((alphabet true).drop 3) 2232849 :=
  closeGroup [c4_2,c4_6,c4_2,c4_2,c4_2,c4_2,c4_0,c4_0,c4_5,c4_0,c4_1,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_40 : Group true 4 [1118224,1118224,1118224] 6 ((alphabet true).drop 3) 3346961 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g4_41 g4_42
private theorem g4_43 : Group true 4 [1118224,1118224,1118224,1114128] 5 ((alphabet true).drop 2) 2232833 :=
  closeGroup [c4_3,c4_3,c4_3,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_39 : Group true 4 [1118224,1118224,1118224] 6 ((alphabet true).drop 2) 3346961 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g4_40 g4_43
private theorem g4_44 : Group true 4 [1118224,1118224,1118224,1118208] 5 ((alphabet true).drop 1) 2228753 :=
  closeGroup [c4_0,c4_0,c4_3,c4_1,c4_1,c4_1,c4_1,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_38 : Group true 4 [1118224,1118224,1118224] 6 ((alphabet true).drop 1) 3346961 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g4_39 g4_44
private theorem g4_45 : Group true 4 [1118224,1118224,1118224,1118224] 5 ((alphabet true).drop 0) 2228737 :=
  closeGroup [c4_3,c4_3,c4_1,c4_3,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0] (by decide +kernel)
private theorem g4_37 : Group true 4 [1118224,1118224,1118224] 6 ((alphabet true).drop 0) 3346961 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g4_38 g4_45
private theorem g4_25 : Group true 4 [1118224,1118224] 7 ((alphabet true).drop 0) 4465185 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g4_26 g4_37
private theorem g4_11 : Group true 4 [1118224] 8 ((alphabet true).drop 0) 5583409 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g4_12 g4_25
private theorem g4_1 : Group true 4 [] 9 ((alphabet true).drop 0) 6701633 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g4_2 g4_11
private theorem pos4 : Group true 4 [] 9 (alphabet true) (columns (row true 4) (digit 4)) := by
  have h : columns (row true 4) (digit 4)=6701633 := by decide +kernel
  rw [h]; exact g4_1
end

section
/- Certificates for the triple class at physical label 5. -/
private def c5_0 : Palette := (5,[69648,1048577,1052688,1114112,1114128,1118208,1118224])
private def c5_1 : Palette := (5,[65552,69632,1048592,1114128,1118208,1118224])
private def c5_2 : Palette := (5,[65552,65792,69648,1052672,1114128,1118208,1118224])
private def c5_3 : Palette := (5,[65792,69632,69648,1048592,1114128,1118208,1118224])
private def c5_4 : Palette := (5,[69648,1048577,1052672,1114112,1114128,1118224])
private def c5_5 : Palette := (5,[65792,69632,69648,1052688,1114112,1114128,1118224])
private def c5_6 : Palette := (5,[4112,65552,65792,1114112,1118208,1118224])
private def c5_7 : Palette := (5,[65536,69648,1048576,1114112,1118224])
private theorem g5_4 : Group true 5 [] 9 ((alphabet true).drop 3) 6701378 :=
  closeGroup [] (by decide +kernel)
private theorem g5_5 : Group true 5 [1114128] 8 ((alphabet true).drop 2) 5587250 :=
  closeGroup [] (by decide +kernel)
private theorem g5_3 : Group true 5 [] 9 ((alphabet true).drop 2) 6701378 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g5_4 g5_5
private theorem g5_7 : Group true 5 [1118208] 8 ((alphabet true).drop 2) 5583170 :=
  closeGroup [c5_0,c5_0,c5_2,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_9 : Group true 5 [1118208,1118208] 7 ((alphabet true).drop 2) 4464962 :=
  closeGroup [c5_2,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_2,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_10 : Group true 5 [1118208,1118208,1118208] 6 ((alphabet true).drop 1) 3346754 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_8 : Group true 5 [1118208,1118208] 7 ((alphabet true).drop 1) 4464962 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g5_9 g5_10
private theorem g5_6 : Group true 5 [1118208] 8 ((alphabet true).drop 1) 5583170 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g5_7 g5_8
private theorem g5_2 : Group true 5 [] 9 ((alphabet true).drop 1) 6701378 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g5_3 g5_6
private theorem g5_13 : Group true 5 [1118224] 8 ((alphabet true).drop 2) 5583154 :=
  closeGroup [c5_0,c5_0,c5_2,c5_0,c5_0,c5_0,c5_3,c5_0,c5_0,c5_0,c5_1] (by decide +kernel)
private theorem g5_16 : Group true 5 [1118224,1118208] 7 ((alphabet true).drop 3) 4464946 :=
  closeGroup [c5_3,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_18 : Group true 5 [1118224,1118208,1114128] 6 ((alphabet true).drop 3) 3350818 :=
  closeGroup [c5_0,c5_3,c5_2,c5_0,c5_0,c5_0,c5_0,c5_0,c5_3,c5_2,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_19 : Group true 5 [1118224,1118208,1114128,1114128] 5 ((alphabet true).drop 2) 2236690 :=
  closeGroup [c5_0,c5_3,c5_0,c5_0,c5_1,c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_17 : Group true 5 [1118224,1118208,1114128] 6 ((alphabet true).drop 2) 3350818 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g5_18 g5_19
private theorem g5_15 : Group true 5 [1118224,1118208] 7 ((alphabet true).drop 2) 4464946 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g5_16 g5_17
private theorem g5_22 : Group true 5 [1118224,1118208,1118208] 6 ((alphabet true).drop 3) 3346738 :=
  closeGroup [c5_2,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_23 : Group true 5 [1118224,1118208,1118208,1114128] 5 ((alphabet true).drop 2) 2232610 :=
  closeGroup [c5_0,c5_2,c5_0,c5_0,c5_1,c5_0,c5_0,c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_21 : Group true 5 [1118224,1118208,1118208] 6 ((alphabet true).drop 2) 3346738 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g5_22 g5_23
private theorem g5_24 : Group true 5 [1118224,1118208,1118208,1118208] 5 ((alphabet true).drop 1) 2228530 :=
  closeGroup [c5_1,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_20 : Group true 5 [1118224,1118208,1118208] 6 ((alphabet true).drop 1) 3346738 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g5_21 g5_24
private theorem g5_14 : Group true 5 [1118224,1118208] 7 ((alphabet true).drop 1) 4464946 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g5_15 g5_20
private theorem g5_12 : Group true 5 [1118224] 8 ((alphabet true).drop 1) 5583154 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g5_13 g5_14
private theorem g5_28 : Group true 5 [1118224,1118224] 7 ((alphabet true).drop 3) 4464930 :=
  closeGroup [c5_0,c5_5,c5_4,c5_0,c5_0,c5_0,c5_0,c5_0,c5_5,c5_4,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_29 : Group true 5 [1118224,1118224,1114128] 6 ((alphabet true).drop 2) 3350802 :=
  closeGroup [c5_3,c5_1,c5_4,c5_2,c5_0,c5_0,c5_5,c5_0,c5_0,c5_1,c5_4,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_0,c5_0,c5_1,c5_1,c5_0,c5_0] (by decide +kernel)
private theorem g5_27 : Group true 5 [1118224,1118224] 7 ((alphabet true).drop 2) 4464930 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g5_28 g5_29
private theorem g5_32 : Group true 5 [1118224,1118224,1118208] 6 ((alphabet true).drop 3) 3346722 :=
  closeGroup [c5_2,c5_1,c5_3,c5_2,c5_0,c5_0,c5_6,c5_0,c5_0,c5_1,c5_0,c5_0,c5_2,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_34 : Group true 5 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 3) 2232594 :=
  closeGroup [c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_1,c5_1,c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_35 : Group true 5 [1118224,1118224,1118208,1114128,1114128] 4 ((alphabet true).drop 2) 1118466 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_33 : Group true 5 [1118224,1118224,1118208,1114128] 5 ((alphabet true).drop 2) 2232594 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g5_34 g5_35
private theorem g5_31 : Group true 5 [1118224,1118224,1118208] 6 ((alphabet true).drop 2) 3346722 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g5_32 g5_33
private theorem g5_36 : Group true 5 [1118224,1118224,1118208,1118208] 5 ((alphabet true).drop 1) 2228514 :=
  closeGroup [c5_1,c5_0,c5_0,c5_1,c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_30 : Group true 5 [1118224,1118224,1118208] 6 ((alphabet true).drop 1) 3346722 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g5_31 g5_36
private theorem g5_26 : Group true 5 [1118224,1118224] 7 ((alphabet true).drop 1) 4464930 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g5_27 g5_30
private theorem g5_41 : Group true 5 [1118224,1118224,1118224] 6 ((alphabet true).drop 4) 3346706 :=
  closeGroup [c5_1,c5_7,c5_3,c5_2,c5_0] (by decide +kernel)
private theorem g5_42 : Group true 5 [1118224,1118224,1118224,1114112] 5 ((alphabet true).drop 3) 2232594 :=
  closeGroup [c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_1,c5_2,c5_2,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_40 : Group true 5 [1118224,1118224,1118224] 6 ((alphabet true).drop 3) 3346706 :=
  fork (a:=1114112) (tail:=(alphabet true).drop 4) g5_41 g5_42
private theorem g5_43 : Group true 5 [1118224,1118224,1118224,1114128] 5 ((alphabet true).drop 2) 2232578 :=
  closeGroup [c5_1,c5_1,c5_0,c5_0,c5_0,c5_2,c5_2,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_39 : Group true 5 [1118224,1118224,1118224] 6 ((alphabet true).drop 2) 3346706 :=
  fork (a:=1114128) (tail:=(alphabet true).drop 3) g5_40 g5_43
private theorem g5_44 : Group true 5 [1118224,1118224,1118224,1118208] 5 ((alphabet true).drop 1) 2228498 :=
  closeGroup [c5_1,c5_1,c5_0,c5_0,c5_0,c5_1,c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_38 : Group true 5 [1118224,1118224,1118224] 6 ((alphabet true).drop 1) 3346706 :=
  fork (a:=1118208) (tail:=(alphabet true).drop 2) g5_39 g5_44
private theorem g5_45 : Group true 5 [1118224,1118224,1118224,1118224] 5 ((alphabet true).drop 0) 2228482 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0] (by decide +kernel)
private theorem g5_37 : Group true 5 [1118224,1118224,1118224] 6 ((alphabet true).drop 0) 3346706 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g5_38 g5_45
private theorem g5_25 : Group true 5 [1118224,1118224] 7 ((alphabet true).drop 0) 4464930 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g5_26 g5_37
private theorem g5_11 : Group true 5 [1118224] 8 ((alphabet true).drop 0) 5583154 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g5_12 g5_25
private theorem g5_1 : Group true 5 [] 9 ((alphabet true).drop 0) 6701378 :=
  fork (a:=1118224) (tail:=(alphabet true).drop 1) g5_2 g5_11
private theorem pos5 : Group true 5 [] 9 (alphabet true) (columns (row true 5) (digit 5)) := by
  have h : columns (row true 5) (digit 5)=6701378 := by decide +kernel
  rw [h]; exact g5_1
end

theorem certificate (b : Label) : Group true b [] 9 (alphabet true) (columns (row true b) (digit b)) := by
  fin_cases b
  · exact pos0
  · exact pos1
  · exact pos2
  · exact pos3
  · exact pos4
  · exact pos5

#print axioms certificate
end Erdos23AdjacentNine.OppositeLeavesTable15
