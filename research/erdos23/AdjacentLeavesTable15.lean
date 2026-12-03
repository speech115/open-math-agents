import SeparateLeaves15
namespace Erdos23AdjacentNine.AdjacentLeavesTable15
open SixTraceLabels15 SixTraceBound15 SeparateLeaves15
open PentagonTraceCodes15 (digit Palette)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

section
/- Certificates for the triple class at physical label 0. -/
private def c0_0 : Palette := (26,[256,1048577,1048832,1048833,1114368])
private def c0_1 : Palette := (26,[257,1048576,1048832,1048833,1114368])
private def c0_2 : Palette := (5,[69648,1048576,1052672,1114112,1114368,1118208])
private def c0_3 : Palette := (26,[257,1048577,1048832,1052672,1114368])
private def c0_4 : Palette := (26,[1,1048832,1048833,1052672,1114368])
private def c0_5 : Palette := (10,[65792,1048577,1048833,1114112,1114368,1118208])
private def c0_6 : Palette := (5,[4112,1048576,1114112,1114368,1118208])
private def c0_7 : Palette := (3,[65792,1048832,1048833,1114368,1118208])
private def c0_8 : Palette := (3,[65792,1048833,1052672,1114368,1118208])
private def c0_9 : Palette := (5,[65552,1048576,1052672,1114368,1118208])
private def c0_10 : Palette := (26,[256,1048577,1048833,1052672,1114368])
private def c0_11 : Palette := (10,[257,1048833,1114112,1114368,1118208])
private def c0_12 : Palette := (26,[1,256,1048577,1048832,1114368])
private theorem g0_3 : Group false 0 [] 9 ((alphabet false).drop 2) 6632466 :=
  closeGroup [c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_5 : Group false 0 [1114368] 8 ((alphabet false).drop 2) 5518098 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_1] (by decide +kernel)
private theorem g0_8 : Group false 0 [1114368,1114368] 7 ((alphabet false).drop 3) 4403730 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_9 : Group false 0 [1114368,1114368,1114112] 6 ((alphabet false).drop 2) 3289618 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_2,c0_1,c0_1,c0_2,c0_0,c0_0,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem g0_7 : Group false 0 [1114368,1114368] 7 ((alphabet false).drop 2) 4403730 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g0_8 g0_9
private theorem g0_11 : Group false 0 [1114368,1114368,1114368] 6 ((alphabet false).drop 2) 3289362 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_3,c0_2,c0_2,c0_4,c0_2,c0_0,c0_0,c0_3,c0_2,c0_4,c0_2,c0_2] (by decide +kernel)
private theorem g0_12 : Group false 0 [1114368,1114368,1114368,1114368] 5 ((alphabet false).drop 1) 2174994 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_2] (by decide +kernel)
private theorem g0_10 : Group false 0 [1114368,1114368,1114368] 6 ((alphabet false).drop 1) 3289362 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_11 g0_12
private theorem g0_6 : Group false 0 [1114368,1114368] 7 ((alphabet false).drop 1) 4403730 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_7 g0_10
private theorem g0_4 : Group false 0 [1114368] 8 ((alphabet false).drop 1) 5518098 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_5 g0_6
private theorem g0_2 : Group false 0 [] 9 ((alphabet false).drop 1) 6632466 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_3 g0_4
private theorem g0_15 : Group false 0 [1118208] 8 ((alphabet false).drop 2) 5514258 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_4,c0_0,c0_0,c0_0,c0_0,c0_1,c0_4,c0_0] (by decide +kernel)
private theorem g0_18 : Group false 0 [1118208,1114368] 7 ((alphabet false).drop 3) 4399890 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_10,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_10,c0_0] (by decide +kernel)
private theorem g0_20 : Group false 0 [1118208,1114368,1114112] 6 ((alphabet false).drop 3) 3285778 :=
  closeGroup [c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_2,c0_1,c0_5,c0_0,c0_1,c0_1,c0_2,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1] (by decide +kernel)
private theorem g0_21 : Group false 0 [1118208,1114368,1114112,1114112] 5 ((alphabet false).drop 2) 2171666 :=
  closeGroup [c0_1,c0_1,c0_0,c0_0,c0_0,c0_1,c0_1,c0_2] (by decide +kernel)
private theorem g0_19 : Group false 0 [1118208,1114368,1114112] 6 ((alphabet false).drop 2) 3285778 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g0_20 g0_21
private theorem g0_17 : Group false 0 [1118208,1114368] 7 ((alphabet false).drop 2) 4399890 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g0_18 g0_19
private theorem g0_25 : Group false 0 [1118208,1114368,1114368] 6 ((alphabet false).drop 4) 3285522 :=
  closeGroup [c0_1,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_26 : Group false 0 [1118208,1114368,1114368,1052672] 5 ((alphabet false).drop 3) 2232850 :=
  closeGroup [c0_2,c0_0,c0_0,c0_1,c0_1,c0_3,c0_1,c0_1,c0_2,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_3,c0_1,c0_4] (by decide +kernel)
private theorem g0_24 : Group false 0 [1118208,1114368,1114368] 6 ((alphabet false).drop 3) 3285522 :=
  fork (a:=1052672) (tail:=(alphabet false).drop 4) g0_25 g0_26
private theorem g0_27 : Group false 0 [1118208,1114368,1114368,1114112] 5 ((alphabet false).drop 2) 2171410 :=
  closeGroup [c0_1,c0_1,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_3,c0_2,c0_2,c0_1,c0_1,c0_5,c0_1,c0_2,c0_1,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem g0_23 : Group false 0 [1118208,1114368,1114368] 6 ((alphabet false).drop 2) 3285522 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g0_24 g0_27
private theorem g0_29 : Group false 0 [1118208,1114368,1114368,1114368] 5 ((alphabet false).drop 2) 2171154 :=
  closeGroup [c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_2,c0_3,c0_3,c0_5,c0_3,c0_2,c0_2,c0_2,c0_4,c0_4,c0_4,c0_2,c0_2,c0_3,c0_4,c0_2] (by decide +kernel)
private theorem g0_30 : Group false 0 [1118208,1114368,1114368,1114368,1114368] 4 ((alphabet false).drop 1) 1056786 :=
  closeGroup [c0_0,c0_8] (by decide +kernel)
private theorem g0_28 : Group false 0 [1118208,1114368,1114368,1114368] 5 ((alphabet false).drop 1) 2171154 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_29 g0_30
private theorem g0_22 : Group false 0 [1118208,1114368,1114368] 6 ((alphabet false).drop 1) 3285522 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_23 g0_28
private theorem g0_16 : Group false 0 [1118208,1114368] 7 ((alphabet false).drop 1) 4399890 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_17 g0_22
private theorem g0_14 : Group false 0 [1118208] 8 ((alphabet false).drop 1) 5514258 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_15 g0_16
private theorem g0_34 : Group false 0 [1118208,1118208] 7 ((alphabet false).drop 3) 4396050 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0] (by decide +kernel)
private theorem g0_35 : Group false 0 [1118208,1118208,1114112] 6 ((alphabet false).drop 2) 3281938 :=
  closeGroup [c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_5,c0_1,c0_1,c0_1,c0_0,c0_0] (by decide +kernel)
private theorem g0_33 : Group false 0 [1118208,1118208] 7 ((alphabet false).drop 2) 4396050 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g0_34 g0_35
private theorem g0_40 : Group false 0 [1118208,1118208,1114368] 6 ((alphabet false).drop 5) 3281682 :=
  closeGroup [c0_1,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_41 : Group false 0 [1118208,1118208,1114368,1048833] 5 ((alphabet false).drop 4) 2232849 :=
  closeGroup [c0_1,c0_5,c0_0,c0_1,c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_39 : Group false 0 [1118208,1118208,1114368] 6 ((alphabet false).drop 4) 3281682 :=
  fork (a:=1048833) (tail:=(alphabet false).drop 5) g0_40 g0_41
private theorem g0_42 : Group false 0 [1118208,1118208,1114368,1052672] 5 ((alphabet false).drop 3) 2229010 :=
  closeGroup [c0_3,c0_1,c0_0,c0_5,c0_1,c0_4,c0_0,c0_4,c0_4] (by decide +kernel)
private theorem g0_38 : Group false 0 [1118208,1118208,1114368] 6 ((alphabet false).drop 3) 3281682 :=
  fork (a:=1052672) (tail:=(alphabet false).drop 4) g0_39 g0_42
private theorem g0_43 : Group false 0 [1118208,1118208,1114368,1114112] 5 ((alphabet false).drop 2) 2167570 :=
  closeGroup [c0_1,c0_3,c0_2,c0_1,c0_1,c0_1,c0_0,c0_0,c0_1,c0_1,c0_4,c0_1,c0_0,c0_1,c0_0,c0_0,c0_5,c0_5,c0_0,c0_0,c0_1,c0_2,c0_2,c0_1,c0_2] (by decide +kernel)
private theorem g0_37 : Group false 0 [1118208,1118208,1114368] 6 ((alphabet false).drop 2) 3281682 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g0_38 g0_43
private theorem g0_48 : Group false 0 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 5) 2167314 :=
  closeGroup [c0_1,c0_3,c0_2,c0_0,c0_0,c0_1,c0_1,c0_1,c0_7,c0_3,c0_0,c0_2,c0_2] (by decide +kernel)
private theorem g0_49 : Group false 0 [1118208,1118208,1114368,1114368,1048833] 4 ((alphabet false).drop 4) 1118481 :=
  closeGroup [c0_1,c0_1,c0_6,c0_1,c0_2,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_4,c0_2,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem g0_47 : Group false 0 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 4) 2167314 :=
  fork (a:=1048833) (tail:=(alphabet false).drop 5) g0_48 g0_49
private theorem g0_50 : Group false 0 [1118208,1118208,1114368,1114368,1052672] 4 ((alphabet false).drop 3) 1114642 :=
  closeGroup [c0_1,c0_3,c0_3,c0_9,c0_1,c0_9,c0_1,c0_8] (by decide +kernel)
private theorem g0_46 : Group false 0 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 3) 2167314 :=
  fork (a:=1052672) (tail:=(alphabet false).drop 4) g0_47 g0_50
private theorem g0_51 : Group false 0 [1118208,1118208,1114368,1114368,1114112] 4 ((alphabet false).drop 2) 1053202 :=
  closeGroup [c0_1,c0_6,c0_6,c0_1,c0_6,c0_1,c0_1] (by decide +kernel)
private theorem g0_45 : Group false 0 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 2) 2167314 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g0_46 g0_51
private theorem g0_52 : Group false 0 [1118208,1118208,1114368,1114368,1114368] 4 ((alphabet false).drop 1) 1052946 :=
  closeGroup [c0_2,c0_3,c0_12,c0_3,c0_7,c0_4,c0_4,c0_2] (by decide +kernel)
private theorem g0_44 : Group false 0 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 1) 2167314 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_45 g0_52
private theorem g0_36 : Group false 0 [1118208,1118208,1114368] 6 ((alphabet false).drop 1) 3281682 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_37 g0_44
private theorem g0_32 : Group false 0 [1118208,1118208] 7 ((alphabet false).drop 1) 4396050 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_33 g0_36
private theorem g0_55 : Group false 0 [1118208,1118208,1118208] 6 ((alphabet false).drop 2) 3277842 :=
  closeGroup [c0_1,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_1,c0_1,c0_1,c0_0,c0_0] (by decide +kernel)
private theorem g0_56 : Group false 0 [1118208,1118208,1118208,1114368] 5 ((alphabet false).drop 1) 2163474 :=
  closeGroup [c0_1,c0_3,c0_3,c0_1,c0_1,c0_1,c0_0,c0_0,c0_1,c0_0,c0_1,c0_4,c0_0,c0_0,c0_5,c0_1,c0_2,c0_1,c0_2,c0_2,c0_2,c0_11] (by decide +kernel)
private theorem g0_54 : Group false 0 [1118208,1118208,1118208] 6 ((alphabet false).drop 1) 3277842 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g0_55 g0_56
private theorem g0_57 : Group false 0 [1118208,1118208,1118208,1118208] 5 ((alphabet false).drop 0) 2159634 :=
  closeGroup [] (by decide +kernel)
private theorem g0_53 : Group false 0 [1118208,1118208,1118208] 6 ((alphabet false).drop 0) 3277842 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g0_54 g0_57
private theorem g0_31 : Group false 0 [1118208,1118208] 7 ((alphabet false).drop 0) 4396050 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g0_32 g0_53
private theorem g0_13 : Group false 0 [1118208] 8 ((alphabet false).drop 0) 5514258 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g0_14 g0_31
private theorem g0_1 : Group false 0 [] 9 ((alphabet false).drop 0) 6632466 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g0_2 g0_13
private theorem pos0 : Group false 0 [] 9 (alphabet false) (columns (row false 0) (digit 0)) := by
  have h : columns (row false 0) (digit 0)=6632466 := by decide +kernel
  rw [h]; exact g0_1
end

section
/- Certificates for the triple class at physical label 1. -/
private def c1_0 : Palette := (26,[1048576,1048832,1048833,1114368])
private def c1_1 : Palette := (5,[65552,69648,1052672,1114112,1114368,1118208])
private def c1_2 : Palette := (26,[1048577,1048832,1052672,1114368])
private def c1_3 : Palette := (26,[257,1048576,1048832,1114368])
private def c1_4 : Palette := (10,[65536,65792,1048833,1114112,1114368,1118208])
private def c1_5 : Palette := (26,[256,1048576,1048833,1114368])
private def c1_6 : Palette := (26,[1,256,1048832,1114368])
private def c1_7 : Palette := (26,[256,1048576,1048577,1114368])
private def c1_8 : Palette := (3,[65792,69648,1052672,1114368,1118208])
private def c1_9 : Palette := (26,[1,1048576,1048832,1114368])
private def c1_10 : Palette := (3,[69632,69648,1052672,1114368,1118208])
private def c1_11 : Palette := (5,[4112,65552,1052672,1114112,1114368,1118208])
private def c1_12 : Palette := (5,[4112,69648,1052672,1114112,1114368,1118208])
private def c1_13 : Palette := (26,[0,1048833,1052672,1114368])
private theorem g1_3 : Group false 1 [] 9 ((alphabet false).drop 2) 5653281 :=
  closeGroup [c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_5 : Group false 1 [1114368] 8 ((alphabet false).drop 2) 4538913 :=
  closeGroup [c1_0,c1_0,c1_2,c1_0,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_1] (by decide +kernel)
private theorem g1_8 : Group false 1 [1114368,1114368] 7 ((alphabet false).drop 3) 3424545 :=
  closeGroup [c1_0,c1_0,c1_2,c1_0,c1_0,c1_0,c1_0,c1_2,c1_2,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_9 : Group false 1 [1114368,1114368,1114112] 6 ((alphabet false).drop 2) 2310433 :=
  closeGroup [c1_0,c1_0,c1_0,c1_0,c1_3,c1_2,c1_2,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_3,c1_1,c1_1,c1_0,c1_0,c1_0,c1_3,c1_1] (by decide +kernel)
private theorem g1_7 : Group false 1 [1114368,1114368] 7 ((alphabet false).drop 2) 3424545 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g1_8 g1_9
private theorem g1_10 : Group false 1 [1114368,1114368,1114368] 6 ((alphabet false).drop 1) 2310177 :=
  closeGroup [c1_0,c1_0,c1_0,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_1,c1_2,c1_2,c1_2,c1_4,c1_1] (by decide +kernel)
private theorem g1_6 : Group false 1 [1114368,1114368] 7 ((alphabet false).drop 1) 3424545 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_7 g1_10
private theorem g1_4 : Group false 1 [1114368] 8 ((alphabet false).drop 1) 4538913 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_5 g1_6
private theorem g1_2 : Group false 1 [] 9 ((alphabet false).drop 1) 5653281 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_3 g1_4
private theorem g1_13 : Group false 1 [1118208] 8 ((alphabet false).drop 2) 4535073 :=
  closeGroup [c1_0,c1_0,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_1,c1_0,c1_0,c1_0,c1_0,c1_1,c1_4,c1_1] (by decide +kernel)
private theorem g1_16 : Group false 1 [1118208,1114368] 7 ((alphabet false).drop 3) 3420705 :=
  closeGroup [c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_2,c1_2,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_2,c1_0,c1_0] (by decide +kernel)
private theorem g1_18 : Group false 1 [1118208,1114368,1114112] 6 ((alphabet false).drop 3) 2306593 :=
  closeGroup [c1_0,c1_2,c1_2,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_2,c1_1,c1_3,c1_1,c1_1,c1_0,c1_0,c1_0,c1_5,c1_0,c1_1,c1_1,c1_1] (by decide +kernel)
private theorem g1_19 : Group false 1 [1118208,1114368,1114112,1114112] 5 ((alphabet false).drop 2) 1192481 :=
  closeGroup [c1_3,c1_1,c1_0,c1_0,c1_4,c1_1,c1_3,c1_1] (by decide +kernel)
private theorem g1_17 : Group false 1 [1118208,1114368,1114112] 6 ((alphabet false).drop 2) 2306593 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g1_18 g1_19
private theorem g1_15 : Group false 1 [1118208,1114368] 7 ((alphabet false).drop 2) 3420705 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g1_16 g1_17
private theorem g1_23 : Group false 1 [1118208,1114368,1114368] 6 ((alphabet false).drop 4) 2306337 :=
  closeGroup [c1_0,c1_2,c1_2,c1_5,c1_0,c1_0,c1_0,c1_0,c1_2,c1_0,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_24 : Group false 1 [1118208,1114368,1114368,1052672] 5 ((alphabet false).drop 3) 1253665 :=
  closeGroup [c1_3,c1_3,c1_9,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_3,c1_1,c1_1] (by decide +kernel)
private theorem g1_22 : Group false 1 [1118208,1114368,1114368] 6 ((alphabet false).drop 3) 2306337 :=
  fork (a:=1052672) (tail:=(alphabet false).drop 4) g1_23 g1_24
private theorem g1_25 : Group false 1 [1118208,1114368,1114368,1114112] 5 ((alphabet false).drop 2) 1192225 :=
  closeGroup [c1_3,c1_3,c1_2,c1_2,c1_2,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_3,c1_3,c1_1,c1_4,c1_3,c1_1,c1_1,c1_3,c1_3] (by decide +kernel)
private theorem g1_21 : Group false 1 [1118208,1114368,1114368] 6 ((alphabet false).drop 2) 2306337 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g1_22 g1_25
private theorem g1_26 : Group false 1 [1118208,1114368,1114368,1114368] 5 ((alphabet false).drop 1) 1191969 :=
  closeGroup [c1_0,c1_0,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_4,c1_1,c1_6,c1_1,c1_4,c1_4] (by decide +kernel)
private theorem g1_20 : Group false 1 [1118208,1114368,1114368] 6 ((alphabet false).drop 1) 2306337 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_21 g1_26
private theorem g1_14 : Group false 1 [1118208,1114368] 7 ((alphabet false).drop 1) 3420705 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_15 g1_20
private theorem g1_12 : Group false 1 [1118208] 8 ((alphabet false).drop 1) 4535073 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_13 g1_14
private theorem g1_30 : Group false 1 [1118208,1118208] 7 ((alphabet false).drop 3) 3416865 :=
  closeGroup [c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_2,c1_0,c1_0,c1_0,c1_1] (by decide +kernel)
private theorem g1_31 : Group false 1 [1118208,1118208,1114112] 6 ((alphabet false).drop 2) 2302753 :=
  closeGroup [c1_1,c1_2,c1_1,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_4,c1_1,c1_4,c1_3,c1_1,c1_4,c1_4,c1_1] (by decide +kernel)
private theorem g1_29 : Group false 1 [1118208,1118208] 7 ((alphabet false).drop 2) 3416865 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g1_30 g1_31
private theorem g1_35 : Group false 1 [1118208,1118208,1114368] 6 ((alphabet false).drop 4) 2302497 :=
  closeGroup [c1_0,c1_7,c1_5,c1_0,c1_0,c1_0,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0] (by decide +kernel)
private theorem g1_36 : Group false 1 [1118208,1118208,1114368,1052672] 5 ((alphabet false).drop 3) 1249825 :=
  closeGroup [c1_1,c1_2,c1_1,c1_2,c1_3,c1_1,c1_1,c1_0,c1_0,c1_5,c1_13,c1_1,c1_4,c1_1,c1_1] (by decide +kernel)
private theorem g1_34 : Group false 1 [1118208,1118208,1114368] 6 ((alphabet false).drop 3) 2302497 :=
  fork (a:=1052672) (tail:=(alphabet false).drop 4) g1_35 g1_36
private theorem g1_37 : Group false 1 [1118208,1118208,1114368,1114112] 5 ((alphabet false).drop 2) 1188385 :=
  closeGroup [c1_3,c1_1,c1_4,c1_7,c1_1,c1_3,c1_3,c1_1,c1_6,c1_3,c1_1,c1_1,c1_0,c1_0,c1_5,c1_4,c1_4,c1_1,c1_4,c1_4,c1_5,c1_1,c1_3,c1_1,c1_1,c1_4,c1_1] (by decide +kernel)
private theorem g1_33 : Group false 1 [1118208,1118208,1114368] 6 ((alphabet false).drop 2) 2302497 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g1_34 g1_37
private theorem g1_42 : Group false 1 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 5) 1188129 :=
  closeGroup [c1_3,c1_3,c1_3,c1_9,c1_3,c1_1,c1_1,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_2,c1_7,c1_1,c1_0,c1_0,c1_0,c1_6,c1_1] (by decide +kernel)
private theorem g1_43 : Group false 1 [1118208,1118208,1114368,1114368,1048833] 4 ((alphabet false).drop 4) 139296 :=
  closeGroup [c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1] (by decide +kernel)
private theorem g1_41 : Group false 1 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 4) 1188129 :=
  fork (a:=1048833) (tail:=(alphabet false).drop 5) g1_42 g1_43
private theorem g1_44 : Group false 1 [1118208,1118208,1114368,1114368,1052672] 4 ((alphabet false).drop 3) 135457 :=
  closeGroup [c1_3,c1_1,c1_11,c1_3,c1_3,c1_1,c1_1,c1_8] (by decide +kernel)
private theorem g1_40 : Group false 1 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 3) 1188129 :=
  fork (a:=1052672) (tail:=(alphabet false).drop 4) g1_41 g1_44
private theorem g1_45 : Group false 1 [1118208,1118208,1114368,1114368,1114112] 4 ((alphabet false).drop 2) 74017 :=
  closeGroup [c1_3,c1_3,c1_4,c1_3,c1_3,c1_6,c1_3] (by decide +kernel)
private theorem g1_39 : Group false 1 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 2) 1188129 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g1_40 g1_45
private theorem g1_46 : Group false 1 [1118208,1118208,1114368,1114368,1114368] 4 ((alphabet false).drop 1) 73761 :=
  closeGroup [c1_4,c1_4,c1_4,c1_4,c1_12] (by decide +kernel)
private theorem g1_38 : Group false 1 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 1) 1188129 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_39 g1_46
private theorem g1_32 : Group false 1 [1118208,1118208,1114368] 6 ((alphabet false).drop 1) 2302497 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_33 g1_38
private theorem g1_28 : Group false 1 [1118208,1118208] 7 ((alphabet false).drop 1) 3416865 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_29 g1_32
private theorem g1_49 : Group false 1 [1118208,1118208,1118208] 6 ((alphabet false).drop 2) 2298657 :=
  closeGroup [c1_1,c1_2,c1_1,c1_2,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_0,c1_1,c1_1,c1_4,c1_3,c1_1,c1_1,c1_4,c1_4,c1_1,c1_1] (by decide +kernel)
private theorem g1_51 : Group false 1 [1118208,1118208,1118208,1114368] 5 ((alphabet false).drop 2) 1184289 :=
  closeGroup [c1_3,c1_1,c1_3,c1_7,c1_4,c1_1,c1_7,c1_3,c1_1,c1_6,c1_3,c1_3,c1_1,c1_1,c1_6,c1_5,c1_1,c1_4,c1_4,c1_4,c1_5,c1_4,c1_5,c1_1,c1_4,c1_1,c1_1,c1_1,c1_4,c1_1] (by decide +kernel)
private theorem g1_52 : Group false 1 [1118208,1118208,1118208,1114368,1114368] 4 ((alphabet false).drop 1) 69921 :=
  closeGroup [c1_3,c1_3,c1_6,c1_3,c1_4,c1_10,c1_1,c1_1] (by decide +kernel)
private theorem g1_50 : Group false 1 [1118208,1118208,1118208,1114368] 5 ((alphabet false).drop 1) 1184289 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_51 g1_52
private theorem g1_48 : Group false 1 [1118208,1118208,1118208] 6 ((alphabet false).drop 1) 2298657 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g1_49 g1_50
private theorem g1_53 : Group false 1 [1118208,1118208,1118208,1118208] 5 ((alphabet false).drop 0) 1180449 :=
  closeGroup [c1_1,c1_1,c1_1,c1_1,c1_4,c1_1,c1_8] (by decide +kernel)
private theorem g1_47 : Group false 1 [1118208,1118208,1118208] 6 ((alphabet false).drop 0) 2298657 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g1_48 g1_53
private theorem g1_27 : Group false 1 [1118208,1118208] 7 ((alphabet false).drop 0) 3416865 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g1_28 g1_47
private theorem g1_11 : Group false 1 [1118208] 8 ((alphabet false).drop 0) 4535073 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g1_12 g1_27
private theorem g1_1 : Group false 1 [] 9 ((alphabet false).drop 0) 5653281 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g1_2 g1_11
private theorem pos1 : Group false 1 [] 9 (alphabet false) (columns (row false 1) (digit 1)) := by
  have h : columns (row false 1) (digit 1)=5653281 := by decide +kernel
  rw [h]; exact g1_1
end

section
/- Certificates for the triple class at physical label 2. -/
private def c2_0 : Palette := (26,[257,1048832,1048833,1114368])
private def c2_1 : Palette := (10,[65792,1048577,1048833,1114112,1114368,1118208])
private def c2_2 : Palette := (26,[257,1048577,1048832,1114368])
private def c2_3 : Palette := (5,[65552,1052672,1114112,1114368,1118208])
private def c2_4 : Palette := (5,[69648,1048576,1114112,1114368,1118208])
private def c2_5 : Palette := (10,[257,65792,1048577,1114112,1114368,1118208])
private def c2_6 : Palette := (26,[1048577,1048833,1052672,1114368])
private def c2_7 : Palette := (10,[65792,1048577,1048832,1114368,1118208])
private def c2_8 : Palette := (3,[65792,69648,1052672,1114368,1118208])
private def c2_9 : Palette := (10,[65792,1048576,1048833,1114368,1118208])
private def c2_10 : Palette := (26,[1,256,1048577,1114368])
private theorem g2_3 : Group false 2 [] 9 ((alphabet false).drop 2) 6698002 :=
  closeGroup [] (by decide +kernel)
private theorem g2_4 : Group false 2 [1114368] 8 ((alphabet false).drop 1) 5583634 :=
  closeGroup [c2_0,c2_0,c2_0,c2_0,c2_1,c2_0,c2_0,c2_0,c2_0,c2_0,c2_2,c2_1,c2_1,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_1,c2_1,c2_1] (by decide +kernel)
private theorem g2_2 : Group false 2 [] 9 ((alphabet false).drop 1) 6698002 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g2_3 g2_4
private theorem g2_7 : Group false 2 [1118208] 8 ((alphabet false).drop 2) 5579794 :=
  closeGroup [c2_0,c2_0] (by decide +kernel)
private theorem g2_9 : Group false 2 [1118208,1114368] 7 ((alphabet false).drop 2) 4465426 :=
  closeGroup [c2_0,c2_0,c2_0,c2_0,c2_1,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_11 : Group false 2 [1118208,1114368,1114368] 6 ((alphabet false).drop 2) 3351058 :=
  closeGroup [c2_2,c2_1,c2_0,c2_0,c2_0,c2_0,c2_1,c2_1,c2_1,c2_0,c2_0,c2_0,c2_0,c2_1,c2_1,c2_1,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_2,c2_0,c2_0,c2_1,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_12 : Group false 2 [1118208,1114368,1114368,1114368] 5 ((alphabet false).drop 1) 2236690 :=
  closeGroup [c2_2,c2_1,c2_1,c2_1,c2_2,c2_9,c2_0,c2_0,c2_1,c2_0,c2_1,c2_2,c2_2,c2_1,c2_6,c2_6,c2_1,c2_1,c2_1,c2_1,c2_5,c2_1,c2_1,c2_8] (by decide +kernel)
private theorem g2_10 : Group false 2 [1118208,1114368,1114368] 6 ((alphabet false).drop 1) 3351058 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g2_11 g2_12
private theorem g2_8 : Group false 2 [1118208,1114368] 7 ((alphabet false).drop 1) 4465426 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g2_9 g2_10
private theorem g2_6 : Group false 2 [1118208] 8 ((alphabet false).drop 1) 5579794 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g2_7 g2_8
private theorem g2_15 : Group false 2 [1118208,1118208] 7 ((alphabet false).drop 2) 4461586 :=
  closeGroup [c2_4,c2_1,c2_0,c2_0,c2_1,c2_0,c2_1,c2_1] (by decide +kernel)
private theorem g2_17 : Group false 2 [1118208,1118208,1114368] 6 ((alphabet false).drop 2) 3347218 :=
  closeGroup [c2_2,c2_1,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_1,c2_0,c2_2,c2_0,c2_1,c2_1,c2_0,c2_0,c2_4,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_4] (by decide +kernel)
private theorem g2_20 : Group false 2 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 3) 2232850 :=
  closeGroup [c2_2,c2_1,c2_1,c2_0,c2_0,c2_7,c2_0,c2_0,c2_4,c2_1,c2_1,c2_6,c2_1,c2_6,c2_1,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_0,c2_2,c2_0,c2_3] (by decide +kernel)
private theorem g2_21 : Group false 2 [1118208,1118208,1114368,1114368,1114112] 4 ((alphabet false).drop 2) 1118738 :=
  closeGroup [c2_0,c2_1,c2_4,c2_0,c2_0,c2_0,c2_1,c2_0,c2_4,c2_0,c2_0,c2_0] (by decide +kernel)
private theorem g2_19 : Group false 2 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 2) 2232850 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g2_20 g2_21
private theorem g2_22 : Group false 2 [1118208,1118208,1114368,1114368,1114368] 4 ((alphabet false).drop 1) 1118482 :=
  closeGroup [c2_4,c2_2,c2_2,c2_1,c2_2,c2_10,c2_2,c2_7,c2_1,c2_1,c2_1,c2_1,c2_3,c2_5,c2_1] (by decide +kernel)
private theorem g2_18 : Group false 2 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 1) 2232850 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g2_19 g2_22
private theorem g2_16 : Group false 2 [1118208,1118208,1114368] 6 ((alphabet false).drop 1) 3347218 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g2_17 g2_18
private theorem g2_14 : Group false 2 [1118208,1118208] 7 ((alphabet false).drop 1) 4461586 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g2_15 g2_16
private theorem g2_23 : Group false 2 [1118208,1118208,1118208] 6 ((alphabet false).drop 0) 3343378 :=
  closeGroup [c2_3,c2_1,c2_0,c2_0,c2_1,c2_1,c2_2,c2_0,c2_3,c2_1,c2_0,c2_3,c2_0,c2_0,c2_0,c2_0,c2_3,c2_1,c2_0,c2_3,c2_5,c2_0,c2_0,c2_3,c2_0,c2_1,c2_0,c2_5] (by decide +kernel)
private theorem g2_13 : Group false 2 [1118208,1118208] 7 ((alphabet false).drop 0) 4461586 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g2_14 g2_23
private theorem g2_5 : Group false 2 [1118208] 8 ((alphabet false).drop 0) 5579794 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g2_6 g2_13
private theorem g2_1 : Group false 2 [] 9 ((alphabet false).drop 0) 6698002 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g2_2 g2_5
private theorem pos2 : Group false 2 [] 9 (alphabet false) (columns (row false 2) (digit 2)) := by
  have h : columns (row false 2) (digit 2)=6698002 := by decide +kernel
  rw [h]; exact g2_1
end

section
/- Certificates for the triple class at physical label 3. -/
private def c3_0 : Palette := (26,[1048576,1048832,1048833,1114368])
private def c3_1 : Palette := (5,[65552,69648,1052672,1114112,1114368,1118208])
private def c3_2 : Palette := (26,[256,1048577,1048832,1114368])
private def c3_3 : Palette := (5,[4112,65552,1052672,1114112,1114368,1118208])
private def c3_4 : Palette := (10,[65792,1048577,1114112,1114368,1118208])
private def c3_5 : Palette := (5,[4112,69648,1052672,1114112,1114368,1118208])
private def c3_6 : Palette := (3,[65792,69648,1052672,1114368,1118208])
private def c3_7 : Palette := (3,[69632,1048833,1114368,1118208])
private theorem g3_2 : Group false 3 [] 9 ((alphabet false).drop 1) 6701857 :=
  closeGroup [c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_2,c3_1,c3_2,c3_1,c3_1] (by decide +kernel)
private theorem g3_5 : Group false 3 [1118208] 8 ((alphabet false).drop 2) 5583649 :=
  closeGroup [c3_0,c3_0] (by decide +kernel)
private theorem g3_7 : Group false 3 [1118208,1114368] 7 ((alphabet false).drop 2) 4469281 :=
  closeGroup [c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_1] (by decide +kernel)
private theorem g3_9 : Group false 3 [1118208,1114368,1114368] 6 ((alphabet false).drop 2) 3354913 :=
  closeGroup [c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_2,c3_1,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_1] (by decide +kernel)
private theorem g3_10 : Group false 3 [1118208,1114368,1114368,1114368] 5 ((alphabet false).drop 1) 2240545 :=
  closeGroup [c3_0,c3_0,c3_0,c3_2,c3_2,c3_2,c3_2,c3_1,c3_1,c3_2,c3_2,c3_1] (by decide +kernel)
private theorem g3_8 : Group false 3 [1118208,1114368,1114368] 6 ((alphabet false).drop 1) 3354913 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g3_9 g3_10
private theorem g3_6 : Group false 3 [1118208,1114368] 7 ((alphabet false).drop 1) 4469281 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g3_7 g3_8
private theorem g3_4 : Group false 3 [1118208] 8 ((alphabet false).drop 1) 5583649 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g3_5 g3_6
private theorem g3_13 : Group false 3 [1118208,1118208] 7 ((alphabet false).drop 2) 4465441 :=
  closeGroup [c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0] (by decide +kernel)
private theorem g3_15 : Group false 3 [1118208,1118208,1114368] 6 ((alphabet false).drop 2) 3351073 :=
  closeGroup [c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0,c3_1,c3_1,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_1,c3_1,c3_1,c3_3,c3_1] (by decide +kernel)
private theorem g3_18 : Group false 3 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 3) 2236705 :=
  closeGroup [c3_0,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_2,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_2,c3_1,c3_4,c3_1,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1] (by decide +kernel)
private theorem g3_19 : Group false 3 [1118208,1118208,1114368,1114368,1114112] 4 ((alphabet false).drop 2) 1122593 :=
  closeGroup [c3_5,c3_2,c3_2,c3_5,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_3] (by decide +kernel)
private theorem g3_17 : Group false 3 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 2) 2236705 :=
  fork (a:=1114112) (tail:=(alphabet false).drop 3) g3_18 g3_19
private theorem g3_20 : Group false 3 [1118208,1118208,1114368,1114368,1114368] 4 ((alphabet false).drop 1) 1122337 :=
  closeGroup [c3_0,c3_2,c3_2,c3_2,c3_2,c3_2,c3_3,c3_1,c3_4] (by decide +kernel)
private theorem g3_16 : Group false 3 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 1) 2236705 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g3_17 g3_20
private theorem g3_14 : Group false 3 [1118208,1118208,1114368] 6 ((alphabet false).drop 1) 3351073 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g3_15 g3_16
private theorem g3_12 : Group false 3 [1118208,1118208] 7 ((alphabet false).drop 1) 4465441 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g3_13 g3_14
private theorem g3_23 : Group false 3 [1118208,1118208,1118208] 6 ((alphabet false).drop 2) 3347233 :=
  closeGroup [c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_0,c3_0,c3_0] (by decide +kernel)
private theorem g3_25 : Group false 3 [1118208,1118208,1118208,1114368] 5 ((alphabet false).drop 2) 2232865 :=
  closeGroup [c3_1,c3_2,c3_1,c3_2,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_0,c3_1,c3_1,c3_1,c3_1,c3_1,c3_1,c3_3,c3_1] (by decide +kernel)
private theorem g3_26 : Group false 3 [1118208,1118208,1118208,1114368,1114368] 4 ((alphabet false).drop 1) 1118497 :=
  closeGroup [c3_3,c3_1,c3_2,c3_4,c3_1,c3_3,c3_1,c3_0,c3_0,c3_0,c3_7,c3_1,c3_1,c3_3,c3_3] (by decide +kernel)
private theorem g3_24 : Group false 3 [1118208,1118208,1118208,1114368] 5 ((alphabet false).drop 1) 2232865 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g3_25 g3_26
private theorem g3_22 : Group false 3 [1118208,1118208,1118208] 6 ((alphabet false).drop 1) 3347233 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g3_23 g3_24
private theorem g3_27 : Group false 3 [1118208,1118208,1118208,1118208] 5 ((alphabet false).drop 0) 2229025 :=
  closeGroup [c3_1,c3_0,c3_0,c3_1,c3_1,c3_6,c3_1] (by decide +kernel)
private theorem g3_21 : Group false 3 [1118208,1118208,1118208] 6 ((alphabet false).drop 0) 3347233 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g3_22 g3_27
private theorem g3_11 : Group false 3 [1118208,1118208] 7 ((alphabet false).drop 0) 4465441 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g3_12 g3_21
private theorem g3_3 : Group false 3 [1118208] 8 ((alphabet false).drop 0) 5583649 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g3_4 g3_11
private theorem g3_1 : Group false 3 [] 9 ((alphabet false).drop 0) 6701857 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g3_2 g3_3
private theorem pos3 : Group false 3 [] 9 (alphabet false) (columns (row false 3) (digit 3)) := by
  have h : columns (row false 3) (digit 3)=6701857 := by decide +kernel
  rw [h]; exact g3_1
end

section
/- Certificates for the triple class at physical label 4. -/
private def c4_0 : Palette := (26,[256,1048832,1048833,1114368])
private def c4_1 : Palette := (5,[4112,69648,1052672,1114112,1114368,1118208])
private def c4_2 : Palette := (26,[1048577,1048832,1052672,1114368])
private def c4_3 : Palette := (10,[65792,1048832,1048833,1114112,1114368,1118208])
private def c4_4 : Palette := (5,[65552,69648,1052672,1114368,1118208])
private def c4_5 : Palette := (26,[256,1048576,1048833,1114368])
private theorem g4_2 : Group false 4 [] 9 ((alphabet false).drop 1) 6702113 :=
  closeGroup [c4_0,c4_0,c4_2,c4_0,c4_1,c4_0,c4_0,c4_0,c4_0,c4_1,c4_2,c4_2,c4_1] (by decide +kernel)
private theorem g4_5 : Group false 4 [1118208] 8 ((alphabet false).drop 2) 5583905 :=
  closeGroup [] (by decide +kernel)
private theorem g4_7 : Group false 4 [1118208,1114368] 7 ((alphabet false).drop 2) 4469537 :=
  closeGroup [c4_0,c4_0] (by decide +kernel)
private theorem g4_9 : Group false 4 [1118208,1114368,1114368] 6 ((alphabet false).drop 2) 3355169 :=
  closeGroup [c4_0,c4_0,c4_1,c4_1,c4_0,c4_0,c4_4,c4_0,c4_0,c4_1,c4_1,c4_0] (by decide +kernel)
private theorem g4_10 : Group false 4 [1118208,1114368,1114368,1114368] 5 ((alphabet false).drop 1) 2240801 :=
  closeGroup [c4_2,c4_2,c4_0,c4_0,c4_1,c4_2,c4_1,c4_1,c4_0,c4_0,c4_0,c4_0,c4_1,c4_1,c4_0,c4_0,c4_1,c4_2,c4_2,c4_1] (by decide +kernel)
private theorem g4_8 : Group false 4 [1118208,1114368,1114368] 6 ((alphabet false).drop 1) 3355169 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g4_9 g4_10
private theorem g4_6 : Group false 4 [1118208,1114368] 7 ((alphabet false).drop 1) 4469537 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g4_7 g4_8
private theorem g4_4 : Group false 4 [1118208] 8 ((alphabet false).drop 1) 5583905 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g4_5 g4_6
private theorem g4_13 : Group false 4 [1118208,1118208] 7 ((alphabet false).drop 2) 4465697 :=
  closeGroup [c4_0] (by decide +kernel)
private theorem g4_15 : Group false 4 [1118208,1118208,1114368] 6 ((alphabet false).drop 2) 3351329 :=
  closeGroup [c4_0,c4_0,c4_0,c4_0,c4_0,c4_1,c4_0,c4_0] (by decide +kernel)
private theorem g4_17 : Group false 4 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 2) 2236961 :=
  closeGroup [c4_1,c4_2,c4_0,c4_0,c4_5,c4_0,c4_0,c4_0,c4_0,c4_0,c4_0,c4_4,c4_3,c4_0,c4_3,c4_1,c4_3,c4_0] (by decide +kernel)
private theorem g4_18 : Group false 4 [1118208,1118208,1114368,1114368,1114368] 4 ((alphabet false).drop 1) 1122593 :=
  closeGroup [c4_1,c4_3,c4_1,c4_1,c4_0,c4_0,c4_0,c4_0,c4_1,c4_4,c4_1,c4_3,c4_3] (by decide +kernel)
private theorem g4_16 : Group false 4 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 1) 2236961 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g4_17 g4_18
private theorem g4_14 : Group false 4 [1118208,1118208,1114368] 6 ((alphabet false).drop 1) 3351329 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g4_15 g4_16
private theorem g4_12 : Group false 4 [1118208,1118208] 7 ((alphabet false).drop 1) 4465697 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g4_13 g4_14
private theorem g4_19 : Group false 4 [1118208,1118208,1118208] 6 ((alphabet false).drop 0) 3347489 :=
  closeGroup [c4_0,c4_4,c4_0,c4_0,c4_0,c4_4,c4_1,c4_0,c4_3,c4_0,c4_1] (by decide +kernel)
private theorem g4_11 : Group false 4 [1118208,1118208] 7 ((alphabet false).drop 0) 4465697 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g4_12 g4_19
private theorem g4_3 : Group false 4 [1118208] 8 ((alphabet false).drop 0) 5583905 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g4_4 g4_11
private theorem g4_1 : Group false 4 [] 9 ((alphabet false).drop 0) 6702113 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g4_2 g4_3
private theorem pos4 : Group false 4 [] 9 (alphabet false) (columns (row false 4) (digit 4)) := by
  have h : columns (row false 4) (digit 4)=6702113 := by decide +kernel
  rw [h]; exact g4_1
end

section
/- Certificates for the triple class at physical label 5. -/
private def c5_0 : Palette := (26,[257,1048832,1048833,1114368])
private def c5_1 : Palette := (10,[65792,1048577,1048833,1114368,1118208])
private def c5_2 : Palette := (5,[69632,69648,1052672,1114112,1114368,1118208])
private def c5_3 : Palette := (3,[65792,69648,1048832,1048833,1114368,1118208])
private def c5_4 : Palette := (5,[65552,1052672,1114368,1118208])
private def c5_5 : Palette := (10,[257,65792,1048833,1114112,1114368,1118208])
private def c5_6 : Palette := (26,[256,1048577,1048833,1114368])
private def c5_7 : Palette := (26,[1048577,1048832,1048833])
private def c5_8 : Palette := (5,[69648,1048576,1114368,1118208])
private theorem g5_2 : Group false 5 [] 9 ((alphabet false).drop 1) 6702098 :=
  closeGroup [c5_0,c5_1] (by decide +kernel)
private theorem g5_4 : Group false 5 [1118208] 8 ((alphabet false).drop 1) 5583890 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_1,c5_2,c5_2] (by decide +kernel)
private theorem g5_7 : Group false 5 [1118208,1118208] 7 ((alphabet false).drop 2) 4465682 :=
  closeGroup [c5_0,c5_2] (by decide +kernel)
private theorem g5_9 : Group false 5 [1118208,1118208,1114368] 6 ((alphabet false).drop 2) 3351314 :=
  closeGroup [c5_7,c5_0,c5_0,c5_0,c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_2,c5_2] (by decide +kernel)
private theorem g5_10 : Group false 5 [1118208,1118208,1114368,1114368] 5 ((alphabet false).drop 1) 2236946 :=
  closeGroup [c5_2,c5_0,c5_1,c5_1,c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_2,c5_0,c5_0,c5_2,c5_0,c5_0,c5_0,c5_1,c5_1,c5_1,c5_1,c5_2] (by decide +kernel)
private theorem g5_8 : Group false 5 [1118208,1118208,1114368] 6 ((alphabet false).drop 1) 3351314 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g5_9 g5_10
private theorem g5_6 : Group false 5 [1118208,1118208] 7 ((alphabet false).drop 1) 4465682 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g5_7 g5_8
private theorem g5_13 : Group false 5 [1118208,1118208,1118208] 6 ((alphabet false).drop 2) 3347474 :=
  closeGroup [c5_7,c5_1,c5_0,c5_0,c5_1,c5_0,c5_1,c5_2] (by decide +kernel)
private theorem g5_14 : Group false 5 [1118208,1118208,1118208,1114368] 5 ((alphabet false).drop 1) 2233106 :=
  closeGroup [c5_3,c5_8,c5_1,c5_1,c5_0,c5_0,c5_3,c5_0,c5_0,c5_6,c5_1,c5_6,c5_1,c5_4,c5_0,c5_5,c5_2,c5_2,c5_1,c5_2,c5_2,c5_0,c5_0,c5_1,c5_5,c5_2,c5_2,c5_2,c5_2,c5_3] (by decide +kernel)
private theorem g5_12 : Group false 5 [1118208,1118208,1118208] 6 ((alphabet false).drop 1) 3347474 :=
  fork (a:=1114368) (tail:=(alphabet false).drop 2) g5_13 g5_14
private theorem g5_15 : Group false 5 [1118208,1118208,1118208,1118208] 5 ((alphabet false).drop 0) 2229266 :=
  closeGroup [c5_0,c5_4,c5_1,c5_0,c5_4,c5_3,c5_2] (by decide +kernel)
private theorem g5_11 : Group false 5 [1118208,1118208,1118208] 6 ((alphabet false).drop 0) 3347474 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g5_12 g5_15
private theorem g5_5 : Group false 5 [1118208,1118208] 7 ((alphabet false).drop 0) 4465682 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g5_6 g5_11
private theorem g5_3 : Group false 5 [1118208] 8 ((alphabet false).drop 0) 5583890 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g5_4 g5_5
private theorem g5_1 : Group false 5 [] 9 ((alphabet false).drop 0) 6702098 :=
  fork (a:=1118208) (tail:=(alphabet false).drop 1) g5_2 g5_3
private theorem pos5 : Group false 5 [] 9 (alphabet false) (columns (row false 5) (digit 5)) := by
  have h : columns (row false 5) (digit 5)=6702098 := by decide +kernel
  rw [h]; exact g5_1
end

theorem certificate (b : Label) : Group false b [] 9 (alphabet false) (columns (row false b) (digit b)) := by
  fin_cases b
  · exact pos0
  · exact pos1
  · exact pos2
  · exact pos3
  · exact pos4
  · exact pos5

#print axioms certificate
end Erdos23AdjacentNine.AdjacentLeavesTable15
