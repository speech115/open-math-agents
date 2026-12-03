import SevenShapeCut15
namespace Erdos23AdjacentNine.PendantBiclique15
open SixTraceLabels15 SixTraceBound15 SevenEdgeProfiles15 TriangleSplit15
open PentagonTraceCodes15 (digit Palette)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

private def exceptions : Label → List (List ℕ) :=
  ![[],[],[],[],[],[]]
private def c0_0 : Palette := (30,[1048576])
private def c0_1 : Palette := (30,[0,1048576])
private def c0_2 : Palette := (14,[65536,1048576,1114112])
private def c0_3 : Palette := (30,[1048576,1114112])
private def c0_4 : Palette := (30,[4096,1048576])
private def c0_5 : Palette := (30,[0,1048576,1114112])
private def c0_6 : Palette := (30,[256,1048576])
private def c0_7 : Palette := (30,[16,1048576])
private def c0_8 : Palette := (14,[65536,1114112])
private def c0_9 : Palette := (14,[65536,65552,1114112])
private def c0_10 : Palette := (14,[65552,1114112])
private def c0_11 : Palette := (14,[65536,65792,1114112])
private def c0_12 : Palette := (14,[65536,65552,65792,1114112])
private def c0_13 : Palette := (30,[0,1114112])
private def c0_14 : Palette := (14,[65552,65792,1114112])
private def c0_15 : Palette := (14,[65792,1114112])
private def c0_16 : Palette := (30,[65536,1114112])
private def c0_17 : Palette := (30,[4096])
private def c0_18 : Palette := (30,[1114112])
private def c0_19 : Palette := (30,[0,4096])
private def c0_20 : Palette := (14,[65536,69632,1114112])
private def c0_21 : Palette := (14,[65536,65552,69632,1114112])
private def c0_22 : Palette := (14,[65552,69632,1114112])
private def c0_23 : Palette := (14,[65536,65792,69632,1114112])
private def c0_24 : Palette := (30,[0])
private def c0_25 : Palette := (14,[65792,69632,1114112])
private def c0_26 : Palette := (14,[69632,1114112])
private def c0_27 : Palette := (30,[256])
private def c0_28 : Palette := (30,[0,256])
private def c0_29 : Palette := (30,[16])
private def c0_30 : Palette := (30,[0,16])
private theorem p0_4 : Group 0 0 (exceptions 0) [] 9 ((alphabet 0).drop 3) 2437936 :=
  closeGroup [] (by decide +kernel)
private theorem p0_6 : Group 0 0 (exceptions 0) [1048576] 8 ((alphabet 0).drop 3) 1389360 :=
  closeGroup [] (by decide +kernel)
private theorem p0_12 : Group 0 0 (exceptions 0) [1048576,1048576] 7 ((alphabet 0).drop 7) 340784 :=
  closeGroup [] (by decide +kernel)
private theorem p0_14 : Group 0 0 (exceptions 0) [1048576,1048576,69632] 6 ((alphabet 0).drop 7) 271152 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem p0_16 : Group 0 0 (exceptions 0) [1048576,1048576,69632,69632] 5 ((alphabet 0).drop 7) 201520 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_1,c0_1] (by decide +kernel)
private theorem p0_17 : Group 0 0 (exceptions 0) [1048576,1048576,69632,69632,69632] 4 ((alphabet 0).drop 6) 131888 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_1] (by decide +kernel)
private theorem p0_15 : Group 0 0 (exceptions 0) [1048576,1048576,69632,69632] 5 ((alphabet 0).drop 6) 201520 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_16 p0_17
private theorem p0_13 : Group 0 0 (exceptions 0) [1048576,1048576,69632] 6 ((alphabet 0).drop 6) 271152 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_14 p0_15
private theorem p0_11 : Group 0 0 (exceptions 0) [1048576,1048576] 7 ((alphabet 0).drop 6) 340784 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_12 p0_13
private theorem p0_20 : Group 0 0 (exceptions 0) [1048576,1048576,69648] 6 ((alphabet 0).drop 7) 271136 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem p0_22 : Group 0 0 (exceptions 0) [1048576,1048576,69648,69632] 5 ((alphabet 0).drop 7) 201504 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_1,c0_0,c0_1,c0_1] (by decide +kernel)
private theorem p0_23 : Group 0 0 (exceptions 0) [1048576,1048576,69648,69632,69632] 4 ((alphabet 0).drop 6) 131872 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_1] (by decide +kernel)
private theorem p0_21 : Group 0 0 (exceptions 0) [1048576,1048576,69648,69632] 5 ((alphabet 0).drop 6) 201504 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_22 p0_23
private theorem p0_19 : Group 0 0 (exceptions 0) [1048576,1048576,69648] 6 ((alphabet 0).drop 6) 271136 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_20 p0_21
private theorem p0_24 : Group 0 0 (exceptions 0) [1048576,1048576,69648,69648] 5 ((alphabet 0).drop 5) 201488 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_1,c0_0,c0_0,c0_1,c0_1,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_1] (by decide +kernel)
private theorem p0_18 : Group 0 0 (exceptions 0) [1048576,1048576,69648] 6 ((alphabet 0).drop 5) 271136 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_19 p0_24
private theorem p0_10 : Group 0 0 (exceptions 0) [1048576,1048576] 7 ((alphabet 0).drop 5) 340784 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_11 p0_18
private theorem p0_28 : Group 0 0 (exceptions 0) [1048576,1048576,69888] 6 ((alphabet 0).drop 7) 270896 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem p0_30 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69632] 5 ((alphabet 0).drop 7) 201264 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_0,c0_1,c0_0,c0_1,c0_1] (by decide +kernel)
private theorem p0_31 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69632,69632] 4 ((alphabet 0).drop 6) 131632 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1] (by decide +kernel)
private theorem p0_29 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69632] 5 ((alphabet 0).drop 6) 201264 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_30 p0_31
private theorem p0_27 : Group 0 0 (exceptions 0) [1048576,1048576,69888] 6 ((alphabet 0).drop 6) 270896 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_28 p0_29
private theorem p0_34 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69648] 5 ((alphabet 0).drop 7) 201248 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_35 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69648,69632] 4 ((alphabet 0).drop 6) 131616 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_1,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_33 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69648] 5 ((alphabet 0).drop 6) 201248 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_34 p0_35
private theorem p0_36 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69648,69648] 4 ((alphabet 0).drop 5) 131600 :=
  closeGroup [c0_0,c0_0,c0_0,c0_1,c0_1,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_32 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69648] 5 ((alphabet 0).drop 5) 201248 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_33 p0_36
private theorem p0_26 : Group 0 0 (exceptions 0) [1048576,1048576,69888] 6 ((alphabet 0).drop 5) 270896 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_27 p0_32
private theorem p0_38 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69888] 5 ((alphabet 0).drop 5) 201008 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_0,c0_1,c0_0,c0_0,c0_1,c0_1,c0_0,c0_0,c0_1,c0_0,c0_0,c0_1,c0_0,c0_0,c0_1,c0_1,c0_0,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_39 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69888,69888] 4 ((alphabet 0).drop 4) 131120 :=
  closeGroup [c0_0,c0_1] (by decide +kernel)
private theorem p0_37 : Group 0 0 (exceptions 0) [1048576,1048576,69888,69888] 5 ((alphabet 0).drop 4) 201008 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_38 p0_39
private theorem p0_25 : Group 0 0 (exceptions 0) [1048576,1048576,69888] 6 ((alphabet 0).drop 4) 270896 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_26 p0_37
private theorem p0_9 : Group 0 0 (exceptions 0) [1048576,1048576] 7 ((alphabet 0).drop 4) 340784 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_10 p0_25
private theorem p0_44 : Group 0 0 (exceptions 0) [1048576,1048576,69904] 6 ((alphabet 0).drop 7) 270880 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0] (by decide +kernel)
private theorem p0_46 : Group 0 0 (exceptions 0) [1048576,1048576,69904,69632] 5 ((alphabet 0).drop 7) 201248 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_0,c0_1,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_47 : Group 0 0 (exceptions 0) [1048576,1048576,69904,69632,69632] 4 ((alphabet 0).drop 6) 131616 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_0,c0_1,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_45 : Group 0 0 (exceptions 0) [1048576,1048576,69904,69632] 5 ((alphabet 0).drop 6) 201248 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_46 p0_47
private theorem p0_43 : Group 0 0 (exceptions 0) [1048576,1048576,69904] 6 ((alphabet 0).drop 6) 270880 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_44 p0_45
private theorem p0_48 : Group 0 0 (exceptions 0) [1048576,1048576,69904,69648] 5 ((alphabet 0).drop 5) 201232 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_1,c0_1,c0_0,c0_1,c0_1,c0_0,c0_0,c0_0,c0_1,c0_1,c0_1,c0_1,c0_1,c0_0,c0_1,c0_1] (by decide +kernel)
private theorem p0_42 : Group 0 0 (exceptions 0) [1048576,1048576,69904] 6 ((alphabet 0).drop 5) 270880 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_43 p0_48
private theorem p0_50 : Group 0 0 (exceptions 0) [1048576,1048576,69904,69888] 5 ((alphabet 0).drop 5) 200992 :=
  closeGroup [c0_0,c0_0,c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_0,c0_1,c0_1,c0_0,c0_1,c0_1,c0_0,c0_0,c0_1,c0_1,c0_0,c0_1,c0_1,c0_1,c0_0,c0_1,c0_1,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_51 : Group 0 0 (exceptions 0) [1048576,1048576,69904,69888,69888] 4 ((alphabet 0).drop 4) 131104 :=
  closeGroup [c0_0,c0_1,c0_1] (by decide +kernel)
private theorem p0_49 : Group 0 0 (exceptions 0) [1048576,1048576,69904,69888] 5 ((alphabet 0).drop 4) 200992 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_50 p0_51
private theorem p0_41 : Group 0 0 (exceptions 0) [1048576,1048576,69904] 6 ((alphabet 0).drop 4) 270880 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_42 p0_49
private theorem p0_52 : Group 0 0 (exceptions 0) [1048576,1048576,69904,69904] 5 ((alphabet 0).drop 3) 200976 :=
  closeGroup [c0_0,c0_0,c0_0,c0_1,c0_0,c0_1,c0_0,c0_1,c0_1,c0_1,c0_0,c0_1,c0_1,c0_1,c0_1,c0_1,c0_1,c0_1,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_40 : Group 0 0 (exceptions 0) [1048576,1048576,69904] 6 ((alphabet 0).drop 3) 270880 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p0_41 p0_52
private theorem p0_8 : Group 0 0 (exceptions 0) [1048576,1048576] 7 ((alphabet 0).drop 3) 340784 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p0_9 p0_40
private theorem p0_7 : Group 0 0 (exceptions 0) [1048576,1048576] 7 ((alphabet 0).drop 2) 340784 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1048576 :: (alphabet 0).drop 3) 340784 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p0_8 L m
private theorem p0_5 : Group 0 0 (exceptions 0) [1048576] 8 ((alphabet 0).drop 2) 1389360 :=
  fork (a:=1048576) (tail:=(alphabet 0).drop 3) p0_6 p0_7
private theorem p0_3 : Group 0 0 (exceptions 0) [] 9 ((alphabet 0).drop 2) 2437936 :=
  fork (a:=1048576) (tail:=(alphabet 0).drop 3) p0_4 p0_5
private theorem p0_54 : Group 0 0 (exceptions 0) [1048577] 8 ((alphabet 0).drop 2) 1389359 :=
  closeGroup [] (by decide +kernel)
private theorem p0_55 : Group 0 0 (exceptions 0) [1048577,1048577] 7 ((alphabet 0).drop 1) 340782 :=
  closeGroup [] (by decide +kernel)
private theorem p0_53 : Group 0 0 (exceptions 0) [1048577] 8 ((alphabet 0).drop 1) 1389359 :=
  fork (a:=1048577) (tail:=(alphabet 0).drop 2) p0_54 p0_55
private theorem p0_2 : Group 0 0 (exceptions 0) [] 9 ((alphabet 0).drop 1) 2437936 :=
  fork (a:=1048577) (tail:=(alphabet 0).drop 2) p0_3 p0_53
private theorem p0_59 : Group 0 0 (exceptions 0) [1114112] 8 ((alphabet 0).drop 3) 1323824 :=
  closeGroup [] (by decide +kernel)
private theorem p0_66 : Group 0 0 (exceptions 0) [1114112,1048576] 7 ((alphabet 0).drop 8) 275248 :=
  closeGroup [c0_2,c0_2,c0_3,c0_3,c0_2,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_4,c0_3,c0_3] (by decide +kernel)
private theorem p0_67 : Group 0 0 (exceptions 0) [1114112,1048576,65808] 6 ((alphabet 0).drop 7) 209440 :=
  closeGroup [c0_2,c0_2,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_4,c0_4,c0_3,c0_4,c0_3,c0_4,c0_4,c0_4,c0_4,c0_4] (by decide +kernel)
private theorem p0_65 : Group 0 0 (exceptions 0) [1114112,1048576] 7 ((alphabet 0).drop 7) 275248 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_66 p0_67
private theorem p0_70 : Group 0 0 (exceptions 0) [1114112,1048576,69632] 6 ((alphabet 0).drop 8) 205616 :=
  closeGroup [c0_2,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3] (by decide +kernel)
private theorem p0_72 : Group 0 0 (exceptions 0) [1114112,1048576,69632,65808] 5 ((alphabet 0).drop 8) 139808 :=
  closeGroup [c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_5,c0_3,c0_3,c0_3,c0_3,c0_5,c0_4,c0_3,c0_3,c0_5,c0_5,c0_3,c0_5] (by decide +kernel)
private theorem p0_73 : Group 0 0 (exceptions 0) [1114112,1048576,69632,65808,65808] 4 ((alphabet 0).drop 7) 74000 :=
  closeGroup [c0_4,c0_3,c0_3,c0_5,c0_5,c0_4,c0_5,c0_4,c0_5,c0_5] (by decide +kernel)
private theorem p0_71 : Group 0 0 (exceptions 0) [1114112,1048576,69632,65808] 5 ((alphabet 0).drop 7) 139808 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_72 p0_73
private theorem p0_69 : Group 0 0 (exceptions 0) [1114112,1048576,69632] 6 ((alphabet 0).drop 7) 205616 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_70 p0_71
private theorem p0_76 : Group 0 0 (exceptions 0) [1114112,1048576,69632,69632] 5 ((alphabet 0).drop 8) 135984 :=
  closeGroup [c0_3,c0_3,c0_3,c0_3,c0_6,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_7] (by decide +kernel)
private theorem p0_77 : Group 0 0 (exceptions 0) [1114112,1048576,69632,69632,65808] 4 ((alphabet 0).drop 7) 70176 :=
  closeGroup [c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_6,c0_3,c0_5,c0_5,c0_3,c0_3,c0_5,c0_7,c0_5,c0_3,c0_5,c0_5,c0_5,c0_1] (by decide +kernel)
private theorem p0_75 : Group 0 0 (exceptions 0) [1114112,1048576,69632,69632] 5 ((alphabet 0).drop 7) 135984 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_76 p0_77
private theorem p0_78 : Group 0 0 (exceptions 0) [1114112,1048576,69632,69632,69632] 4 ((alphabet 0).drop 6) 66352 :=
  closeGroup [c0_3,c0_3,c0_3,c0_3,c0_5] (by decide +kernel)
private theorem p0_74 : Group 0 0 (exceptions 0) [1114112,1048576,69632,69632] 5 ((alphabet 0).drop 6) 135984 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_75 p0_78
private theorem p0_68 : Group 0 0 (exceptions 0) [1114112,1048576,69632] 6 ((alphabet 0).drop 6) 205616 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_69 p0_74
private theorem p0_64 : Group 0 0 (exceptions 0) [1114112,1048576] 7 ((alphabet 0).drop 6) 275248 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_65 p0_68
private theorem p0_82 : Group 0 0 (exceptions 0) [1114112,1048576,69648] 6 ((alphabet 0).drop 8) 205600 :=
  closeGroup [c0_2,c0_2,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_5,c0_3,c0_3,c0_3,c0_3,c0_5,c0_4,c0_3,c0_3,c0_5,c0_5,c0_3,c0_5] (by decide +kernel)
private theorem p0_83 : Group 0 0 (exceptions 0) [1114112,1048576,69648,65808] 5 ((alphabet 0).drop 7) 139792 :=
  closeGroup [c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_5,c0_4,c0_3,c0_3,c0_5,c0_5,c0_4,c0_5,c0_4,c0_5,c0_4,c0_5,c0_5] (by decide +kernel)
private theorem p0_81 : Group 0 0 (exceptions 0) [1114112,1048576,69648] 6 ((alphabet 0).drop 7) 205600 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_82 p0_83
private theorem p0_86 : Group 0 0 (exceptions 0) [1114112,1048576,69648,69632] 5 ((alphabet 0).drop 8) 135968 :=
  closeGroup [c0_3,c0_3,c0_3,c0_6,c0_6,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_6,c0_3,c0_5,c0_5,c0_3,c0_3,c0_5,c0_7,c0_5] (by decide +kernel)
private theorem p0_87 : Group 0 0 (exceptions 0) [1114112,1048576,69648,69632,65808] 4 ((alphabet 0).drop 7) 70160 :=
  closeGroup [c0_3,c0_6,c0_3,c0_5,c0_5,c0_6,c0_5,c0_3,c0_5,c0_5,c0_5,c0_1,c0_5,c0_1] (by decide +kernel)
private theorem p0_85 : Group 0 0 (exceptions 0) [1114112,1048576,69648,69632] 5 ((alphabet 0).drop 7) 135968 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_86 p0_87
private theorem p0_88 : Group 0 0 (exceptions 0) [1114112,1048576,69648,69632,69632] 4 ((alphabet 0).drop 6) 66336 :=
  closeGroup [c0_3,c0_6,c0_3,c0_5,c0_6,c0_5] (by decide +kernel)
private theorem p0_84 : Group 0 0 (exceptions 0) [1114112,1048576,69648,69632] 5 ((alphabet 0).drop 6) 135968 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_85 p0_88
private theorem p0_80 : Group 0 0 (exceptions 0) [1114112,1048576,69648] 6 ((alphabet 0).drop 6) 205600 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_81 p0_84
private theorem p0_89 : Group 0 0 (exceptions 0) [1114112,1048576,69648,69648] 5 ((alphabet 0).drop 5) 135952 :=
  closeGroup [c0_3,c0_6,c0_6,c0_3,c0_6,c0_3,c0_5,c0_5,c0_6,c0_5,c0_3,c0_5,c0_5,c0_5,c0_1,c0_6,c0_5,c0_5,c0_1,c0_6,c0_6,c0_6,c0_5,c0_5,c0_6,c0_5] (by decide +kernel)
private theorem p0_79 : Group 0 0 (exceptions 0) [1114112,1048576,69648] 6 ((alphabet 0).drop 5) 205600 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_80 p0_89
private theorem p0_63 : Group 0 0 (exceptions 0) [1114112,1048576] 7 ((alphabet 0).drop 5) 275248 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_64 p0_79
private theorem p0_94 : Group 0 0 (exceptions 0) [1114112,1048576,69888] 6 ((alphabet 0).drop 8) 205360 :=
  closeGroup [c0_2,c0_2,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_5,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_5,c0_4,c0_3,c0_3,c0_5,c0_5,c0_3,c0_3,c0_5] (by decide +kernel)
private theorem p0_95 : Group 0 0 (exceptions 0) [1114112,1048576,69888,65808] 5 ((alphabet 0).drop 7) 139552 :=
  closeGroup [c0_3,c0_3,c0_3,c0_3,c0_5,c0_4,c0_3,c0_3,c0_5,c0_5,c0_4,c0_5,c0_3,c0_5,c0_4,c0_5,c0_4,c0_5,c0_5] (by decide +kernel)
private theorem p0_93 : Group 0 0 (exceptions 0) [1114112,1048576,69888] 6 ((alphabet 0).drop 7) 205360 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_94 p0_95
private theorem p0_98 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69632] 5 ((alphabet 0).drop 8) 135728 :=
  closeGroup [c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_6,c0_3,c0_5,c0_5,c0_3,c0_7,c0_3,c0_3,c0_5,c0_7,c0_5,c0_7] (by decide +kernel)
private theorem p0_99 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69632,65808] 4 ((alphabet 0).drop 7) 69920 :=
  closeGroup [c0_3,c0_3,c0_5,c0_7,c0_5,c0_3,c0_5,c0_5,c0_5,c0_1,c0_7,c0_5,c0_5,c0_1] (by decide +kernel)
private theorem p0_97 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69632] 5 ((alphabet 0).drop 7) 135728 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_98 p0_99
private theorem p0_100 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69632,69632] 4 ((alphabet 0).drop 6) 66096 :=
  closeGroup [c0_3,c0_3,c0_5,c0_7,c0_7,c0_5] (by decide +kernel)
private theorem p0_96 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69632] 5 ((alphabet 0).drop 6) 135728 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_97 p0_100
private theorem p0_92 : Group 0 0 (exceptions 0) [1114112,1048576,69888] 6 ((alphabet 0).drop 6) 205360 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_93 p0_96
private theorem p0_104 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69648] 5 ((alphabet 0).drop 8) 135712 :=
  closeGroup [c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_6,c0_3,c0_5,c0_5,c0_6,c0_5,c0_3,c0_3,c0_5,c0_7,c0_5,c0_3,c0_5,c0_5,c0_5,c0_1,c0_7,c0_5] (by decide +kernel)
private theorem p0_105 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69648,65808] 4 ((alphabet 0).drop 7) 69904 :=
  closeGroup [c0_3,c0_5,c0_5,c0_5,c0_1,c0_5,c0_1,c0_5,c0_1,c0_1] (by decide +kernel)
private theorem p0_103 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69648] 5 ((alphabet 0).drop 7) 135712 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_104 p0_105
private theorem p0_106 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69648,69632] 4 ((alphabet 0).drop 6) 66080 :=
  closeGroup [c0_3,c0_5,c0_6,c0_5,c0_7,c0_5,c0_5,c0_1] (by decide +kernel)
private theorem p0_102 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69648] 5 ((alphabet 0).drop 6) 135712 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_103 p0_106
private theorem p0_107 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69648,69648] 4 ((alphabet 0).drop 5) 66064 :=
  closeGroup [c0_6,c0_5,c0_5,c0_5,c0_1,c0_1] (by decide +kernel)
private theorem p0_101 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69648] 5 ((alphabet 0).drop 5) 135712 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_102 p0_107
private theorem p0_91 : Group 0 0 (exceptions 0) [1114112,1048576,69888] 6 ((alphabet 0).drop 5) 205360 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_92 p0_101
private theorem p0_109 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69888] 5 ((alphabet 0).drop 5) 135472 :=
  closeGroup [c0_3,c0_7,c0_3,c0_3,c0_5,c0_7,c0_5,c0_3,c0_5,c0_5,c0_5,c0_1,c0_7,c0_7,c0_5,c0_7,c0_5,c0_5,c0_1,c0_7,c0_7,c0_5,c0_7,c0_5,c0_7,c0_5,c0_5,c0_1,c0_5,c0_1] (by decide +kernel)
private theorem p0_110 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69888,69888] 4 ((alphabet 0).drop 4) 65584 :=
  closeGroup [c0_7,c0_5] (by decide +kernel)
private theorem p0_108 : Group 0 0 (exceptions 0) [1114112,1048576,69888,69888] 5 ((alphabet 0).drop 4) 135472 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_109 p0_110
private theorem p0_90 : Group 0 0 (exceptions 0) [1114112,1048576,69888] 6 ((alphabet 0).drop 4) 205360 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_91 p0_108
private theorem p0_62 : Group 0 0 (exceptions 0) [1114112,1048576] 7 ((alphabet 0).drop 4) 275248 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_63 p0_90
private theorem p0_116 : Group 0 0 (exceptions 0) [1114112,1048576,69904] 6 ((alphabet 0).drop 8) 205344 :=
  closeGroup [c0_2,c0_2,c0_2,c0_2,c0_5,c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_5,c0_3,c0_3,c0_3,c0_3,c0_5,c0_4,c0_3,c0_3,c0_5,c0_5,c0_4,c0_5,c0_3,c0_5,c0_4,c0_5] (by decide +kernel)
private theorem p0_117 : Group 0 0 (exceptions 0) [1114112,1048576,69904,65808] 5 ((alphabet 0).drop 7) 139536 :=
  closeGroup [c0_4,c0_3,c0_3,c0_5,c0_5,c0_4,c0_5,c0_4,c0_5,c0_5,c0_5] (by decide +kernel)
private theorem p0_115 : Group 0 0 (exceptions 0) [1114112,1048576,69904] 6 ((alphabet 0).drop 7) 205344 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_116 p0_117
private theorem p0_120 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69632] 5 ((alphabet 0).drop 8) 135712 :=
  closeGroup [c0_3,c0_3,c0_3,c0_3,c0_5,c0_3,c0_6,c0_3,c0_5,c0_5,c0_6,c0_5,c0_3,c0_3,c0_5,c0_7,c0_5,c0_3,c0_5,c0_5,c0_5,c0_1,c0_7,c0_5] (by decide +kernel)
private theorem p0_121 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69632,65808] 4 ((alphabet 0).drop 7) 69904 :=
  closeGroup [c0_3,c0_5,c0_5,c0_5,c0_1,c0_5,c0_1,c0_5,c0_1,c0_1] (by decide +kernel)
private theorem p0_119 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69632] 5 ((alphabet 0).drop 7) 135712 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_120 p0_121
private theorem p0_122 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69632,69632] 4 ((alphabet 0).drop 6) 66080 :=
  closeGroup [c0_3,c0_5,c0_6,c0_5,c0_7,c0_5,c0_5,c0_1] (by decide +kernel)
private theorem p0_118 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69632] 5 ((alphabet 0).drop 6) 135712 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_119 p0_122
private theorem p0_114 : Group 0 0 (exceptions 0) [1114112,1048576,69904] 6 ((alphabet 0).drop 6) 205344 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_115 p0_118
private theorem p0_123 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69648] 5 ((alphabet 0).drop 5) 135696 :=
  closeGroup [c0_3,c0_6,c0_3,c0_5,c0_5,c0_6,c0_5,c0_3,c0_5,c0_5,c0_5,c0_1,c0_5,c0_1,c0_5,c0_1,c0_5,c0_1,c0_1,c0_6,c0_5,c0_5,c0_5,c0_1,c0_1,c0_5,c0_1] (by decide +kernel)
private theorem p0_113 : Group 0 0 (exceptions 0) [1114112,1048576,69904] 6 ((alphabet 0).drop 5) 205344 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_114 p0_123
private theorem p0_125 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69888] 5 ((alphabet 0).drop 5) 135456 :=
  closeGroup [c0_3,c0_3,c0_5,c0_7,c0_5,c0_3,c0_5,c0_5,c0_5,c0_1,c0_5,c0_1,c0_7,c0_5,c0_5,c0_1,c0_5,c0_1,c0_1,c0_7,c0_5,c0_5,c0_1,c0_5,c0_1,c0_5,c0_1,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_126 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69888,69888] 4 ((alphabet 0).drop 4) 65568 :=
  closeGroup [c0_5,c0_1] (by decide +kernel)
private theorem p0_124 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69888] 5 ((alphabet 0).drop 4) 135456 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_125 p0_126
private theorem p0_112 : Group 0 0 (exceptions 0) [1114112,1048576,69904] 6 ((alphabet 0).drop 4) 205344 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_113 p0_124
private theorem p0_127 : Group 0 0 (exceptions 0) [1114112,1048576,69904,69904] 5 ((alphabet 0).drop 3) 135440 :=
  closeGroup [c0_3,c0_5,c0_5,c0_5,c0_1,c0_5,c0_1,c0_5,c0_1,c0_1,c0_1,c0_5,c0_1,c0_1,c0_1,c0_1,c0_1,c0_1,c0_1,c0_1,c0_1] (by decide +kernel)
private theorem p0_111 : Group 0 0 (exceptions 0) [1114112,1048576,69904] 6 ((alphabet 0).drop 3) 205344 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p0_112 p0_127
private theorem p0_61 : Group 0 0 (exceptions 0) [1114112,1048576] 7 ((alphabet 0).drop 3) 275248 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p0_62 p0_111
private theorem p0_60 : Group 0 0 (exceptions 0) [1114112,1048576] 7 ((alphabet 0).drop 2) 275248 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1048576 :: (alphabet 0).drop 3) 275248 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p0_61 L m
private theorem p0_58 : Group 0 0 (exceptions 0) [1114112] 8 ((alphabet 0).drop 2) 1323824 :=
  fork (a:=1048576) (tail:=(alphabet 0).drop 3) p0_59 p0_60
private theorem p0_128 : Group 0 0 (exceptions 0) [1114112,1048577] 7 ((alphabet 0).drop 1) 275247 :=
  closeGroup [] (by decide +kernel)
private theorem p0_57 : Group 0 0 (exceptions 0) [1114112] 8 ((alphabet 0).drop 1) 1323824 :=
  fork (a:=1048577) (tail:=(alphabet 0).drop 2) p0_58 p0_128
private theorem p0_138 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 9) 209712 :=
  closeGroup [c0_8,c0_8,c0_8,c0_8,c0_8,c0_9,c0_9,c0_9,c0_9,c0_9,c0_9,c0_9,c0_9,c0_9,c0_9,c0_9,c0_10,c0_10] (by decide +kernel)
private theorem p0_140 : Group 0 0 (exceptions 0) [1114112,1114112,65792] 6 ((alphabet 0).drop 9) 143920 :=
  closeGroup [c0_11,c0_11,c0_11,c0_11,c0_11,c0_11,c0_12,c0_12,c0_12,c0_12,c0_12,c0_12,c0_13,c0_13,c0_14,c0_14,c0_14,c0_13,c0_14,c0_13] (by decide +kernel)
private theorem p0_141 : Group 0 0 (exceptions 0) [1114112,1114112,65792,65792] 5 ((alphabet 0).drop 8) 78128 :=
  closeGroup [c0_11,c0_11,c0_11,c0_11,c0_11,c0_14,c0_14,c0_14,c0_13,c0_14,c0_13,c0_15,c0_15] (by decide +kernel)
private theorem p0_139 : Group 0 0 (exceptions 0) [1114112,1114112,65792] 6 ((alphabet 0).drop 8) 143920 :=
  fork (a:=65792) (tail:=(alphabet 0).drop 9) p0_140 p0_141
private theorem p0_137 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 8) 209712 :=
  fork (a:=65792) (tail:=(alphabet 0).drop 9) p0_138 p0_139
private theorem p0_143 : Group 0 0 (exceptions 0) [1114112,1114112,65808] 6 ((alphabet 0).drop 8) 143904 :=
  closeGroup [c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_16,c0_16,c0_16,c0_13,c0_16,c0_13,c0_10,c0_13,c0_16,c0_16,c0_16,c0_13,c0_16,c0_13,c0_17,c0_18,c0_18,c0_13,c0_13,c0_15,c0_13] (by decide +kernel)
private theorem p0_144 : Group 0 0 (exceptions 0) [1114112,1114112,65808,65808] 5 ((alphabet 0).drop 7) 78096 :=
  closeGroup [c0_17,c0_16,c0_16,c0_13,c0_13,c0_17,c0_13,c0_17,c0_13,c0_19] (by decide +kernel)
private theorem p0_142 : Group 0 0 (exceptions 0) [1114112,1114112,65808] 6 ((alphabet 0).drop 7) 143904 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_143 p0_144
private theorem p0_136 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 7) 209712 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_137 p0_142
private theorem p0_148 : Group 0 0 (exceptions 0) [1114112,1114112,69632] 6 ((alphabet 0).drop 9) 140080 :=
  closeGroup [c0_20,c0_20,c0_20,c0_20,c0_20,c0_20,c0_21,c0_21,c0_21,c0_21,c0_21,c0_21,c0_13,c0_13,c0_22,c0_22,c0_22,c0_13,c0_22,c0_13] (by decide +kernel)
private theorem p0_149 : Group 0 0 (exceptions 0) [1114112,1114112,69632,65792] 5 ((alphabet 0).drop 8) 74288 :=
  closeGroup [c0_23,c0_23,c0_23,c0_23,c0_23,c0_13,c0_23,c0_13,c0_18,c0_18,c0_18,c0_18,c0_18,c0_13,c0_18,c0_18,c0_13,c0_13,c0_13,c0_24,c0_25,c0_25,c0_13,c0_25,c0_25,c0_13] (by decide +kernel)
private theorem p0_147 : Group 0 0 (exceptions 0) [1114112,1114112,69632] 6 ((alphabet 0).drop 8) 140080 :=
  fork (a:=65792) (tail:=(alphabet 0).drop 9) p0_148 p0_149
private theorem p0_151 : Group 0 0 (exceptions 0) [1114112,1114112,69632,65808] 5 ((alphabet 0).drop 8) 74272 :=
  closeGroup [c0_16,c0_16,c0_16,c0_16,c0_16,c0_13,c0_16,c0_16,c0_13,c0_13,c0_13,c0_24,c0_18,c0_18,c0_18,c0_13,c0_13,c0_13,c0_13,c0_24,c0_18,c0_18,c0_13,c0_13,c0_18,c0_13,c0_13,c0_24] (by decide +kernel)
private theorem p0_152 : Group 0 0 (exceptions 0) [1114112,1114112,69632,65808,65808] 4 ((alphabet 0).drop 7) 8464 :=
  closeGroup [c0_18,c0_13,c0_13,c0_13,c0_24,c0_24] (by decide +kernel)
private theorem p0_150 : Group 0 0 (exceptions 0) [1114112,1114112,69632,65808] 5 ((alphabet 0).drop 7) 74272 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_151 p0_152
private theorem p0_146 : Group 0 0 (exceptions 0) [1114112,1114112,69632] 6 ((alphabet 0).drop 7) 140080 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_147 p0_150
private theorem p0_153 : Group 0 0 (exceptions 0) [1114112,1114112,69632,69632] 5 ((alphabet 0).drop 6) 70448 :=
  closeGroup [c0_20,c0_20,c0_20,c0_20,c0_20,c0_22,c0_22,c0_22,c0_13,c0_22,c0_13,c0_25,c0_25,c0_13,c0_25,c0_25,c0_13,c0_18,c0_13,c0_18,c0_13,c0_18,c0_13,c0_13,c0_24,c0_26,c0_26] (by decide +kernel)
private theorem p0_145 : Group 0 0 (exceptions 0) [1114112,1114112,69632] 6 ((alphabet 0).drop 6) 140080 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_146 p0_153
private theorem p0_135 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 6) 209712 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_136 p0_145
private theorem p0_158 : Group 0 0 (exceptions 0) [1114112,1114112,69648] 6 ((alphabet 0).drop 9) 140064 :=
  closeGroup [c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_16,c0_16,c0_16,c0_13,c0_16,c0_13,c0_10,c0_13] (by decide +kernel)
private theorem p0_159 : Group 0 0 (exceptions 0) [1114112,1114112,69648,65792] 5 ((alphabet 0).drop 8) 74272 :=
  closeGroup [c0_16,c0_16,c0_16,c0_16,c0_16,c0_13,c0_16,c0_16,c0_13,c0_13,c0_13,c0_24,c0_18,c0_18,c0_18,c0_13,c0_13,c0_13,c0_13,c0_24,c0_18,c0_18,c0_13,c0_13,c0_18,c0_13,c0_13,c0_24] (by decide +kernel)
private theorem p0_157 : Group 0 0 (exceptions 0) [1114112,1114112,69648] 6 ((alphabet 0).drop 8) 140064 :=
  fork (a:=65792) (tail:=(alphabet 0).drop 9) p0_158 p0_159
private theorem p0_160 : Group 0 0 (exceptions 0) [1114112,1114112,69648,65808] 5 ((alphabet 0).drop 7) 74256 :=
  closeGroup [c0_16,c0_16,c0_16,c0_13,c0_13,c0_13,c0_13,c0_24,c0_18,c0_13,c0_24,c0_18,c0_13,c0_13,c0_13,c0_24,c0_24,c0_13,c0_24] (by decide +kernel)
private theorem p0_156 : Group 0 0 (exceptions 0) [1114112,1114112,69648] 6 ((alphabet 0).drop 7) 140064 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_157 p0_160
private theorem p0_161 : Group 0 0 (exceptions 0) [1114112,1114112,69648,69632] 5 ((alphabet 0).drop 6) 70432 :=
  closeGroup [c0_16,c0_16,c0_16,c0_13,c0_16,c0_13,c0_18,c0_27,c0_18,c0_13,c0_13,c0_18,c0_13,c0_18,c0_13,c0_18,c0_13,c0_13,c0_24,c0_18,c0_13,c0_13,c0_13,c0_24,c0_24,c0_26,c0_13] (by decide +kernel)
private theorem p0_155 : Group 0 0 (exceptions 0) [1114112,1114112,69648] 6 ((alphabet 0).drop 6) 140064 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_156 p0_161
private theorem p0_162 : Group 0 0 (exceptions 0) [1114112,1114112,69648,69648] 5 ((alphabet 0).drop 5) 70416 :=
  closeGroup [c0_16,c0_27,c0_16,c0_13,c0_13,c0_27,c0_13,c0_18,c0_13,c0_13,c0_13,c0_24,c0_24,c0_13,c0_24,c0_27,c0_13,c0_28] (by decide +kernel)
private theorem p0_154 : Group 0 0 (exceptions 0) [1114112,1114112,69648] 6 ((alphabet 0).drop 5) 140064 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_155 p0_162
private theorem p0_134 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 5) 209712 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_135 p0_154
private theorem p0_168 : Group 0 0 (exceptions 0) [1114112,1114112,69888] 6 ((alphabet 0).drop 9) 139824 :=
  closeGroup [c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_16,c0_16,c0_16,c0_16,c0_16,c0_13,c0_16,c0_16,c0_13,c0_13,c0_13,c0_24,c0_18,c0_18,c0_18,c0_13,c0_13,c0_13,c0_13,c0_24] (by decide +kernel)
private theorem p0_169 : Group 0 0 (exceptions 0) [1114112,1114112,69888,65792] 5 ((alphabet 0).drop 8) 74032 :=
  closeGroup [c0_16,c0_16,c0_13,c0_16,c0_16,c0_13,c0_18,c0_18,c0_13,c0_13,c0_18,c0_13,c0_13,c0_24,c0_15,c0_13] (by decide +kernel)
private theorem p0_167 : Group 0 0 (exceptions 0) [1114112,1114112,69888] 6 ((alphabet 0).drop 8) 139824 :=
  fork (a:=65792) (tail:=(alphabet 0).drop 9) p0_168 p0_169
private theorem p0_170 : Group 0 0 (exceptions 0) [1114112,1114112,69888,65808] 5 ((alphabet 0).drop 7) 74016 :=
  closeGroup [c0_16,c0_16,c0_13,c0_13,c0_16,c0_13,c0_13,c0_24,c0_18,c0_13,c0_13,c0_13,c0_24,c0_24,c0_18,c0_13,c0_24,c0_13,c0_24] (by decide +kernel)
private theorem p0_166 : Group 0 0 (exceptions 0) [1114112,1114112,69888] 6 ((alphabet 0).drop 7) 139824 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_167 p0_170
private theorem p0_171 : Group 0 0 (exceptions 0) [1114112,1114112,69888,69632] 5 ((alphabet 0).drop 6) 70192 :=
  closeGroup [c0_16,c0_16,c0_13,c0_16,c0_16,c0_13,c0_18,c0_13,c0_18,c0_13,c0_18,c0_13,c0_13,c0_24,c0_18,c0_18,c0_13,c0_29,c0_13,c0_18,c0_13,c0_13,c0_24,c0_13,c0_24,c0_26,c0_13] (by decide +kernel)
private theorem p0_165 : Group 0 0 (exceptions 0) [1114112,1114112,69888] 6 ((alphabet 0).drop 6) 139824 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_166 p0_171
private theorem p0_172 : Group 0 0 (exceptions 0) [1114112,1114112,69888,69648] 5 ((alphabet 0).drop 5) 70176 :=
  closeGroup [c0_16,c0_13,c0_16,c0_13,c0_16,c0_13,c0_13,c0_24,c0_18,c0_13,c0_13,c0_13,c0_24,c0_24,c0_18,c0_13,c0_13,c0_24,c0_13,c0_24,c0_13,c0_24,c0_24,c0_24,c0_24,c0_18,c0_13,c0_24,c0_13,c0_24] (by decide +kernel)
private theorem p0_164 : Group 0 0 (exceptions 0) [1114112,1114112,69888] 6 ((alphabet 0).drop 5) 139824 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_165 p0_172
private theorem p0_173 : Group 0 0 (exceptions 0) [1114112,1114112,69888,69888] 5 ((alphabet 0).drop 4) 69936 :=
  closeGroup [c0_16,c0_16,c0_13,c0_29,c0_13,c0_18,c0_13,c0_13,c0_24,c0_13,c0_24,c0_29,c0_13,c0_13,c0_24,c0_29,c0_13,c0_13,c0_24,c0_30] (by decide +kernel)
private theorem p0_163 : Group 0 0 (exceptions 0) [1114112,1114112,69888] 6 ((alphabet 0).drop 4) 139824 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_164 p0_173
private theorem p0_133 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 4) 209712 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_134 p0_163
private theorem p0_180 : Group 0 0 (exceptions 0) [1114112,1114112,69904] 6 ((alphabet 0).drop 9) 139808 :=
  closeGroup [c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_8,c0_24,c0_16,c0_16,c0_16,c0_13,c0_13,c0_13,c0_13,c0_24,c0_10,c0_13,c0_24] (by decide +kernel)
private theorem p0_181 : Group 0 0 (exceptions 0) [1114112,1114112,69904,65792] 5 ((alphabet 0).drop 8) 74016 :=
  closeGroup [c0_16,c0_16,c0_13,c0_13,c0_16,c0_13,c0_13,c0_24,c0_18,c0_13,c0_13,c0_13,c0_24,c0_24,c0_15,c0_13,c0_24] (by decide +kernel)
private theorem p0_179 : Group 0 0 (exceptions 0) [1114112,1114112,69904] 6 ((alphabet 0).drop 8) 139808 :=
  fork (a:=65792) (tail:=(alphabet 0).drop 9) p0_180 p0_181
private theorem p0_182 : Group 0 0 (exceptions 0) [1114112,1114112,69904,65808] 5 ((alphabet 0).drop 7) 74000 :=
  closeGroup [c0_16,c0_13,c0_13,c0_13,c0_24,c0_24,c0_13,c0_24,c0_13,c0_24,c0_24] (by decide +kernel)
private theorem p0_178 : Group 0 0 (exceptions 0) [1114112,1114112,69904] 6 ((alphabet 0).drop 7) 139808 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p0_179 p0_182
private theorem p0_183 : Group 0 0 (exceptions 0) [1114112,1114112,69904,69632] 5 ((alphabet 0).drop 6) 70176 :=
  closeGroup [c0_16,c0_13,c0_16,c0_13,c0_16,c0_13,c0_13,c0_24,c0_18,c0_13,c0_13,c0_13,c0_24,c0_24,c0_18,c0_13,c0_13,c0_24,c0_13,c0_24,c0_13,c0_24,c0_24,c0_24,c0_24,c0_26,c0_13,c0_24] (by decide +kernel)
private theorem p0_177 : Group 0 0 (exceptions 0) [1114112,1114112,69904] 6 ((alphabet 0).drop 6) 139808 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p0_178 p0_183
private theorem p0_184 : Group 0 0 (exceptions 0) [1114112,1114112,69904,69648] 5 ((alphabet 0).drop 5) 70160 :=
  closeGroup [c0_16,c0_13,c0_13,c0_13,c0_24,c0_24,c0_13,c0_24,c0_13,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24,c0_13,c0_24,c0_24] (by decide +kernel)
private theorem p0_176 : Group 0 0 (exceptions 0) [1114112,1114112,69904] 6 ((alphabet 0).drop 5) 139808 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p0_177 p0_184
private theorem p0_185 : Group 0 0 (exceptions 0) [1114112,1114112,69904,69888] 5 ((alphabet 0).drop 4) 69920 :=
  closeGroup [c0_16,c0_13,c0_13,c0_24,c0_13,c0_24,c0_13,c0_24,c0_24,c0_24,c0_24,c0_13,c0_24,c0_24,c0_24,c0_13,c0_24,c0_24,c0_24,c0_24] (by decide +kernel)
private theorem p0_175 : Group 0 0 (exceptions 0) [1114112,1114112,69904] 6 ((alphabet 0).drop 4) 139808 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p0_176 p0_185
private theorem p0_186 : Group 0 0 (exceptions 0) [1114112,1114112,69904,69904] 5 ((alphabet 0).drop 3) 69904 :=
  closeGroup [c0_13,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24,c0_24] (by decide +kernel)
private theorem p0_174 : Group 0 0 (exceptions 0) [1114112,1114112,69904] 6 ((alphabet 0).drop 3) 139808 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p0_175 p0_186
private theorem p0_132 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 3) 209712 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p0_133 p0_174
private theorem p0_131 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 2) 209712 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1048576 :: (alphabet 0).drop 3) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p0_132 L m
private theorem p0_130 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 1) 209712 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1048577 :: (alphabet 0).drop 2) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p0_131 L m
private theorem p0_129 : Group 0 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 0).drop 0) 209712 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1114112 :: (alphabet 0).drop 1) 209712 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p0_130 L m
private theorem p0_56 : Group 0 0 (exceptions 0) [1114112] 8 ((alphabet 0).drop 0) 1323824 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 1) p0_57 p0_129
private theorem p0_1 : Group 0 0 (exceptions 0) [] 9 ((alphabet 0).drop 0) 2437936 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 1) p0_2 p0_56
private theorem pos0 : Possible 0 0 → Group 0 0 (exceptions 0) [] 9 (alphabet 0) (columns (row 0 0) (digit 0)) := by
  intro _
  have h : columns (row 0 0) (digit 0)=2437936 := by decide +kernel
  rw [h]; exact p0_1
private theorem pos1 : Possible 0 1 → Group 0 1 (exceptions 1) [] 9 (alphabet 0) (columns (row 0 1) (digit 1)) :=
  fun h => False.elim ((by decide +kernel : ¬Possible 0 1) h)
private theorem pos2 : Possible 0 2 → Group 0 2 (exceptions 2) [] 9 (alphabet 0) (columns (row 0 2) (digit 2)) :=
  fun h => False.elim ((by decide +kernel : ¬Possible 0 2) h)
private theorem pos3 : Possible 0 3 → Group 0 3 (exceptions 3) [] 9 (alphabet 0) (columns (row 0 3) (digit 3)) :=
  fun h => False.elim ((by decide +kernel : ¬Possible 0 3) h)
private theorem pos4 : Possible 0 4 → Group 0 4 (exceptions 4) [] 9 (alphabet 0) (columns (row 0 4) (digit 4)) :=
  fun h => False.elim ((by decide +kernel : ¬Possible 0 4) h)
private def c5_0 : Palette := (30,[1048576])
private def c5_1 : Palette := (30,[0,1048576])
private def c5_2 : Palette := (30,[1048576,1114112])
private def c5_3 : Palette := (30,[4096,1048576])
private def c5_4 : Palette := (30,[0,1048576,1114112])
private def c5_5 : Palette := (30,[256,1048576])
private def c5_6 : Palette := (30,[16,1048576])
private def c5_7 : Palette := (14,[65536,1048576,1114112])
private def c5_8 : Palette := (14,[65536,1114112])
private def c5_9 : Palette := (14,[65536,65552,1114112])
private def c5_10 : Palette := (14,[65536,65792,1114112])
private def c5_11 : Palette := (14,[65536,65552,65792,1114112])
private def c5_12 : Palette := (14,[65552,65792,1114112])
private def c5_13 : Palette := (30,[65536,1114112])
private def c5_14 : Palette := (30,[4096])
private def c5_15 : Palette := (14,[65536,69632,1114112])
private def c5_16 : Palette := (14,[65536,65552,69632,1114112])
private def c5_17 : Palette := (14,[65552,69632,1114112])
private def c5_18 : Palette := (14,[65536,65792,69632,1114112])
private def c5_19 : Palette := (30,[0,1114112])
private def c5_20 : Palette := (30,[1114112])
private def c5_21 : Palette := (14,[65792,69632,1114112])
private def c5_22 : Palette := (30,[0])
private def c5_23 : Palette := (14,[69632,1114112])
private def c5_24 : Palette := (14,[65792,1114112])
private def c5_25 : Palette := (30,[256])
private def c5_26 : Palette := (14,[65552,1114112])
private def c5_27 : Palette := (30,[16])
private theorem p5_4 : Group 0 5 (exceptions 5) [] 9 ((alphabet 0).drop 3) 2503472 :=
  closeGroup [] (by decide +kernel)
private theorem p5_6 : Group 0 5 (exceptions 5) [1048576] 8 ((alphabet 0).drop 3) 1454896 :=
  closeGroup [] (by decide +kernel)
private theorem p5_11 : Group 0 5 (exceptions 5) [1048576,1048576] 7 ((alphabet 0).drop 6) 406320 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1] (by decide +kernel)
private theorem p5_12 : Group 0 5 (exceptions 5) [1048576,1048576,69648] 6 ((alphabet 0).drop 5) 336672 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_0,c5_1] (by decide +kernel)
private theorem p5_10 : Group 0 5 (exceptions 5) [1048576,1048576] 7 ((alphabet 0).drop 5) 406320 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_11 p5_12
private theorem p5_15 : Group 0 5 (exceptions 5) [1048576,1048576,69888] 6 ((alphabet 0).drop 6) 336432 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1] (by decide +kernel)
private theorem p5_16 : Group 0 5 (exceptions 5) [1048576,1048576,69888,69648] 5 ((alphabet 0).drop 5) 266784 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_1,c5_0,c5_0,c5_0,c5_1,c5_0,c5_1] (by decide +kernel)
private theorem p5_14 : Group 0 5 (exceptions 5) [1048576,1048576,69888] 6 ((alphabet 0).drop 5) 336432 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_15 p5_16
private theorem p5_17 : Group 0 5 (exceptions 5) [1048576,1048576,69888,69888] 5 ((alphabet 0).drop 4) 266544 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_0,c5_0,c5_0,c5_1,c5_0,c5_1,c5_0,c5_1] (by decide +kernel)
private theorem p5_13 : Group 0 5 (exceptions 5) [1048576,1048576,69888] 6 ((alphabet 0).drop 4) 336432 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_14 p5_17
private theorem p5_9 : Group 0 5 (exceptions 5) [1048576,1048576] 7 ((alphabet 0).drop 4) 406320 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_10 p5_13
private theorem p5_21 : Group 0 5 (exceptions 5) [1048576,1048576,69904] 6 ((alphabet 0).drop 6) 336416 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_1] (by decide +kernel)
private theorem p5_22 : Group 0 5 (exceptions 5) [1048576,1048576,69904,69648] 5 ((alphabet 0).drop 5) 266768 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_0,c5_1,c5_0,c5_1] (by decide +kernel)
private theorem p5_20 : Group 0 5 (exceptions 5) [1048576,1048576,69904] 6 ((alphabet 0).drop 5) 336416 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_21 p5_22
private theorem p5_23 : Group 0 5 (exceptions 5) [1048576,1048576,69904,69888] 5 ((alphabet 0).drop 4) 266528 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_0,c5_1,c5_0,c5_0,c5_0,c5_1,c5_1,c5_0,c5_1] (by decide +kernel)
private theorem p5_19 : Group 0 5 (exceptions 5) [1048576,1048576,69904] 6 ((alphabet 0).drop 4) 336416 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_20 p5_23
private theorem p5_24 : Group 0 5 (exceptions 5) [1048576,1048576,69904,69904] 5 ((alphabet 0).drop 3) 266512 :=
  closeGroup [c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_0,c5_1,c5_1,c5_0,c5_1,c5_0,c5_1,c5_1] (by decide +kernel)
private theorem p5_18 : Group 0 5 (exceptions 5) [1048576,1048576,69904] 6 ((alphabet 0).drop 3) 336416 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p5_19 p5_24
private theorem p5_8 : Group 0 5 (exceptions 5) [1048576,1048576] 7 ((alphabet 0).drop 3) 406320 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p5_9 p5_18
private theorem p5_7 : Group 0 5 (exceptions 5) [1048576,1048576] 7 ((alphabet 0).drop 2) 406320 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1048576 :: (alphabet 0).drop 3) 406320 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p5_8 L m
private theorem p5_5 : Group 0 5 (exceptions 5) [1048576] 8 ((alphabet 0).drop 2) 1454896 :=
  fork (a:=1048576) (tail:=(alphabet 0).drop 3) p5_6 p5_7
private theorem p5_3 : Group 0 5 (exceptions 5) [] 9 ((alphabet 0).drop 2) 2503472 :=
  fork (a:=1048576) (tail:=(alphabet 0).drop 3) p5_4 p5_5
private theorem p5_26 : Group 0 5 (exceptions 5) [1048577] 8 ((alphabet 0).drop 2) 1454895 :=
  closeGroup [] (by decide +kernel)
private theorem p5_27 : Group 0 5 (exceptions 5) [1048577,1048577] 7 ((alphabet 0).drop 1) 406318 :=
  closeGroup [] (by decide +kernel)
private theorem p5_25 : Group 0 5 (exceptions 5) [1048577] 8 ((alphabet 0).drop 1) 1454895 :=
  fork (a:=1048577) (tail:=(alphabet 0).drop 2) p5_26 p5_27
private theorem p5_2 : Group 0 5 (exceptions 5) [] 9 ((alphabet 0).drop 1) 2503472 :=
  fork (a:=1048577) (tail:=(alphabet 0).drop 2) p5_3 p5_25
private theorem p5_31 : Group 0 5 (exceptions 5) [1114112] 8 ((alphabet 0).drop 3) 1389360 :=
  closeGroup [] (by decide +kernel)
private theorem p5_37 : Group 0 5 (exceptions 5) [1114112,1048576] 7 ((alphabet 0).drop 7) 340784 :=
  closeGroup [] (by decide +kernel)
private theorem p5_39 : Group 0 5 (exceptions 5) [1114112,1048576,69632] 6 ((alphabet 0).drop 7) 271152 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_3,c5_3] (by decide +kernel)
private theorem p5_41 : Group 0 5 (exceptions 5) [1114112,1048576,69632,69632] 5 ((alphabet 0).drop 7) 201520 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_4,c5_4] (by decide +kernel)
private theorem p5_42 : Group 0 5 (exceptions 5) [1114112,1048576,69632,69632,69632] 4 ((alphabet 0).drop 6) 131888 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_4] (by decide +kernel)
private theorem p5_40 : Group 0 5 (exceptions 5) [1114112,1048576,69632,69632] 5 ((alphabet 0).drop 6) 201520 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_41 p5_42
private theorem p5_38 : Group 0 5 (exceptions 5) [1114112,1048576,69632] 6 ((alphabet 0).drop 6) 271152 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_39 p5_40
private theorem p5_36 : Group 0 5 (exceptions 5) [1114112,1048576] 7 ((alphabet 0).drop 6) 340784 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_37 p5_38
private theorem p5_45 : Group 0 5 (exceptions 5) [1114112,1048576,69648] 6 ((alphabet 0).drop 7) 271136 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_3,c5_2,c5_3] (by decide +kernel)
private theorem p5_47 : Group 0 5 (exceptions 5) [1114112,1048576,69648,69632] 5 ((alphabet 0).drop 7) 201504 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_4,c5_2,c5_4,c5_4] (by decide +kernel)
private theorem p5_48 : Group 0 5 (exceptions 5) [1114112,1048576,69648,69632,69632] 4 ((alphabet 0).drop 6) 131872 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_5,c5_2,c5_4,c5_4] (by decide +kernel)
private theorem p5_46 : Group 0 5 (exceptions 5) [1114112,1048576,69648,69632] 5 ((alphabet 0).drop 6) 201504 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_47 p5_48
private theorem p5_44 : Group 0 5 (exceptions 5) [1114112,1048576,69648] 6 ((alphabet 0).drop 6) 271136 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_45 p5_46
private theorem p5_49 : Group 0 5 (exceptions 5) [1114112,1048576,69648,69648] 5 ((alphabet 0).drop 5) 201488 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_4,c5_2,c5_2,c5_4,c5_4,c5_2,c5_5,c5_2,c5_4,c5_5,c5_4,c5_5,c5_4] (by decide +kernel)
private theorem p5_43 : Group 0 5 (exceptions 5) [1114112,1048576,69648] 6 ((alphabet 0).drop 5) 271136 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_44 p5_49
private theorem p5_35 : Group 0 5 (exceptions 5) [1114112,1048576] 7 ((alphabet 0).drop 5) 340784 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_36 p5_43
private theorem p5_53 : Group 0 5 (exceptions 5) [1114112,1048576,69888] 6 ((alphabet 0).drop 7) 270896 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_3,c5_2,c5_3] (by decide +kernel)
private theorem p5_55 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69632] 5 ((alphabet 0).drop 7) 201264 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_2,c5_4,c5_2,c5_4,c5_4] (by decide +kernel)
private theorem p5_56 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69632,69632] 4 ((alphabet 0).drop 6) 131632 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_6,c5_4] (by decide +kernel)
private theorem p5_54 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69632] 5 ((alphabet 0).drop 6) 201264 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_55 p5_56
private theorem p5_52 : Group 0 5 (exceptions 5) [1114112,1048576,69888] 6 ((alphabet 0).drop 6) 270896 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_53 p5_54
private theorem p5_59 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69648] 5 ((alphabet 0).drop 7) 201248 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_2,c5_4,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_4,c5_4,c5_4] (by decide +kernel)
private theorem p5_60 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69648,69632] 4 ((alphabet 0).drop 6) 131616 :=
  closeGroup [c5_2,c5_2,c5_5,c5_2,c5_2,c5_4,c5_6,c5_2,c5_4,c5_4,c5_4,c5_1] (by decide +kernel)
private theorem p5_58 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69648] 5 ((alphabet 0).drop 6) 201248 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_59 p5_60
private theorem p5_61 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69648,69648] 4 ((alphabet 0).drop 5) 131600 :=
  closeGroup [c5_2,c5_5,c5_2,c5_4,c5_4,c5_4,c5_4,c5_1] (by decide +kernel)
private theorem p5_57 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69648] 5 ((alphabet 0).drop 5) 201248 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_58 p5_61
private theorem p5_51 : Group 0 5 (exceptions 5) [1114112,1048576,69888] 6 ((alphabet 0).drop 5) 270896 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_52 p5_57
private theorem p5_63 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69888] 5 ((alphabet 0).drop 5) 201008 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_2,c5_4,c5_2,c5_2,c5_4,c5_4,c5_2,c5_2,c5_4,c5_6,c5_6,c5_4,c5_2,c5_2,c5_4,c5_4,c5_6,c5_4,c5_4,c5_1] (by decide +kernel)
private theorem p5_64 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69888,69888] 4 ((alphabet 0).drop 4) 131120 :=
  closeGroup [c5_6,c5_4] (by decide +kernel)
private theorem p5_62 : Group 0 5 (exceptions 5) [1114112,1048576,69888,69888] 5 ((alphabet 0).drop 4) 201008 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_63 p5_64
private theorem p5_50 : Group 0 5 (exceptions 5) [1114112,1048576,69888] 6 ((alphabet 0).drop 4) 270896 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_51 p5_62
private theorem p5_34 : Group 0 5 (exceptions 5) [1114112,1048576] 7 ((alphabet 0).drop 4) 340784 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_35 p5_50
private theorem p5_69 : Group 0 5 (exceptions 5) [1114112,1048576,69904] 6 ((alphabet 0).drop 7) 270880 :=
  closeGroup [c5_7,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_3,c5_2,c5_2,c5_2,c5_2,c5_3,c5_3] (by decide +kernel)
private theorem p5_71 : Group 0 5 (exceptions 5) [1114112,1048576,69904,69632] 5 ((alphabet 0).drop 7) 201248 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_2,c5_4,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_4,c5_4,c5_4] (by decide +kernel)
private theorem p5_72 : Group 0 5 (exceptions 5) [1114112,1048576,69904,69632,69632] 4 ((alphabet 0).drop 6) 131616 :=
  closeGroup [c5_2,c5_2,c5_5,c5_2,c5_2,c5_4,c5_6,c5_2,c5_4,c5_4,c5_4,c5_1] (by decide +kernel)
private theorem p5_70 : Group 0 5 (exceptions 5) [1114112,1048576,69904,69632] 5 ((alphabet 0).drop 6) 201248 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_71 p5_72
private theorem p5_68 : Group 0 5 (exceptions 5) [1114112,1048576,69904] 6 ((alphabet 0).drop 6) 270880 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_69 p5_70
private theorem p5_73 : Group 0 5 (exceptions 5) [1114112,1048576,69904,69648] 5 ((alphabet 0).drop 5) 201232 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_4,c5_4,c5_2,c5_4,c5_4,c5_2,c5_5,c5_2,c5_4,c5_4,c5_4,c5_4,c5_1,c5_5,c5_4,c5_1] (by decide +kernel)
private theorem p5_67 : Group 0 5 (exceptions 5) [1114112,1048576,69904] 6 ((alphabet 0).drop 5) 270880 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_68 p5_73
private theorem p5_75 : Group 0 5 (exceptions 5) [1114112,1048576,69904,69888] 5 ((alphabet 0).drop 5) 200992 :=
  closeGroup [c5_2,c5_2,c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_2,c5_4,c5_4,c5_2,c5_4,c5_4,c5_2,c5_2,c5_4,c5_4,c5_6,c5_4,c5_4,c5_1,c5_2,c5_4,c5_4,c5_4,c5_1,c5_1] (by decide +kernel)
private theorem p5_76 : Group 0 5 (exceptions 5) [1114112,1048576,69904,69888,69888] 4 ((alphabet 0).drop 4) 131104 :=
  closeGroup [c5_6,c5_4,c5_1] (by decide +kernel)
private theorem p5_74 : Group 0 5 (exceptions 5) [1114112,1048576,69904,69888] 5 ((alphabet 0).drop 4) 200992 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_75 p5_76
private theorem p5_66 : Group 0 5 (exceptions 5) [1114112,1048576,69904] 6 ((alphabet 0).drop 4) 270880 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_67 p5_74
private theorem p5_77 : Group 0 5 (exceptions 5) [1114112,1048576,69904,69904] 5 ((alphabet 0).drop 3) 200976 :=
  closeGroup [c5_2,c5_2,c5_2,c5_4,c5_2,c5_4,c5_2,c5_4,c5_4,c5_4,c5_2,c5_4,c5_4,c5_4,c5_1,c5_1,c5_4,c5_1,c5_4,c5_1,c5_1] (by decide +kernel)
private theorem p5_65 : Group 0 5 (exceptions 5) [1114112,1048576,69904] 6 ((alphabet 0).drop 3) 270880 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p5_66 p5_77
private theorem p5_33 : Group 0 5 (exceptions 5) [1114112,1048576] 7 ((alphabet 0).drop 3) 340784 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p5_34 p5_65
private theorem p5_32 : Group 0 5 (exceptions 5) [1114112,1048576] 7 ((alphabet 0).drop 2) 340784 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1048576 :: (alphabet 0).drop 3) 340784 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p5_33 L m
private theorem p5_30 : Group 0 5 (exceptions 5) [1114112] 8 ((alphabet 0).drop 2) 1389360 :=
  fork (a:=1048576) (tail:=(alphabet 0).drop 3) p5_31 p5_32
private theorem p5_78 : Group 0 5 (exceptions 5) [1114112,1048577] 7 ((alphabet 0).drop 1) 340783 :=
  closeGroup [] (by decide +kernel)
private theorem p5_29 : Group 0 5 (exceptions 5) [1114112] 8 ((alphabet 0).drop 1) 1389360 :=
  fork (a:=1048577) (tail:=(alphabet 0).drop 2) p5_30 p5_78
private theorem p5_87 : Group 0 5 (exceptions 5) [1114112,1114112] 7 ((alphabet 0).drop 8) 275248 :=
  closeGroup [c5_8,c5_9,c5_9,c5_9,c5_10,c5_11,c5_11,c5_11,c5_11,c5_12,c5_10,c5_11,c5_11,c5_12,c5_12,c5_10,c5_12] (by decide +kernel)
private theorem p5_88 : Group 0 5 (exceptions 5) [1114112,1114112,65808] 6 ((alphabet 0).drop 7) 209440 :=
  closeGroup [c5_8,c5_8,c5_9,c5_9,c5_9,c5_10,c5_10,c5_11,c5_11,c5_12,c5_10,c5_12,c5_8,c5_8,c5_13,c5_13,c5_14,c5_14] (by decide +kernel)
private theorem p5_86 : Group 0 5 (exceptions 5) [1114112,1114112] 7 ((alphabet 0).drop 7) 275248 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_87 p5_88
private theorem p5_91 : Group 0 5 (exceptions 5) [1114112,1114112,69632] 6 ((alphabet 0).drop 8) 205616 :=
  closeGroup [c5_15,c5_16,c5_16,c5_16,c5_16,c5_17,c5_18,c5_18,c5_13,c5_13,c5_13,c5_13,c5_19,c5_20,c5_20,c5_20,c5_20,c5_19,c5_18,c5_18,c5_20,c5_20,c5_20,c5_20,c5_19,c5_21] (by decide +kernel)
private theorem p5_93 : Group 0 5 (exceptions 5) [1114112,1114112,69632,65808] 5 ((alphabet 0).drop 8) 139808 :=
  closeGroup [c5_15,c5_15,c5_15,c5_15,c5_19,c5_13,c5_13,c5_13,c5_13,c5_19,c5_20,c5_19,c5_13,c5_13,c5_13,c5_13,c5_19,c5_20,c5_20,c5_20,c5_19,c5_19,c5_20,c5_19] (by decide +kernel)
private theorem p5_94 : Group 0 5 (exceptions 5) [1114112,1114112,69632,65808,65808] 4 ((alphabet 0).drop 7) 74000 :=
  closeGroup [c5_13,c5_13,c5_13,c5_19,c5_19,c5_20,c5_19,c5_20,c5_19,c5_19] (by decide +kernel)
private theorem p5_92 : Group 0 5 (exceptions 5) [1114112,1114112,69632,65808] 5 ((alphabet 0).drop 7) 139808 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_93 p5_94
private theorem p5_90 : Group 0 5 (exceptions 5) [1114112,1114112,69632] 6 ((alphabet 0).drop 7) 205616 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_91 p5_92
private theorem p5_97 : Group 0 5 (exceptions 5) [1114112,1114112,69632,69632] 5 ((alphabet 0).drop 8) 135984 :=
  closeGroup [c5_15,c5_16,c5_16,c5_17,c5_17,c5_18,c5_18,c5_20,c5_20,c5_20,c5_20,c5_19,c5_21,c5_21] (by decide +kernel)
private theorem p5_98 : Group 0 5 (exceptions 5) [1114112,1114112,69632,69632,65808] 4 ((alphabet 0).drop 7) 70176 :=
  closeGroup [c5_15,c5_15,c5_15,c5_15,c5_19,c5_20,c5_20,c5_20,c5_19,c5_19,c5_20,c5_20,c5_19,c5_20,c5_19,c5_20,c5_19,c5_19,c5_19,c5_22] (by decide +kernel)
private theorem p5_96 : Group 0 5 (exceptions 5) [1114112,1114112,69632,69632] 5 ((alphabet 0).drop 7) 135984 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_97 p5_98
private theorem p5_99 : Group 0 5 (exceptions 5) [1114112,1114112,69632,69632,69632] 4 ((alphabet 0).drop 6) 66352 :=
  closeGroup [c5_15,c5_17,c5_21,c5_23,c5_19] (by decide +kernel)
private theorem p5_95 : Group 0 5 (exceptions 5) [1114112,1114112,69632,69632] 5 ((alphabet 0).drop 6) 135984 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_96 p5_99
private theorem p5_89 : Group 0 5 (exceptions 5) [1114112,1114112,69632] 6 ((alphabet 0).drop 6) 205616 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_90 p5_95
private theorem p5_85 : Group 0 5 (exceptions 5) [1114112,1114112] 7 ((alphabet 0).drop 6) 275248 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_86 p5_89
private theorem p5_103 : Group 0 5 (exceptions 5) [1114112,1114112,69648] 6 ((alphabet 0).drop 8) 205600 :=
  closeGroup [c5_8,c5_8,c5_9,c5_9,c5_9,c5_10,c5_10,c5_10,c5_10,c5_19,c5_13,c5_13,c5_13,c5_13,c5_19,c5_20,c5_19,c5_10,c5_10,c5_10,c5_10,c5_19,c5_20,c5_20,c5_20,c5_19,c5_19,c5_24,c5_19] (by decide +kernel)
private theorem p5_104 : Group 0 5 (exceptions 5) [1114112,1114112,69648,65808] 5 ((alphabet 0).drop 7) 139792 :=
  closeGroup [c5_8,c5_8,c5_8,c5_8,c5_19,c5_13,c5_19,c5_13,c5_13,c5_13,c5_19,c5_19,c5_20,c5_19,c5_20,c5_19,c5_13,c5_19,c5_19] (by decide +kernel)
private theorem p5_102 : Group 0 5 (exceptions 5) [1114112,1114112,69648] 6 ((alphabet 0).drop 7) 205600 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_103 p5_104
private theorem p5_107 : Group 0 5 (exceptions 5) [1114112,1114112,69648,69632] 5 ((alphabet 0).drop 8) 135968 :=
  closeGroup [c5_15,c5_15,c5_16,c5_16,c5_17,c5_13,c5_13,c5_13,c5_13,c5_19,c5_20,c5_20,c5_20,c5_19,c5_19,c5_20,c5_20,c5_19,c5_20,c5_19] (by decide +kernel)
private theorem p5_108 : Group 0 5 (exceptions 5) [1114112,1114112,69648,69632,65808] 4 ((alphabet 0).drop 7) 70160 :=
  closeGroup [c5_13,c5_13,c5_13,c5_19,c5_19,c5_20,c5_19,c5_20,c5_19,c5_19,c5_19,c5_22,c5_19,c5_22] (by decide +kernel)
private theorem p5_106 : Group 0 5 (exceptions 5) [1114112,1114112,69648,69632] 5 ((alphabet 0).drop 7) 135968 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_107 p5_108
private theorem p5_109 : Group 0 5 (exceptions 5) [1114112,1114112,69648,69632,69632] 4 ((alphabet 0).drop 6) 66336 :=
  closeGroup [c5_15,c5_17,c5_20,c5_19,c5_20,c5_19] (by decide +kernel)
private theorem p5_105 : Group 0 5 (exceptions 5) [1114112,1114112,69648,69632] 5 ((alphabet 0).drop 6) 135968 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_106 p5_109
private theorem p5_101 : Group 0 5 (exceptions 5) [1114112,1114112,69648] 6 ((alphabet 0).drop 6) 205600 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_102 p5_105
private theorem p5_110 : Group 0 5 (exceptions 5) [1114112,1114112,69648,69648] 5 ((alphabet 0).drop 5) 135952 :=
  closeGroup [c5_8,c5_8,c5_13,c5_13,c5_13,c5_13,c5_19,c5_19,c5_20,c5_19,c5_20,c5_19,c5_19,c5_19,c5_22,c5_13,c5_19,c5_19,c5_22,c5_13,c5_25,c5_20,c5_19,c5_19,c5_25,c5_19] (by decide +kernel)
private theorem p5_100 : Group 0 5 (exceptions 5) [1114112,1114112,69648] 6 ((alphabet 0).drop 5) 205600 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_101 p5_110
private theorem p5_84 : Group 0 5 (exceptions 5) [1114112,1114112] 7 ((alphabet 0).drop 5) 275248 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_85 p5_100
private theorem p5_115 : Group 0 5 (exceptions 5) [1114112,1114112,69888] 6 ((alphabet 0).drop 8) 205360 :=
  closeGroup [c5_8,c5_8,c5_9,c5_9,c5_9,c5_9,c5_19,c5_9,c5_9,c5_9,c5_9,c5_19,c5_26,c5_19,c5_10,c5_10,c5_13,c5_13,c5_13,c5_13,c5_19,c5_20,c5_20,c5_20,c5_19,c5_19,c5_10,c5_20,c5_19] (by decide +kernel)
private theorem p5_116 : Group 0 5 (exceptions 5) [1114112,1114112,69888,65808] 5 ((alphabet 0).drop 7) 139552 :=
  closeGroup [c5_8,c5_8,c5_8,c5_8,c5_19,c5_13,c5_13,c5_13,c5_19,c5_19,c5_20,c5_19,c5_13,c5_19,c5_20,c5_19,c5_13,c5_19,c5_19] (by decide +kernel)
private theorem p5_114 : Group 0 5 (exceptions 5) [1114112,1114112,69888] 6 ((alphabet 0).drop 7) 205360 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_115 p5_116
private theorem p5_119 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69632] 5 ((alphabet 0).drop 8) 135728 :=
  closeGroup [c5_15,c5_15,c5_13,c5_13,c5_13,c5_13,c5_19,c5_20,c5_20,c5_20,c5_19,c5_19,c5_18,c5_18,c5_20,c5_20,c5_19,c5_20,c5_19,c5_21] (by decide +kernel)
private theorem p5_120 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69632,65808] 4 ((alphabet 0).drop 7) 69920 :=
  closeGroup [c5_13,c5_13,c5_19,c5_13,c5_19,c5_20,c5_19,c5_19,c5_19,c5_22,c5_20,c5_19,c5_19,c5_22] (by decide +kernel)
private theorem p5_118 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69632] 5 ((alphabet 0).drop 7) 135728 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_119 p5_120
private theorem p5_121 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69632,69632] 4 ((alphabet 0).drop 6) 66096 :=
  closeGroup [c5_15,c5_20,c5_19,c5_21,c5_20,c5_19] (by decide +kernel)
private theorem p5_117 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69632] 5 ((alphabet 0).drop 6) 135728 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_118 p5_121
private theorem p5_113 : Group 0 5 (exceptions 5) [1114112,1114112,69888] 6 ((alphabet 0).drop 6) 205360 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_114 p5_117
private theorem p5_125 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69648] 5 ((alphabet 0).drop 8) 135712 :=
  closeGroup [c5_8,c5_8,c5_8,c5_8,c5_19,c5_13,c5_13,c5_13,c5_19,c5_19,c5_20,c5_19,c5_13,c5_13,c5_19,c5_13,c5_19,c5_20,c5_19,c5_19,c5_19,c5_22,c5_20,c5_19] (by decide +kernel)
private theorem p5_126 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69648,65808] 4 ((alphabet 0).drop 7) 69904 :=
  closeGroup [c5_13,c5_19,c5_19,c5_19,c5_22,c5_19,c5_22,c5_19,c5_22,c5_22] (by decide +kernel)
private theorem p5_124 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69648] 5 ((alphabet 0).drop 7) 135712 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_125 p5_126
private theorem p5_127 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69648,69632] 4 ((alphabet 0).drop 6) 66080 :=
  closeGroup [c5_13,c5_19,c5_20,c5_19,c5_20,c5_19,c5_19,c5_22] (by decide +kernel)
private theorem p5_123 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69648] 5 ((alphabet 0).drop 6) 135712 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_124 p5_127
private theorem p5_128 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69648,69648] 4 ((alphabet 0).drop 5) 66064 :=
  closeGroup [c5_13,c5_19,c5_19,c5_19,c5_22,c5_22] (by decide +kernel)
private theorem p5_122 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69648] 5 ((alphabet 0).drop 5) 135712 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_123 p5_128
private theorem p5_112 : Group 0 5 (exceptions 5) [1114112,1114112,69888] 6 ((alphabet 0).drop 5) 205360 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_113 p5_122
private theorem p5_130 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69888] 5 ((alphabet 0).drop 5) 135472 :=
  closeGroup [c5_8,c5_8,c5_13,c5_13,c5_19,c5_13,c5_19,c5_20,c5_19,c5_19,c5_19,c5_22,c5_13,c5_20,c5_19,c5_13,c5_19,c5_19,c5_22,c5_13,c5_20,c5_19,c5_27,c5_19,c5_13,c5_19,c5_19,c5_22,c5_19,c5_22] (by decide +kernel)
private theorem p5_131 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69888,69888] 4 ((alphabet 0).drop 4) 65584 :=
  closeGroup [c5_27,c5_19] (by decide +kernel)
private theorem p5_129 : Group 0 5 (exceptions 5) [1114112,1114112,69888,69888] 5 ((alphabet 0).drop 4) 135472 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_130 p5_131
private theorem p5_111 : Group 0 5 (exceptions 5) [1114112,1114112,69888] 6 ((alphabet 0).drop 4) 205360 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_112 p5_129
private theorem p5_83 : Group 0 5 (exceptions 5) [1114112,1114112] 7 ((alphabet 0).drop 4) 275248 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_84 p5_111
private theorem p5_137 : Group 0 5 (exceptions 5) [1114112,1114112,69904] 6 ((alphabet 0).drop 8) 205344 :=
  closeGroup [c5_8,c5_8,c5_8,c5_8,c5_8,c5_9,c5_9,c5_9,c5_9,c5_9,c5_9,c5_19,c5_10,c5_10,c5_10,c5_10,c5_10,c5_11,c5_11,c5_11,c5_19,c5_19,c5_12,c5_19,c5_10,c5_19,c5_12,c5_19] (by decide +kernel)
private theorem p5_138 : Group 0 5 (exceptions 5) [1114112,1114112,69904,65808] 5 ((alphabet 0).drop 7) 139536 :=
  closeGroup [c5_8,c5_8,c5_8,c5_19,c5_19,c5_13,c5_19,c5_13,c5_19,c5_19,c5_19] (by decide +kernel)
private theorem p5_136 : Group 0 5 (exceptions 5) [1114112,1114112,69904] 6 ((alphabet 0).drop 7) 205344 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_137 p5_138
private theorem p5_141 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69632] 5 ((alphabet 0).drop 8) 135712 :=
  closeGroup [c5_15,c5_15,c5_15,c5_15,c5_15,c5_16,c5_16,c5_16,c5_19,c5_19,c5_17,c5_19,c5_18,c5_18,c5_19,c5_18,c5_19,c5_20,c5_19,c5_19,c5_19,c5_22,c5_21,c5_19] (by decide +kernel)
private theorem p5_142 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69632,65808] 4 ((alphabet 0).drop 7) 69904 :=
  closeGroup [c5_13,c5_19,c5_19,c5_19,c5_22,c5_19,c5_22,c5_19,c5_22,c5_22] (by decide +kernel)
private theorem p5_140 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69632] 5 ((alphabet 0).drop 7) 135712 :=
  fork (a:=65808) (tail:=(alphabet 0).drop 8) p5_141 p5_142
private theorem p5_143 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69632,69632] 4 ((alphabet 0).drop 6) 66080 :=
  closeGroup [c5_15,c5_19,c5_17,c5_19,c5_21,c5_19,c5_19,c5_22] (by decide +kernel)
private theorem p5_139 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69632] 5 ((alphabet 0).drop 6) 135712 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_140 p5_143
private theorem p5_135 : Group 0 5 (exceptions 5) [1114112,1114112,69904] 6 ((alphabet 0).drop 6) 205344 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 7) p5_136 p5_139
private theorem p5_144 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69648] 5 ((alphabet 0).drop 5) 135696 :=
  closeGroup [c5_8,c5_8,c5_8,c5_19,c5_19,c5_13,c5_19,c5_13,c5_19,c5_19,c5_19,c5_22,c5_19,c5_22,c5_19,c5_22,c5_19,c5_22,c5_22,c5_13,c5_19,c5_19,c5_19,c5_22,c5_22,c5_19,c5_22] (by decide +kernel)
private theorem p5_134 : Group 0 5 (exceptions 5) [1114112,1114112,69904] 6 ((alphabet 0).drop 5) 205344 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 6) p5_135 p5_144
private theorem p5_146 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69888] 5 ((alphabet 0).drop 5) 135456 :=
  closeGroup [c5_8,c5_8,c5_19,c5_8,c5_19,c5_13,c5_19,c5_19,c5_19,c5_22,c5_19,c5_22,c5_13,c5_19,c5_19,c5_22,c5_19,c5_22,c5_22,c5_13,c5_19,c5_19,c5_22,c5_19,c5_22,c5_19,c5_22,c5_22,c5_22,c5_22] (by decide +kernel)
private theorem p5_147 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69888,69888] 4 ((alphabet 0).drop 4) 65568 :=
  closeGroup [c5_19,c5_22] (by decide +kernel)
private theorem p5_145 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69888] 5 ((alphabet 0).drop 4) 135456 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_146 p5_147
private theorem p5_133 : Group 0 5 (exceptions 5) [1114112,1114112,69904] 6 ((alphabet 0).drop 4) 205344 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 5) p5_134 p5_145
private theorem p5_148 : Group 0 5 (exceptions 5) [1114112,1114112,69904,69904] 5 ((alphabet 0).drop 3) 135440 :=
  closeGroup [c5_8,c5_19,c5_19,c5_19,c5_22,c5_19,c5_22,c5_19,c5_22,c5_22,c5_22,c5_19,c5_22,c5_22,c5_22,c5_22,c5_22,c5_22,c5_22,c5_22,c5_22] (by decide +kernel)
private theorem p5_132 : Group 0 5 (exceptions 5) [1114112,1114112,69904] 6 ((alphabet 0).drop 3) 205344 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p5_133 p5_148
private theorem p5_82 : Group 0 5 (exceptions 5) [1114112,1114112] 7 ((alphabet 0).drop 3) 275248 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 4) p5_83 p5_132
private theorem p5_81 : Group 0 5 (exceptions 5) [1114112,1114112] 7 ((alphabet 0).drop 2) 275248 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1048576 :: (alphabet 0).drop 3) 275248 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p5_82 L m
private theorem p5_80 : Group 0 5 (exceptions 5) [1114112,1114112] 7 ((alphabet 0).drop 1) 275248 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1048577 :: (alphabet 0).drop 2) 275248 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p5_81 L m
private theorem p5_79 : Group 0 5 (exceptions 5) [1114112,1114112] 7 ((alphabet 0).drop 0) 275248 := by
  intro L m; change L ∈ TraceBags15.bags 7 (1114112 :: (alphabet 0).drop 1) 275248 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact p5_80 L m
private theorem p5_28 : Group 0 5 (exceptions 5) [1114112] 8 ((alphabet 0).drop 0) 1389360 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 1) p5_29 p5_79
private theorem p5_1 : Group 0 5 (exceptions 5) [] 9 ((alphabet 0).drop 0) 2503472 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 1) p5_2 p5_28
private theorem pos5 : Possible 0 5 → Group 0 5 (exceptions 5) [] 9 (alphabet 0) (columns (row 0 5) (digit 5)) := by
  intro _
  have h : columns (row 0 5) (digit 5)=2503472 := by decide +kernel
  rw [h]; exact p5_1

theorem checked_shape : Nonempty (SevenShapeCut15.Checked 0) := by
  refine ⟨⟨exceptions,?_,?_⟩⟩
  · intro b; fin_cases b
    · exact pos0
    · exact pos1
    · exact pos2
    · exact pos3
    · exact pos4
    · exact pos5
  · intro b L m; fin_cases b
    · exact False.elim (List.not_mem_nil m)
    · exact False.elim (List.not_mem_nil m)
    · exact False.elim (List.not_mem_nil m)
    · exact False.elim (List.not_mem_nil m)
    · exact False.elim (List.not_mem_nil m)
    · exact False.elim (List.not_mem_nil m)

#print axioms checked_shape
end Erdos23AdjacentNine.PendantBiclique15
