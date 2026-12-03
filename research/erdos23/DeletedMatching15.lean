import SevenShapeCut15
namespace Erdos23AdjacentNine.DeletedMatching15
open SixTraceLabels15 SixTraceBound15 SevenEdgeProfiles15 TriangleSplit15
open PentagonTraceCodes15 (digit Palette)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

private def xs0_96 : List ℕ := [1114113,1048832,1048832,1048832,69632,69632,69632,16,1]
private theorem n0_96_0 : Certified (row 2 0) 0 xs0_96 24494497856 :=
  leaf 37 240 (by decide +kernel)
private theorem n0_96_1 : Certified (row 2 0) 0 xs0_96 33083908160 :=
  leaf 49 140 (by decide +kernel)
private theorem n0_96_2 : Certified (row 2 0) 0 xs0_96 33084170304 :=
  leaf 49 118 (by decide +kernel)
private theorem n0_96_3 : Certified (row 2 0) 0 xs0_96 30937079872 :=
  leaf 37 240 (by decide +kernel)
private theorem n0_96_4 : Certified (row 2 0) 0 xs0_96 33084039232 :=
  leaf 49 140 (by decide +kernel)
private theorem n0_96_5 : Certified (row 2 0) 0 xs0_96 33084432448 :=
  split 2 6 7 (by decide) n0_96_2 n0_96_1 n0_96_0
private theorem n0_96_6 : Certified (row 2 0) 0 xs0_96 32816193600 :=
  leaf 37 240 (by decide +kernel)
private theorem n0_96_7 : Certified (row 2 0) 0 xs0_96 33084104768 :=
  leaf 49 140 (by decide +kernel)
private theorem n0_96_8 : Certified (row 2 0) 0 xs0_96 33084563520 :=
  split 2 5 7 (by decide) n0_96_5 n0_96_4 n0_96_3
private theorem n0_96_9 : Certified (row 2 0) 0 xs0_96 33084629056 :=
  split 2 4 7 (by decide) n0_96_8 n0_96_7 n0_96_6
private theorem n0_96_10 : Certified (row 2 0) 0 xs0_96 67444351040 :=
  leaf 49 140 (by decide +kernel)
private theorem n0_96_11 : Certified (row 2 0) 0 xs0_96 67444359232 :=
  leaf 25 142 (by decide +kernel)
private theorem n0_96_12 : Certified (row 2 0) 0 xs0_96 58854436928 :=
  leaf 37 240 (by decide +kernel)
private theorem n0_96_13 : Certified (row 2 0) 0 xs0_96 67444363328 :=
  leaf 25 142 (by decide +kernel)
private theorem n0_96_14 : Certified (row 2 0) 0 xs0_96 67444367424 :=
  split 1 7 8 (by decide) n0_96_11 n0_96_10 n0_96_9
private theorem n0_96_15 : Certified (row 2 0) 0 xs0_96 65296889920 :=
  leaf 37 240 (by decide +kernel)
private theorem n0_96_16 : Certified (row 2 0) 0 xs0_96 67444365376 :=
  leaf 25 142 (by decide +kernel)
private theorem n0_96_17 : Certified (row 2 0) 0 xs0_96 67444371520 :=
  split 1 6 7 (by decide) n0_96_14 n0_96_13 n0_96_12
private theorem n0_96_18 : Certified (row 2 0) 0 xs0_96 67175939136 :=
  leaf 37 240 (by decide +kernel)
private theorem n0_96_19 : Certified (row 2 0) 0 xs0_96 67444366400 :=
  leaf 25 142 (by decide +kernel)
private theorem n0_96_20 : Certified (row 2 0) 0 xs0_96 67444373568 :=
  split 1 5 7 (by decide) n0_96_17 n0_96_16 n0_96_15
private theorem n0_96_21 : Certified (row 2 0) 0 xs0_96 67444374592 :=
  split 1 4 7 (by decide) n0_96_20 n0_96_19 n0_96_18
private theorem exceptional0_96 : ∃ g,Starts 0 xs0_96 g ∧ Certified (row 2 0) 0 xs0_96 g :=
  ⟨67444374592,by decide +kernel,n0_96_21⟩

private def xs1_38 : List ℕ := [1048832,1048832,1048832,69632,69632,69632,4368,16,1]
private theorem n1_38_0 : Certified (row 2 1) 1 xs1_38 22332303552 :=
  leaf 37 248 (by decide +kernel)
private theorem n1_38_1 : Certified (row 2 1) 1 xs1_38 24479779008 :=
  leaf 49 198 (by decide +kernel)
private theorem n1_38_2 : Certified (row 2 1) 1 xs1_38 24479785152 :=
  leaf 14 59 (by decide +kernel)
private theorem n1_38_3 : Certified (row 2 1) 1 xs1_38 24211352768 :=
  leaf 37 248 (by decide +kernel)
private theorem n1_38_4 : Certified (row 2 1) 1 xs1_38 24479780032 :=
  leaf 49 198 (by decide +kernel)
private theorem n1_38_5 : Certified (row 2 1) 1 xs1_38 24479787200 :=
  split 1 5 7 (by decide) n1_38_2 n1_38_1 n1_38_0
private theorem n1_38_6 : Certified (row 2 1) 1 xs1_38 24463011520 :=
  leaf 37 248 (by decide +kernel)
private theorem n1_38_7 : Certified (row 2 1) 1 xs1_38 24479780544 :=
  leaf 49 198 (by decide +kernel)
private theorem n1_38_8 : Certified (row 2 1) 1 xs1_38 24479788224 :=
  split 1 4 7 (by decide) n1_38_5 n1_38_4 n1_38_3
private theorem n1_38_9 : Certified (row 2 1) 1 xs1_38 24479788736 :=
  split 1 3 7 (by decide) n1_38_8 n1_38_7 n1_38_6
private theorem n1_38_10 : Certified (row 2 1) 1 xs1_38 58839526976 :=
  leaf 49 198 (by decide +kernel)
private theorem n1_38_11 : Certified (row 2 1) 1 xs1_38 58839527040 :=
  leaf 25 199 (by decide +kernel)
private theorem n1_38_12 : Certified (row 2 1) 1 xs1_38 56692043472 :=
  leaf 37 248 (by decide +kernel)
private theorem n1_38_13 : Certified (row 2 1) 1 xs1_38 58839527056 :=
  leaf 25 199 (by decide +kernel)
private theorem n1_38_14 : Certified (row 2 1) 1 xs1_38 58839527104 :=
  split 0 7 8 (by decide) n1_38_11 n1_38_10 n1_38_9
private theorem n1_38_15 : Certified (row 2 1) 1 xs1_38 58571091672 :=
  leaf 37 248 (by decide +kernel)
private theorem n1_38_16 : Certified (row 2 1) 1 xs1_38 58839527064 :=
  leaf 25 199 (by decide +kernel)
private theorem n1_38_17 : Certified (row 2 1) 1 xs1_38 58839527120 :=
  split 0 5 7 (by decide) n1_38_14 n1_38_13 n1_38_12
private theorem n1_38_18 : Certified (row 2 1) 1 xs1_38 58822749916 :=
  leaf 37 248 (by decide +kernel)
private theorem n1_38_19 : Certified (row 2 1) 1 xs1_38 58839527068 :=
  leaf 25 199 (by decide +kernel)
private theorem n1_38_20 : Certified (row 2 1) 1 xs1_38 58839527128 :=
  split 0 4 7 (by decide) n1_38_17 n1_38_16 n1_38_15
private theorem n1_38_21 : Certified (row 2 1) 1 xs1_38 58839527132 :=
  split 0 3 7 (by decide) n1_38_20 n1_38_19 n1_38_18
private theorem exceptional1_38 : ∃ g,Starts 1 xs1_38 g ∧ Certified (row 2 1) 1 xs1_38 g :=
  ⟨58839527132,by decide +kernel,n1_38_21⟩

private def exceptions : Label → List (List ℕ) :=
  ![[xs0_96],[xs1_38],[],[],[],[]]
private def c0_0 : Palette := (14,[65537,69632])
private def c0_1 : Palette := (14,[65537,1048576,1048577,1048832])
private def c0_2 : Palette := (25,[272,1048576,1048577,1048832])
private def c0_3 : Palette := (14,[1048577,1048832])
private def c0_4 : Palette := (26,[272,1048577,1048832])
private def c0_5 : Palette := (25,[1048576,1048832])
private def c0_6 : Palette := (26,[1048577,1048832])
private def c0_7 : Palette := (25,[16,1048577,1048832])
private def c0_8 : Palette := (14,[65537,1048576,1114112])
private def c0_9 : Palette := (14,[65536,65537,1048576,1048577,1114112])
private def c0_10 : Palette := (14,[65537,1048576,1048577,1048832,1114112])
private def c0_11 : Palette := (14,[65536,1048577,1114112])
private def c0_12 : Palette := (14,[65536,1048577,1048832,1114112])
private def c0_13 : Palette := (14,[1048577,1048832,1114112])
private def c0_14 : Palette := (14,[65537,69632,1048576,1114112])
private def c0_15 : Palette := (14,[1,65537,69632,1114112])
private def c0_16 : Palette := (14,[65536,65537,69632,1048577,1114112])
private def c0_17 : Palette := (14,[1,1048577,1048832,1114112])
private def c0_18 : Palette := (14,[65537,1048577,1048832,1114112])
private def c0_19 : Palette := (14,[65537,1048832,1114112])
private def c0_20 : Palette := (14,[65537,1048576,1048577,1114112])
private def c0_21 : Palette := (14,[1048577,1114112])
private def c0_22 : Palette := (14,[1,65537,1048576,1114112])
private def c0_23 : Palette := (14,[65536,65537,1048577,1114112])
private def c0_24 : Palette := (14,[1,65536,1048577,1114112])
private def c0_25 : Palette := (14,[65537,1114112])
private def c0_26 : Palette := (14,[1,1114112])
private def c0_27 : Palette := (14,[65537,1048577,1114112])
private def c0_28 : Palette := (14,[1,1048577,1114112])
private def c0_29 : Palette := (14,[1,65537,1114112])
private def c0_30 : Palette := (14,[65536,65537,1048576,1114113])
private def c0_31 : Palette := (14,[65537,1048576,1048832,1114113])
private def c0_32 : Palette := (14,[65536,1048576,1048577,1114113])
private def c0_33 : Palette := (14,[65536,1048576,1048577,1048832,1114113])
private def c0_34 : Palette := (14,[1048576,1048577,1048832,1114113])
private def c0_35 : Palette := (14,[65536,65537,69632,1048576,1114113])
private def c0_36 : Palette := (14,[1,1048576,1048832,1114113])
private def c0_37 : Palette := (14,[65536,69632,1048577,1114113])
private def c0_38 : Palette := (14,[65536,1048577,1048832,1114113])
private def c0_39 : Palette := (14,[69632,1048577,1114113])
private def c0_40 : Palette := (14,[65536,65537,1048832,1114113])
private def c0_41 : Palette := (14,[1,1048832,1114113])
private def c0_42 : Palette := (14,[65537,1048832,1114113])
private def c0_43 : Palette := (14,[65536,65537,1048576,1114112,1114113])
private def c0_44 : Palette := (14,[65537,1048576,1114112,1114113])
private def c0_45 : Palette := (14,[65536,1048576,1048577,1114112,1114113])
private def c0_46 : Palette := (14,[1048576,1048577,1114112,1114113])
private def c0_47 : Palette := (14,[1,65536,1048576,1114112,1114113])
private def c0_48 : Palette := (14,[65537,1048576,1048832,1114112,1114113])
private def c0_49 : Palette := (14,[1,1048576,1048832,1114112,1114113])
private def c0_50 : Palette := (14,[65536,1048577,1114112,1114113])
private def c0_51 : Palette := (14,[65536,1048577,1048832,1114112,1114113])
private def c0_52 : Palette := (14,[69632,1048577,1114112,1114113])
private def c0_53 : Palette := (14,[65536,65537,1114112,1114113])
private def c0_54 : Palette := (14,[1,65536,69632,1114112,1114113])
private def c0_55 : Palette := (14,[65537,1048832,1114112,1114113])
private def c0_56 : Palette := (14,[1,1048832,1114112,1114113])
private def c0_57 : Palette := (14,[1,1048576,1114112,1114113])
private def c0_58 : Palette := (14,[1,65536,1114112,1114113])
private def c0_59 : Palette := (14,[1,1114112,1114113])
private def c0_60 : Palette := (14,[65536,1048576,1114113])
private def c0_61 : Palette := (14,[1048576,1114113])
private def c0_62 : Palette := (14,[65536,1048576,1048832,1114113])
private def c0_63 : Palette := (14,[69632,1048576,1114113])
private def c0_64 : Palette := (14,[65536,1114113])
private def c0_65 : Palette := (14,[65536,1048832,1114113])
private def c0_66 : Palette := (14,[1048832,1114113])
private def c0_67 : Palette := (14,[65536,1048576,1114112,1114113])
private def c0_68 : Palette := (14,[69632,1048576,1114112,1114113])
private def c0_69 : Palette := (14,[65536,1048832,1114112,1114113])
private def c0_70 : Palette := (14,[69632,1048832,1114112,1114113])
private def c0_71 : Palette := (14,[1114112,1114113])
private theorem p0_3 : Group 2 0 (exceptions 0) [] 9 ((alphabet 2).drop 2) 4469522 :=
  closeGroup [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7] (by decide +kernel)
private theorem p0_5 : Group 2 0 (exceptions 0) [1114112] 8 ((alphabet 2).drop 2) 3355410 :=
  closeGroup [c0_8,c0_9,c0_10,c0_10,c0_11,c0_12,c0_12,c0_13,c0_14,c0_14,c0_15,c0_16,c0_16,c0_17,c0_18,c0_18,c0_18,c0_18,c0_17,c0_19,c0_15] (by decide +kernel)
private theorem p0_7 : Group 2 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 2).drop 2) 2241298 :=
  closeGroup [c0_8,c0_9,c0_20,c0_20,c0_11,c0_11,c0_11,c0_21,c0_21,c0_8,c0_8,c0_22,c0_23,c0_23,c0_24,c0_18,c0_18,c0_18,c0_18,c0_18,c0_17,c0_17,c0_25,c0_25,c0_15,c0_15,c0_26] (by decide +kernel)
private theorem p0_8 : Group 2 0 (exceptions 0) [1114112,1114112,1114112] 6 ((alphabet 2).drop 1) 1127186 :=
  closeGroup [c0_22,c0_24,c0_27,c0_27,c0_27,c0_27,c0_27,c0_28,c0_28,c0_29,c0_29,c0_26,c0_26] (by decide +kernel)
private theorem p0_6 : Group 2 0 (exceptions 0) [1114112,1114112] 7 ((alphabet 2).drop 1) 2241298 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p0_7 p0_8
private theorem p0_4 : Group 2 0 (exceptions 0) [1114112] 8 ((alphabet 2).drop 1) 3355410 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p0_5 p0_6
private theorem p0_2 : Group 2 0 (exceptions 0) [] 9 ((alphabet 2).drop 1) 4469522 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p0_3 p0_4
private theorem p0_11 : Group 2 0 (exceptions 0) [1114113] 8 ((alphabet 2).drop 2) 3355409 :=
  closeGroup [c0_30,c0_31,c0_31,c0_32,c0_33,c0_33,c0_34,c0_35,c0_35,c0_36,c0_31,c0_31,c0_31,c0_31,c0_36,c0_37,c0_37,c0_38,c0_38,c0_38,c0_38,c0_39,c0_39,c0_40,c0_41,c0_42,c0_42,c0_41] (by decide +kernel)
private theorem p0_14 : Group 2 0 (exceptions 0) [1114113,1114112] 7 ((alphabet 2).drop 3) 2241297 :=
  closeGroup [c0_43,c0_44,c0_44,c0_45,c0_45,c0_45,c0_46,c0_46] (by decide +kernel)
private theorem p0_16 : Group 2 0 (exceptions 0) [1114113,1114112,1048832] 6 ((alphabet 2).drop 3) 1192465 :=
  closeGroup [c0_43,c0_43,c0_47,c0_48,c0_48,c0_48,c0_48,c0_48,c0_49,c0_49,c0_50,c0_50,c0_51,c0_51,c0_51,c0_51,c0_51,c0_52,c0_52,c0_52,c0_52,c0_52] (by decide +kernel)
private theorem p0_17 : Group 2 0 (exceptions 0) [1114113,1114112,1048832,1048832] 5 ((alphabet 2).drop 2) 143633 :=
  closeGroup [c0_53,c0_53,c0_54,c0_54,c0_55,c0_55,c0_55,c0_55,c0_55,c0_56,c0_56,c0_56,c0_56] (by decide +kernel)
private theorem p0_15 : Group 2 0 (exceptions 0) [1114113,1114112,1048832] 6 ((alphabet 2).drop 2) 1192465 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p0_16 p0_17
private theorem p0_13 : Group 2 0 (exceptions 0) [1114113,1114112] 7 ((alphabet 2).drop 2) 2241297 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p0_14 p0_15
private theorem p0_20 : Group 2 0 (exceptions 0) [1114113,1114112,1114112] 6 ((alphabet 2).drop 3) 1127185 :=
  closeGroup [c0_47,c0_44,c0_44,c0_44,c0_44,c0_44,c0_57,c0_57,c0_50,c0_50,c0_50,c0_50,c0_50,c0_52,c0_52,c0_52,c0_52,c0_52,c0_52] (by decide +kernel)
private theorem p0_21 : Group 2 0 (exceptions 0) [1114113,1114112,1114112,1048832] 5 ((alphabet 2).drop 2) 78353 :=
  closeGroup [c0_58,c0_58,c0_55,c0_55,c0_55,c0_55,c0_55,c0_55,c0_56,c0_56,c0_56,c0_56,c0_56] (by decide +kernel)
private theorem p0_19 : Group 2 0 (exceptions 0) [1114113,1114112,1114112] 6 ((alphabet 2).drop 2) 1127185 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p0_20 p0_21
private theorem p0_22 : Group 2 0 (exceptions 0) [1114113,1114112,1114112,1114112] 5 ((alphabet 2).drop 1) 13073 :=
  closeGroup [c0_59,c0_59,c0_59,c0_59,c0_59] (by decide +kernel)
private theorem p0_18 : Group 2 0 (exceptions 0) [1114113,1114112,1114112] 6 ((alphabet 2).drop 1) 1127185 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p0_19 p0_22
private theorem p0_12 : Group 2 0 (exceptions 0) [1114113,1114112] 7 ((alphabet 2).drop 1) 2241297 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p0_13 p0_18
private theorem p0_10 : Group 2 0 (exceptions 0) [1114113] 8 ((alphabet 2).drop 1) 3355409 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p0_11 p0_12
private theorem p0_25 : Group 2 0 (exceptions 0) [1114113,1114113] 7 ((alphabet 2).drop 2) 2241296 :=
  closeGroup [c0_60,c0_60,c0_60,c0_61,c0_61,c0_60,c0_60,c0_62,c0_62,c0_62,c0_62,c0_62,c0_63,c0_63,c0_63,c0_63,c0_63,c0_64,c0_64,c0_65,c0_65,c0_65,c0_65,c0_65,c0_66,c0_66,c0_66,c0_66,c0_66] (by decide +kernel)
private theorem p0_27 : Group 2 0 (exceptions 0) [1114113,1114113,1114112] 6 ((alphabet 2).drop 2) 1127184 :=
  closeGroup [c0_67,c0_67,c0_67,c0_67,c0_67,c0_68,c0_68,c0_68,c0_68,c0_68,c0_68,c0_69,c0_69,c0_69,c0_69,c0_69,c0_69,c0_70,c0_70,c0_70,c0_70,c0_70,c0_70,c0_70,c0_70] (by decide +kernel)
private theorem p0_28 : Group 2 0 (exceptions 0) [1114113,1114113,1114112,1114112] 5 ((alphabet 2).drop 1) 13072 :=
  closeGroup [c0_71,c0_71,c0_71,c0_71,c0_71,c0_71,c0_71,c0_71,c0_71] (by decide +kernel)
private theorem p0_26 : Group 2 0 (exceptions 0) [1114113,1114113,1114112] 6 ((alphabet 2).drop 1) 1127184 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p0_27 p0_28
private theorem p0_24 : Group 2 0 (exceptions 0) [1114113,1114113] 7 ((alphabet 2).drop 1) 2241296 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p0_25 p0_26
private theorem p0_29 : Group 2 0 (exceptions 0) [1114113,1114113,1114113] 6 ((alphabet 2).drop 0) 1127183 :=
  closeGroup [] (by decide +kernel)
private theorem p0_23 : Group 2 0 (exceptions 0) [1114113,1114113] 7 ((alphabet 2).drop 0) 2241296 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p0_24 p0_29
private theorem p0_9 : Group 2 0 (exceptions 0) [1114113] 8 ((alphabet 2).drop 0) 3355409 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p0_10 p0_23
private theorem p0_1 : Group 2 0 (exceptions 0) [] 9 ((alphabet 2).drop 0) 4469522 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p0_2 p0_9
private theorem pos0 : Possible 2 0 → Group 2 0 (exceptions 0) [] 9 (alphabet 2) (columns (row 2 0) (digit 0)) := by
  intro _
  have h : columns (row 2 0) (digit 0)=4469522 := by decide +kernel
  rw [h]; exact p0_1
private def c1_0 : Palette := (14,[65536,65537,1048576])
private def c1_1 : Palette := (14,[65537,1048576,1048832])
private def c1_2 : Palette := (14,[65536,1048576,1048577])
private def c1_3 : Palette := (14,[65536,1048576,1048577,1048832])
private def c1_4 : Palette := (14,[1048576,1048577,1048832])
private def c1_5 : Palette := (14,[65536,65537,69632,1048576])
private def c1_6 : Palette := (14,[1,1048576,1048832])
private def c1_7 : Palette := (14,[65536,69632,1048577])
private def c1_8 : Palette := (14,[65536,1048577,1048832])
private def c1_9 : Palette := (25,[272,1048577,1048832])
private def c1_10 : Palette := (26,[256,272,1048577,1048832])
private def c1_11 : Palette := (14,[69632,1048577])
private def c1_12 : Palette := (14,[0,1048577,1048832])
private def c1_13 : Palette := (14,[65536,65537,1048832])
private def c1_14 : Palette := (14,[1,65536,69632])
private def c1_15 : Palette := (25,[272,1048832])
private def c1_16 : Palette := (26,[256,1048832])
private def c1_17 : Palette := (14,[65537,1048832])
private def c1_18 : Palette := (14,[0,65537,69632])
private def c1_19 : Palette := (14,[1,1048832])
private def c1_20 : Palette := (14,[65536,65537,1048576,1114112])
private def c1_21 : Palette := (14,[65537,1048576,1114112])
private def c1_22 : Palette := (14,[65536,1048576,1048577,1114112])
private def c1_23 : Palette := (14,[1048576,1048577,1114112])
private def c1_24 : Palette := (14,[1,65536,1048576,1114112])
private def c1_25 : Palette := (14,[65537,1048576,1048832,1114112])
private def c1_26 : Palette := (14,[0,65537,1048576,1114112])
private def c1_27 : Palette := (14,[1,1048576,1048832,1114112])
private def c1_28 : Palette := (14,[65536,1048577,1114112])
private def c1_29 : Palette := (14,[65536,1048577,1048832,1114112])
private def c1_30 : Palette := (14,[0,65536,1048577,1114112])
private def c1_31 : Palette := (14,[69632,1048577,1114112])
private def c1_32 : Palette := (14,[0,1048577,1048832,1114112])
private def c1_33 : Palette := (14,[65536,65537,1114112])
private def c1_34 : Palette := (14,[1,65536,69632,1114112])
private def c1_35 : Palette := (14,[65537,1048832,1114112])
private def c1_36 : Palette := (14,[0,65537,69632,1114112])
private def c1_37 : Palette := (14,[1,1048832,1114112])
private def c1_38 : Palette := (14,[1,1048576,1114112])
private def c1_39 : Palette := (14,[0,1048577,1114112])
private def c1_40 : Palette := (14,[1,65536,1114112])
private def c1_41 : Palette := (14,[0,65537,1114112])
private def c1_42 : Palette := (14,[0,1,1114112])
private def c1_43 : Palette := (14,[1,1114112])
private def c1_44 : Palette := (14,[65536,1048576,1114113])
private def c1_45 : Palette := (14,[1048576,1114113])
private def c1_46 : Palette := (14,[65536,1048576,1048832,1114113])
private def c1_47 : Palette := (14,[0,65536,1048576,1114113])
private def c1_48 : Palette := (14,[69632,1048576,1114113])
private def c1_49 : Palette := (14,[0,1048576,1048832,1114113])
private def c1_50 : Palette := (14,[65536,1114113])
private def c1_51 : Palette := (14,[65536,1048832,1114113])
private def c1_52 : Palette := (14,[0,65536,69632,1114113])
private def c1_53 : Palette := (6,[4096,69632,1114113])
private def c1_54 : Palette := (14,[4096,69632,1114113])
private def c1_55 : Palette := (10,[256,1048832,1114113])
private def c1_56 : Palette := (14,[256,1048832,1114113])
private def c1_57 : Palette := (14,[0,1048832,1114113])
private def c1_58 : Palette := (14,[1048832,1114113])
private def c1_59 : Palette := (14,[0,1114113])
private def c1_60 : Palette := (14,[65536,1048576,1114112,1114113])
private def c1_61 : Palette := (14,[69632,1048576,1114112,1114113])
private def c1_62 : Palette := (14,[0,1048576,1114112,1114113])
private def c1_63 : Palette := (14,[65536,1048832,1114112,1114113])
private def c1_64 : Palette := (14,[0,65536,1114112,1114113])
private def c1_65 : Palette := (14,[69632,1048832,1114112,1114113])
private def c1_66 : Palette := (14,[0,1048832,1114112,1114113])
private def c1_67 : Palette := (14,[0,1114112,1114113])
private def c1_68 : Palette := (14,[1114112,1114113])
private theorem p1_4 : Group 2 1 (exceptions 1) [] 9 ((alphabet 2).drop 3) 3359777 :=
  closeGroup [] (by decide +kernel)
private theorem p1_6 : Group 2 1 (exceptions 1) [1048832] 8 ((alphabet 2).drop 3) 2310945 :=
  closeGroup [c1_0,c1_1,c1_1,c1_2,c1_3,c1_3,c1_4,c1_4] (by decide +kernel)
private theorem p1_8 : Group 2 1 (exceptions 1) [1048832,1048832] 7 ((alphabet 2).drop 3) 1262113 :=
  closeGroup [c1_5,c1_5,c1_6,c1_1,c1_1,c1_1,c1_1,c1_1,c1_6,c1_7,c1_7,c1_8,c1_8,c1_8,c1_8,c1_8,c1_9,c1_10,c1_11,c1_11,c1_12] (by decide +kernel)
private theorem p1_9 : Group 2 1 (exceptions 1) [1048832,1048832,1048832] 6 ((alphabet 2).drop 2) 213281 :=
  closeGroup [c1_13,c1_13,c1_14,c1_15,c1_16,c1_17,c1_17,c1_18,c1_15,c1_19] (by decide +kernel)
private theorem p1_7 : Group 2 1 (exceptions 1) [1048832,1048832] 7 ((alphabet 2).drop 2) 1262113 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p1_8 p1_9
private theorem p1_5 : Group 2 1 (exceptions 1) [1048832] 8 ((alphabet 2).drop 2) 2310945 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p1_6 p1_7
private theorem p1_3 : Group 2 1 (exceptions 1) [] 9 ((alphabet 2).drop 2) 3359777 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p1_4 p1_5
private theorem p1_12 : Group 2 1 (exceptions 1) [1114112] 8 ((alphabet 2).drop 3) 2245665 :=
  closeGroup [c1_20,c1_21,c1_21,c1_22,c1_22,c1_22,c1_23,c1_23,c1_23] (by decide +kernel)
private theorem p1_14 : Group 2 1 (exceptions 1) [1114112,1048832] 7 ((alphabet 2).drop 3) 1196833 :=
  closeGroup [c1_20,c1_20,c1_24,c1_25,c1_25,c1_25,c1_25,c1_25,c1_26,c1_27,c1_27,c1_28,c1_28,c1_29,c1_29,c1_29,c1_29,c1_29,c1_30,c1_31,c1_31,c1_31,c1_31,c1_31,c1_31,c1_32,c1_32] (by decide +kernel)
private theorem p1_15 : Group 2 1 (exceptions 1) [1114112,1048832,1048832] 6 ((alphabet 2).drop 2) 148001 :=
  closeGroup [c1_33,c1_33,c1_33,c1_34,c1_34,c1_35,c1_35,c1_35,c1_35,c1_35,c1_35,c1_36,c1_36,c1_37,c1_37,c1_37,c1_37,c1_37] (by decide +kernel)
private theorem p1_13 : Group 2 1 (exceptions 1) [1114112,1048832] 7 ((alphabet 2).drop 2) 1196833 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p1_14 p1_15
private theorem p1_11 : Group 2 1 (exceptions 1) [1114112] 8 ((alphabet 2).drop 2) 2245665 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p1_12 p1_13
private theorem p1_18 : Group 2 1 (exceptions 1) [1114112,1114112] 7 ((alphabet 2).drop 3) 1131553 :=
  closeGroup [c1_24,c1_21,c1_21,c1_21,c1_21,c1_21,c1_21,c1_38,c1_38,c1_28,c1_28,c1_28,c1_28,c1_28,c1_28,c1_31,c1_31,c1_31,c1_31,c1_31,c1_31,c1_39,c1_31,c1_39] (by decide +kernel)
private theorem p1_19 : Group 2 1 (exceptions 1) [1114112,1114112,1048832] 6 ((alphabet 2).drop 2) 82721 :=
  closeGroup [c1_40,c1_40,c1_35,c1_35,c1_35,c1_35,c1_35,c1_35,c1_41,c1_35,c1_41,c1_37,c1_37,c1_37,c1_37,c1_37,c1_42] (by decide +kernel)
private theorem p1_17 : Group 2 1 (exceptions 1) [1114112,1114112] 7 ((alphabet 2).drop 2) 1131553 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p1_18 p1_19
private theorem p1_20 : Group 2 1 (exceptions 1) [1114112,1114112,1114112] 6 ((alphabet 2).drop 1) 17441 :=
  closeGroup [c1_43,c1_43,c1_43,c1_43,c1_43,c1_43] (by decide +kernel)
private theorem p1_16 : Group 2 1 (exceptions 1) [1114112,1114112] 7 ((alphabet 2).drop 1) 1131553 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p1_17 p1_20
private theorem p1_10 : Group 2 1 (exceptions 1) [1114112] 8 ((alphabet 2).drop 1) 2245665 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p1_11 p1_16
private theorem p1_2 : Group 2 1 (exceptions 1) [] 9 ((alphabet 2).drop 1) 3359777 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p1_3 p1_10
private theorem p1_24 : Group 2 1 (exceptions 1) [1114113] 8 ((alphabet 2).drop 3) 2245664 :=
  closeGroup [c1_44,c1_44,c1_44,c1_45,c1_45,c1_45] (by decide +kernel)
private theorem p1_26 : Group 2 1 (exceptions 1) [1114113,1048832] 7 ((alphabet 2).drop 3) 1196832 :=
  closeGroup [c1_44,c1_44,c1_46,c1_46,c1_46,c1_46,c1_46,c1_47,c1_48,c1_48,c1_48,c1_48,c1_48,c1_48,c1_49,c1_49] (by decide +kernel)
private theorem p1_27 : Group 2 1 (exceptions 1) [1114113,1048832,1048832] 6 ((alphabet 2).drop 2) 148000 :=
  closeGroup [c1_50,c1_50,c1_50,c1_51,c1_51,c1_51,c1_51,c1_51,c1_51,c1_52,c1_52,c1_53,c1_54,c1_55,c1_54,c1_56,c1_57,c1_58,c1_54,c1_57,c1_57,c1_57,c1_59] (by decide +kernel)
private theorem p1_25 : Group 2 1 (exceptions 1) [1114113,1048832] 7 ((alphabet 2).drop 2) 1196832 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p1_26 p1_27
private theorem p1_23 : Group 2 1 (exceptions 1) [1114113] 8 ((alphabet 2).drop 2) 2245664 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p1_24 p1_25
private theorem p1_30 : Group 2 1 (exceptions 1) [1114113,1114112] 7 ((alphabet 2).drop 3) 1131552 :=
  closeGroup [c1_60,c1_60,c1_60,c1_60,c1_60,c1_60,c1_61,c1_61,c1_61,c1_61,c1_61,c1_61,c1_62,c1_61,c1_62] (by decide +kernel)
private theorem p1_31 : Group 2 1 (exceptions 1) [1114113,1114112,1048832] 6 ((alphabet 2).drop 2) 82720 :=
  closeGroup [c1_63,c1_63,c1_63,c1_63,c1_63,c1_63,c1_64,c1_63,c1_64,c1_65,c1_65,c1_65,c1_65,c1_65,c1_66,c1_65,c1_65,c1_65,c1_65,c1_66,c1_66,c1_66,c1_66,c1_67] (by decide +kernel)
private theorem p1_29 : Group 2 1 (exceptions 1) [1114113,1114112] 7 ((alphabet 2).drop 2) 1131552 :=
  fork (a:=1048832) (tail:=(alphabet 2).drop 3) p1_30 p1_31
private theorem p1_32 : Group 2 1 (exceptions 1) [1114113,1114112,1114112] 6 ((alphabet 2).drop 1) 17440 :=
  closeGroup [c1_68,c1_68,c1_68,c1_68,c1_68,c1_67,c1_68,c1_68,c1_68,c1_68,c1_67,c1_67,c1_67,c1_68,c1_67,c1_67] (by decide +kernel)
private theorem p1_28 : Group 2 1 (exceptions 1) [1114113,1114112] 7 ((alphabet 2).drop 1) 1131552 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p1_29 p1_32
private theorem p1_22 : Group 2 1 (exceptions 1) [1114113] 8 ((alphabet 2).drop 1) 2245664 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p1_23 p1_28
private theorem p1_33 : Group 2 1 (exceptions 1) [1114113,1114113] 7 ((alphabet 2).drop 0) 1131551 :=
  closeGroup [] (by decide +kernel)
private theorem p1_21 : Group 2 1 (exceptions 1) [1114113] 8 ((alphabet 2).drop 0) 2245664 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p1_22 p1_33
private theorem p1_1 : Group 2 1 (exceptions 1) [] 9 ((alphabet 2).drop 0) 3359777 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p1_2 p1_21
private theorem pos1 : Possible 2 1 → Group 2 1 (exceptions 1) [] 9 (alphabet 2) (columns (row 2 1) (digit 1)) := by
  intro _
  have h : columns (row 2 1) (digit 1)=3359777 := by decide +kernel
  rw [h]; exact p1_1
private def c2_0 : Palette := (14,[65537,1048576])
private def c2_1 : Palette := (14,[1048576,1048577,1048832])
private def c2_2 : Palette := (25,[4368,1048576,1048832])
private def c2_3 : Palette := (26,[1048577,1048832])
private def c2_4 : Palette := (25,[272,1048577,1048832])
private def c2_5 : Palette := (25,[1048832])
private def c2_6 : Palette := (14,[65537,1048576,1114112])
private def c2_7 : Palette := (14,[65536,1048576,1048577,1114112])
private def c2_8 : Palette := (14,[1048576,1048577,1048832,1114112])
private def c2_9 : Palette := (14,[65537,69632,1048576,1114112])
private def c2_10 : Palette := (14,[1,1048576,1114112])
private def c2_11 : Palette := (14,[65536,69632,1048577,1114112])
private def c2_12 : Palette := (14,[1048577,1048832,1114112])
private def c2_13 : Palette := (14,[65537,1048832,1114112])
private def c2_14 : Palette := (14,[1,69632,1114112])
private def c2_15 : Palette := (14,[1048576,1048577,1114112])
private def c2_16 : Palette := (14,[65536,1048577,1114112])
private def c2_17 : Palette := (14,[0,1048577,1114112])
private def c2_18 : Palette := (14,[65537,1114112])
private def c2_19 : Palette := (14,[1048577,1114112])
private def c2_20 : Palette := (14,[1,1114112])
private def c2_21 : Palette := (14,[65536,1048576,1114113])
private def c2_22 : Palette := (14,[1048576,1048832,1114113])
private def c2_23 : Palette := (14,[65536,69632,1048576,1114113])
private def c2_24 : Palette := (14,[65536,1048832,1114113])
private def c2_25 : Palette := (25,[272,1048832])
private def c2_26 : Palette := (26,[256,1048832,1114113])
private def c2_27 : Palette := (14,[1048832,1114113])
private def c2_28 : Palette := (14,[0,69632,1114113])
private def c2_29 : Palette := (14,[65536,1048576,1114112,1114113])
private def c2_30 : Palette := (14,[1048576,1114112,1114113])
private def c2_31 : Palette := (14,[1048576,1048832,1114112,1114113])
private def c2_32 : Palette := (14,[0,1048576,1114112,1114113])
private def c2_33 : Palette := (14,[65536,1114112,1114113])
private def c2_34 : Palette := (14,[1048832,1114112,1114113])
private def c2_35 : Palette := (14,[0,69632,1114112,1114113])
private def c2_36 : Palette := (14,[0,1114112,1114113])
private theorem p2_3 : Group 2 2 (exceptions 2) [] 9 ((alphabet 2).drop 2) 4408353 :=
  closeGroup [c2_0,c2_1,c2_1,c2_2,c2_3,c2_4,c2_3,c2_5] (by decide +kernel)
private theorem p2_5 : Group 2 2 (exceptions 2) [1114112] 8 ((alphabet 2).drop 2) 3294241 :=
  closeGroup [c2_6,c2_7,c2_8,c2_8,c2_9,c2_9,c2_10,c2_11,c2_11,c2_12,c2_12,c2_12,c2_12,c2_12,c2_13,c2_13,c2_14] (by decide +kernel)
private theorem p2_6 : Group 2 2 (exceptions 2) [1114112,1114112] 7 ((alphabet 2).drop 1) 2180129 :=
  closeGroup [c2_6,c2_7,c2_15,c2_15,c2_6,c2_6,c2_10,c2_16,c2_16,c2_12,c2_12,c2_12,c2_12,c2_12,c2_17,c2_18,c2_18,c2_18,c2_14,c2_14,c2_10,c2_19,c2_19,c2_19,c2_19,c2_19,c2_19,c2_20,c2_20] (by decide +kernel)
private theorem p2_4 : Group 2 2 (exceptions 2) [1114112] 8 ((alphabet 2).drop 1) 3294241 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p2_5 p2_6
private theorem p2_2 : Group 2 2 (exceptions 2) [] 9 ((alphabet 2).drop 1) 4408353 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p2_3 p2_4
private theorem p2_9 : Group 2 2 (exceptions 2) [1114113] 8 ((alphabet 2).drop 2) 3294240 :=
  closeGroup [c2_21,c2_22,c2_22,c2_23,c2_23,c2_22,c2_22,c2_22,c2_22,c2_22,c2_24,c2_24,c2_25,c2_26,c2_27,c2_27,c2_28] (by decide +kernel)
private theorem p2_11 : Group 2 2 (exceptions 2) [1114113,1114112] 7 ((alphabet 2).drop 2) 2180128 :=
  closeGroup [c2_29,c2_30,c2_30,c2_29,c2_29,c2_31,c2_31,c2_31,c2_31,c2_31,c2_32,c2_33,c2_33,c2_33,c2_34,c2_34,c2_34,c2_34,c2_34,c2_34,c2_35,c2_35] (by decide +kernel)
private theorem p2_12 : Group 2 2 (exceptions 2) [1114113,1114112,1114112] 6 ((alphabet 2).drop 1) 1066016 :=
  closeGroup [c2_30,c2_30,c2_30,c2_30,c2_30,c2_30,c2_34,c2_34,c2_34,c2_34,c2_34,c2_34,c2_36,c2_34,c2_36] (by decide +kernel)
private theorem p2_10 : Group 2 2 (exceptions 2) [1114113,1114112] 7 ((alphabet 2).drop 1) 2180128 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p2_11 p2_12
private theorem p2_8 : Group 2 2 (exceptions 2) [1114113] 8 ((alphabet 2).drop 1) 3294240 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p2_9 p2_10
private theorem p2_13 : Group 2 2 (exceptions 2) [1114113,1114113] 7 ((alphabet 2).drop 0) 2180127 :=
  closeGroup [] (by decide +kernel)
private theorem p2_7 : Group 2 2 (exceptions 2) [1114113] 8 ((alphabet 2).drop 0) 3294240 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p2_8 p2_13
private theorem p2_1 : Group 2 2 (exceptions 2) [] 9 ((alphabet 2).drop 0) 4408353 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p2_2 p2_7
private theorem pos2 : Possible 2 2 → Group 2 2 (exceptions 2) [] 9 (alphabet 2) (columns (row 2 2) (digit 2)) := by
  intro _
  have h : columns (row 2 2) (digit 2)=4408353 := by decide +kernel
  rw [h]; exact p2_1
private def c3_0 : Palette := (14,[65536,65537,1048576])
private def c3_1 : Palette := (25,[272,4368,1048576,1048832])
private def c3_2 : Palette := (14,[65536,1048577])
private def c3_3 : Palette := (26,[272,1048577,1048832])
private def c3_4 : Palette := (24,[272,1048577,1048832])
private def c3_5 : Palette := (14,[65536,65537,69632])
private def c3_6 : Palette := (25,[272,1048832])
private def c3_7 : Palette := (25,[16,4368,1048832])
private def c3_8 : Palette := (14,[65536,65537,1048576,1114112])
private def c3_9 : Palette := (14,[65537,1048576,1048832,1114112])
private def c3_10 : Palette := (14,[65536,1048577,1114112])
private def c3_11 : Palette := (14,[65536,1048577,1048832,1114112])
private def c3_12 : Palette := (14,[1048577,1048832,1114112])
private def c3_13 : Palette := (14,[65536,65537,69632,1114112])
private def c3_14 : Palette := (14,[1,65536,1114112])
private def c3_15 : Palette := (14,[65537,1048832,1114112])
private def c3_16 : Palette := (14,[1,1048832,1114112])
private def c3_17 : Palette := (14,[65537,1048576,1114112])
private def c3_18 : Palette := (14,[1048577,1114112])
private def c3_19 : Palette := (14,[65536,65537,1114112])
private def c3_20 : Palette := (14,[0,65537,1114112])
private def c3_21 : Palette := (14,[65537,1114112])
private def c3_22 : Palette := (14,[1,1114112])
private def c3_23 : Palette := (14,[65536,1048576,1114113])
private def c3_24 : Palette := (14,[65536,1048576,1048832,1114113])
private def c3_25 : Palette := (14,[1048576,1048832,1114113])
private def c3_26 : Palette := (14,[65536,69632,1114113])
private def c3_27 : Palette := (14,[65536,1048832,1114113])
private def c3_28 : Palette := (26,[256,272,1048832,1114113])
private def c3_29 : Palette := (14,[69632,1114113])
private def c3_30 : Palette := (14,[0,1048832,1114113])
private def c3_31 : Palette := (14,[65536,1048576,1114112,1114113])
private def c3_32 : Palette := (14,[1048576,1114112,1114113])
private def c3_33 : Palette := (14,[65536,1114112,1114113])
private def c3_34 : Palette := (14,[65536,1048832,1114112,1114113])
private def c3_35 : Palette := (14,[0,65536,1114112,1114113])
private def c3_36 : Palette := (14,[69632,1114112,1114113])
private def c3_37 : Palette := (14,[0,1048832,1114112,1114113])
private def c3_38 : Palette := (14,[0,1114112,1114113])
private theorem p3_3 : Group 2 3 (exceptions 3) [] 9 ((alphabet 2).drop 2) 3425313 :=
  closeGroup [c3_0,c3_1,c3_2,c3_3,c3_4,c3_5,c3_6,c3_7] (by decide +kernel)
private theorem p3_5 : Group 2 3 (exceptions 3) [1114112] 8 ((alphabet 2).drop 2) 2311201 :=
  closeGroup [c3_8,c3_9,c3_9,c3_10,c3_11,c3_11,c3_12,c3_12,c3_13,c3_13,c3_14,c3_15,c3_15,c3_15,c3_15,c3_15,c3_16] (by decide +kernel)
private theorem p3_6 : Group 2 3 (exceptions 3) [1114112,1114112] 7 ((alphabet 2).drop 1) 1197089 :=
  closeGroup [c3_8,c3_17,c3_17,c3_10,c3_10,c3_10,c3_18,c3_18,c3_18,c3_19,c3_19,c3_14,c3_15,c3_15,c3_15,c3_15,c3_15,c3_20,c3_16,c3_16,c3_14,c3_21,c3_21,c3_21,c3_21,c3_21,c3_21,c3_22,c3_22] (by decide +kernel)
private theorem p3_4 : Group 2 3 (exceptions 3) [1114112] 8 ((alphabet 2).drop 1) 2311201 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p3_5 p3_6
private theorem p3_2 : Group 2 3 (exceptions 3) [] 9 ((alphabet 2).drop 1) 3425313 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p3_3 p3_4
private theorem p3_9 : Group 2 3 (exceptions 3) [1114113] 8 ((alphabet 2).drop 2) 2311200 :=
  closeGroup [c3_23,c3_24,c3_24,c3_25,c3_25,c3_26,c3_26,c3_27,c3_27,c3_27,c3_27,c3_27,c3_6,c3_28,c3_29,c3_29,c3_30] (by decide +kernel)
private theorem p3_11 : Group 2 3 (exceptions 3) [1114113,1114112] 7 ((alphabet 2).drop 2) 1197088 :=
  closeGroup [c3_31,c3_31,c3_31,c3_32,c3_32,c3_32,c3_33,c3_33,c3_34,c3_34,c3_34,c3_34,c3_34,c3_35,c3_36,c3_36,c3_36,c3_36,c3_36,c3_36,c3_37,c3_37] (by decide +kernel)
private theorem p3_12 : Group 2 3 (exceptions 3) [1114113,1114112,1114112] 6 ((alphabet 2).drop 1) 82976 :=
  closeGroup [c3_33,c3_33,c3_33,c3_33,c3_33,c3_33,c3_36,c3_36,c3_36,c3_36,c3_36,c3_36,c3_38,c3_36,c3_38] (by decide +kernel)
private theorem p3_10 : Group 2 3 (exceptions 3) [1114113,1114112] 7 ((alphabet 2).drop 1) 1197088 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p3_11 p3_12
private theorem p3_8 : Group 2 3 (exceptions 3) [1114113] 8 ((alphabet 2).drop 1) 2311200 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p3_9 p3_10
private theorem p3_13 : Group 2 3 (exceptions 3) [1114113,1114113] 7 ((alphabet 2).drop 0) 1197087 :=
  closeGroup [] (by decide +kernel)
private theorem p3_7 : Group 2 3 (exceptions 3) [1114113] 8 ((alphabet 2).drop 0) 2311200 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p3_8 p3_13
private theorem p3_1 : Group 2 3 (exceptions 3) [] 9 ((alphabet 2).drop 0) 3425313 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p3_2 p3_7
private theorem pos3 : Possible 2 3 → Group 2 3 (exceptions 3) [] 9 (alphabet 2) (columns (row 2 3) (digit 3)) := by
  intro _
  have h : columns (row 2 3) (digit 3)=3425313 := by decide +kernel
  rw [h]; exact p3_1
private def c4_0 : Palette := (25,[4368,1048576,1048577,1048832])
private def c4_1 : Palette := (26,[1048577,1048832])
private def c4_2 : Palette := (24,[272,1048577,1048832])
private def c4_3 : Palette := (25,[1048577,1048832])
private def c4_4 : Palette := (14,[65537,1048576,1048577,1048832,1114112])
private def c4_5 : Palette := (14,[65536,1048577,1048832,1114112])
private def c4_6 : Palette := (14,[1048577,1048832,1114112])
private def c4_7 : Palette := (14,[65537,1048577,1048832,1114112])
private def c4_8 : Palette := (14,[1,1048577,1048832,1114112])
private def c4_9 : Palette := (14,[65537,1048576,1048577,1114112])
private def c4_10 : Palette := (14,[65536,1048577,1114112])
private def c4_11 : Palette := (14,[1048577,1114112])
private def c4_12 : Palette := (14,[65537,1048577,1114112])
private def c4_13 : Palette := (14,[1,1048577,1114112])
private def c4_14 : Palette := (14,[65537,1048576,1048832,1114113])
private def c4_15 : Palette := (14,[65536,1048576,1048577,1048832,1114113])
private def c4_16 : Palette := (14,[1048576,1048577,1048832,1114113])
private def c4_17 : Palette := (14,[1,1048576,1048832,1114113])
private def c4_18 : Palette := (14,[65536,1048577,1048832,1114113])
private def c4_19 : Palette := (25,[272,1048577,1048832])
private def c4_20 : Palette := (26,[256,1048577,1048832,1114113])
private def c4_21 : Palette := (14,[69632,1048577,1114113])
private def c4_22 : Palette := (14,[65537,1048832,1114113])
private def c4_23 : Palette := (26,[1,1048832,1114113])
private def c4_24 : Palette := (14,[65537,1048576,1114112,1114113])
private def c4_25 : Palette := (14,[65536,1048576,1048577,1114112,1114113])
private def c4_26 : Palette := (14,[1048576,1048577,1114112,1114113])
private def c4_27 : Palette := (14,[65537,1048576,1048832,1114112,1114113])
private def c4_28 : Palette := (14,[1,1048576,1048832,1114112,1114113])
private def c4_29 : Palette := (14,[65536,1048577,1048832,1114112,1114113])
private def c4_30 : Palette := (14,[69632,1048577,1114112,1114113])
private def c4_31 : Palette := (14,[65537,1048832,1114112,1114113])
private def c4_32 : Palette := (14,[1,1048832,1114112,1114113])
private def c4_33 : Palette := (14,[1,1048576,1114112,1114113])
private def c4_34 : Palette := (14,[65536,1048577,1114112,1114113])
private def c4_35 : Palette := (14,[1,1114112,1114113])
private def c4_36 : Palette := (14,[65536,1048576,1114113])
private def c4_37 : Palette := (14,[1048576,1114113])
private def c4_38 : Palette := (14,[65536,1048576,1048832,1114113])
private def c4_39 : Palette := (14,[69632,1048576,1114113])
private def c4_40 : Palette := (14,[65536,1048832,1114113])
private def c4_41 : Palette := (14,[1048832,1114113])
private def c4_42 : Palette := (14,[65536,1048576,1114112,1114113])
private def c4_43 : Palette := (14,[69632,1048576,1114112,1114113])
private def c4_44 : Palette := (14,[65536,1048832,1114112,1114113])
private def c4_45 : Palette := (14,[69632,1048832,1114112,1114113])
private def c4_46 : Palette := (14,[1114112,1114113])
private theorem p4_2 : Group 2 4 (exceptions 4) [] 9 ((alphabet 2).drop 1) 4473618 :=
  closeGroup [c4_0,c4_1,c4_2,c4_3,c4_4,c4_5,c4_6,c4_6,c4_7,c4_7,c4_8,c4_9,c4_10,c4_11,c4_11,c4_7,c4_7,c4_8,c4_12,c4_12,c4_13] (by decide +kernel)
private theorem p4_5 : Group 2 4 (exceptions 4) [1114113] 8 ((alphabet 2).drop 2) 3359505 :=
  closeGroup [c4_14,c4_15,c4_16,c4_16,c4_14,c4_14,c4_17,c4_18,c4_18,c4_19,c4_20,c4_21,c4_21,c4_22,c4_23] (by decide +kernel)
private theorem p4_7 : Group 2 4 (exceptions 4) [1114113,1114112] 7 ((alphabet 2).drop 2) 2245393 :=
  closeGroup [c4_24,c4_25,c4_26,c4_26,c4_27,c4_27,c4_28,c4_29,c4_29,c4_30,c4_30,c4_30,c4_30,c4_30,c4_31,c4_31,c4_32,c4_32] (by decide +kernel)
private theorem p4_8 : Group 2 4 (exceptions 4) [1114113,1114112,1114112] 6 ((alphabet 2).drop 1) 1131281 :=
  closeGroup [c4_24,c4_24,c4_33,c4_34,c4_34,c4_30,c4_30,c4_30,c4_30,c4_30,c4_31,c4_31,c4_32,c4_32,c4_35,c4_35] (by decide +kernel)
private theorem p4_6 : Group 2 4 (exceptions 4) [1114113,1114112] 7 ((alphabet 2).drop 1) 2245393 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p4_7 p4_8
private theorem p4_4 : Group 2 4 (exceptions 4) [1114113] 8 ((alphabet 2).drop 1) 3359505 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p4_5 p4_6
private theorem p4_11 : Group 2 4 (exceptions 4) [1114113,1114113] 7 ((alphabet 2).drop 2) 2245392 :=
  closeGroup [c4_36,c4_37,c4_37,c4_38,c4_38,c4_39,c4_39,c4_39,c4_39,c4_39,c4_40,c4_40,c4_41,c4_41,c4_41,c4_41,c4_41] (by decide +kernel)
private theorem p4_12 : Group 2 4 (exceptions 4) [1114113,1114113,1114112] 6 ((alphabet 2).drop 1) 1131280 :=
  closeGroup [c4_42,c4_42,c4_43,c4_43,c4_43,c4_43,c4_43,c4_44,c4_44,c4_45,c4_45,c4_45,c4_45,c4_45,c4_45,c4_46,c4_46,c4_46,c4_46,c4_46,c4_46] (by decide +kernel)
private theorem p4_10 : Group 2 4 (exceptions 4) [1114113,1114113] 7 ((alphabet 2).drop 1) 2245392 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p4_11 p4_12
private theorem p4_13 : Group 2 4 (exceptions 4) [1114113,1114113,1114113] 6 ((alphabet 2).drop 0) 1131279 :=
  closeGroup [] (by decide +kernel)
private theorem p4_9 : Group 2 4 (exceptions 4) [1114113,1114113] 7 ((alphabet 2).drop 0) 2245392 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p4_10 p4_13
private theorem p4_3 : Group 2 4 (exceptions 4) [1114113] 8 ((alphabet 2).drop 0) 3359505 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p4_4 p4_9
private theorem p4_1 : Group 2 4 (exceptions 4) [] 9 ((alphabet 2).drop 0) 4473618 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p4_2 p4_3
private theorem pos4 : Possible 2 4 → Group 2 4 (exceptions 4) [] 9 (alphabet 2) (columns (row 2 4) (digit 4)) := by
  intro _
  have h : columns (row 2 4) (digit 4)=4473618 := by decide +kernel
  rw [h]; exact p4_1
private def c5_0 : Palette := (25,[4368,1048576,1048832])
private def c5_1 : Palette := (26,[1048577,1048832])
private def c5_2 : Palette := (25,[272,1048577,1048832])
private def c5_3 : Palette := (25,[1048832])
private def c5_4 : Palette := (14,[65537,69632,1048576,1114112])
private def c5_5 : Palette := (14,[65536,65537,69632,1048577,1114112])
private def c5_6 : Palette := (14,[65537,1048577,1048832,1114112])
private def c5_7 : Palette := (14,[65537,1048832,1114112])
private def c5_8 : Palette := (14,[1,65537,69632,1114112])
private def c5_9 : Palette := (14,[65537,1048576,1114112])
private def c5_10 : Palette := (14,[65536,65537,1048577,1114112])
private def c5_11 : Palette := (14,[65537,1114112])
private def c5_12 : Palette := (14,[65537,1048577,1114112])
private def c5_13 : Palette := (14,[1,65537,1114112])
private def c5_14 : Palette := (14,[65536,65537,69632,1048576,1114113])
private def c5_15 : Palette := (14,[65537,1048576,1048832,1114113])
private def c5_16 : Palette := (14,[65536,69632,1048577,1114113])
private def c5_17 : Palette := (14,[65536,1048577,1048832,1114113])
private def c5_18 : Palette := (14,[69632,1048577,1114113])
private def c5_19 : Palette := (14,[65536,65537,1048832,1114113])
private def c5_20 : Palette := (14,[1,1048832,1114113])
private def c5_21 : Palette := (25,[272,1048832])
private def c5_22 : Palette := (26,[256,1048832,1114113])
private def c5_23 : Palette := (14,[65537,1048832,1114113])
private def c5_24 : Palette := (14,[65536,65537,1048576,1114112,1114113])
private def c5_25 : Palette := (14,[65537,1048576,1048832,1114112,1114113])
private def c5_26 : Palette := (14,[65536,1048577,1114112,1114113])
private def c5_27 : Palette := (14,[65536,1048577,1048832,1114112,1114113])
private def c5_28 : Palette := (14,[69632,1048577,1114112,1114113])
private def c5_29 : Palette := (14,[65536,65537,1114112,1114113])
private def c5_30 : Palette := (14,[1,65536,69632,1114112,1114113])
private def c5_31 : Palette := (14,[65537,1048832,1114112,1114113])
private def c5_32 : Palette := (14,[1,1048832,1114112,1114113])
private def c5_33 : Palette := (14,[65537,1048576,1114112,1114113])
private def c5_34 : Palette := (14,[1,65536,1114112,1114113])
private def c5_35 : Palette := (14,[1,1114112,1114113])
private def c5_36 : Palette := (14,[65536,1048576,1114113])
private def c5_37 : Palette := (14,[65536,1048576,1048832,1114113])
private def c5_38 : Palette := (14,[69632,1048576,1114113])
private def c5_39 : Palette := (14,[65536,1114113])
private def c5_40 : Palette := (14,[65536,1048832,1114113])
private def c5_41 : Palette := (14,[1048832,1114113])
private def c5_42 : Palette := (14,[65536,1048576,1114112,1114113])
private def c5_43 : Palette := (14,[69632,1048576,1114112,1114113])
private def c5_44 : Palette := (14,[65536,1048832,1114112,1114113])
private def c5_45 : Palette := (14,[69632,1048832,1114112,1114113])
private def c5_46 : Palette := (14,[1114112,1114113])
private theorem p5_2 : Group 2 5 (exceptions 5) [] 9 ((alphabet 2).drop 1) 4469778 :=
  closeGroup [c5_0,c5_1,c5_2,c5_3,c5_4,c5_5,c5_6,c5_6,c5_7,c5_7,c5_8,c5_9,c5_10,c5_6,c5_6,c5_11,c5_11,c5_8,c5_12,c5_12,c5_13] (by decide +kernel)
private theorem p5_5 : Group 2 5 (exceptions 5) [1114113] 8 ((alphabet 2).drop 2) 3355665 :=
  closeGroup [c5_14,c5_15,c5_15,c5_16,c5_17,c5_17,c5_18,c5_19,c5_19,c5_20,c5_21,c5_22,c5_23,c5_23,c5_21] (by decide +kernel)
private theorem p5_7 : Group 2 5 (exceptions 5) [1114113,1114112] 7 ((alphabet 2).drop 2) 2241553 :=
  closeGroup [c5_24,c5_25,c5_25,c5_26,c5_27,c5_27,c5_28,c5_28,c5_29,c5_29,c5_30,c5_31,c5_31,c5_31,c5_31,c5_31,c5_32,c5_32] (by decide +kernel)
private theorem p5_8 : Group 2 5 (exceptions 5) [1114113,1114112,1114112] 6 ((alphabet 2).drop 1) 1127441 :=
  closeGroup [c5_33,c5_33,c5_26,c5_26,c5_28,c5_28,c5_34,c5_31,c5_31,c5_31,c5_31,c5_31,c5_32,c5_32,c5_35,c5_35] (by decide +kernel)
private theorem p5_6 : Group 2 5 (exceptions 5) [1114113,1114112] 7 ((alphabet 2).drop 1) 2241553 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p5_7 p5_8
private theorem p5_4 : Group 2 5 (exceptions 5) [1114113] 8 ((alphabet 2).drop 1) 3355665 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p5_5 p5_6
private theorem p5_11 : Group 2 5 (exceptions 5) [1114113,1114113] 7 ((alphabet 2).drop 2) 2241552 :=
  closeGroup [c5_36,c5_37,c5_37,c5_38,c5_38,c5_39,c5_39,c5_40,c5_40,c5_40,c5_40,c5_40,c5_41,c5_41,c5_41,c5_41,c5_41] (by decide +kernel)
private theorem p5_12 : Group 2 5 (exceptions 5) [1114113,1114113,1114112] 6 ((alphabet 2).drop 1) 1127440 :=
  closeGroup [c5_42,c5_42,c5_43,c5_43,c5_44,c5_44,c5_44,c5_44,c5_44,c5_45,c5_45,c5_45,c5_45,c5_45,c5_45,c5_46,c5_46,c5_46,c5_46,c5_46,c5_46] (by decide +kernel)
private theorem p5_10 : Group 2 5 (exceptions 5) [1114113,1114113] 7 ((alphabet 2).drop 1) 2241552 :=
  fork (a:=1114112) (tail:=(alphabet 2).drop 2) p5_11 p5_12
private theorem p5_13 : Group 2 5 (exceptions 5) [1114113,1114113,1114113] 6 ((alphabet 2).drop 0) 1127439 :=
  closeGroup [] (by decide +kernel)
private theorem p5_9 : Group 2 5 (exceptions 5) [1114113,1114113] 7 ((alphabet 2).drop 0) 2241552 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p5_10 p5_13
private theorem p5_3 : Group 2 5 (exceptions 5) [1114113] 8 ((alphabet 2).drop 0) 3355665 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p5_4 p5_9
private theorem p5_1 : Group 2 5 (exceptions 5) [] 9 ((alphabet 2).drop 0) 4469778 :=
  fork (a:=1114113) (tail:=(alphabet 2).drop 1) p5_2 p5_3
private theorem pos5 : Possible 2 5 → Group 2 5 (exceptions 5) [] 9 (alphabet 2) (columns (row 2 5) (digit 5)) := by
  intro _
  have h : columns (row 2 5) (digit 5)=4469778 := by decide +kernel
  rw [h]; exact p5_1

theorem checked_shape : Nonempty (SevenShapeCut15.Checked 2) := by
  refine ⟨⟨exceptions,?_,?_⟩⟩
  · intro b; fin_cases b
    · exact pos0
    · exact pos1
    · exact pos2
    · exact pos3
    · exact pos4
    · exact pos5
  · intro b L m; fin_cases b
    · change L∈[xs0_96] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      subst L
      exact exceptional0_96
    · change L∈[xs1_38] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      subst L
      exact exceptional1_38
    · exact False.elim (List.not_mem_nil m)
    · exact False.elim (List.not_mem_nil m)
    · exact False.elim (List.not_mem_nil m)
    · exact False.elim (List.not_mem_nil m)

#print axioms checked_shape
end Erdos23AdjacentNine.DeletedMatching15
