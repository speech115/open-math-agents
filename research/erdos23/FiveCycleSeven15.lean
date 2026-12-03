import CycleSplitPosition0
import CycleSplitPosition3
import CycleSplitPosition4
import CycleSplitPosition5
import SplitPalette15
namespace Erdos23AdjacentNine.FiveCycleSeven15
open SixTraceLabels15 SixTraceBound15 SevenEdgeProfiles15 TriangleSplit15 SplitPalette15
open PentagonTraceCodes15 (digit Palette)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

private def exceptions : Label → List (List ℕ) :=
  ![CycleSplitPosition0.cases,[],[],CycleSplitPosition3.cases,CycleSplitPosition4.cases,CycleSplitPosition5.cases]
private def c0_0 : Palette := (14,[65537,1048576])
private def c0_1 : Palette := (14,[65536,65537,1048576,1048577])
private def c0_2 : Palette := (14,[65537,1048576,1048577])
private def c0_3 : Palette := (14,[65536,1048576,1048577])
private def c0_4 : Palette := (14,[1048576,1048577])
private def c0_5 : Palette := (14,[65537,1048576,1048577,1048592])
private def c0_6 : Palette := (14,[65536,1048576,1048577,1048592])
private def c0_7 : Palette := (14,[1048576,1048577,1048592])
private def c0_8 : Palette := (17,[4352,4368,1048576,1048592])
private def c0_9 : Palette := (14,[65536,1048577])
private def c0_10 : Palette := (14,[65536,1048577,1048592])
private def c0_11 : Palette := (14,[1048577,1048592])
private def c0_12 : Palette := (17,[4352,1048576,1048592])
private def c0_13 : Palette := (17,[4352,1048592])
private def c0_14 : Palette := (14,[65537,1048577,1048592])
private def c0_15 : Palette := (14,[65537,1048576,1048577,1048832])
private def c0_16 : Palette := (14,[65536,1048576,1048577,1048832])
private def c0_17 : Palette := (14,[1048576,1048577,1048832])
private def c0_18 : Palette := (17,[4112,4352,4368,1048576,1048592,1048832])
private def c0_19 : Palette := (17,[4368,1048576,1048592,1048832])
private def c0_20 : Palette := (17,[4096,4368,1048576,1048592,1048832])
private def c0_21 : Palette := (14,[65537,1048576,1048577,1048592,1048832])
private def c0_22 : Palette := (17,[272,4368,1048576,1048592,1048832])
private def c0_23 : Palette := (14,[65536,1048577,1048592,1048832])
private def c0_24 : Palette := (24,[272,1048577,1048592,1048832])
private def c0_25 : Palette := (14,[1048577,1048592,1048832])
private def c0_26 : Palette := (17,[4112,4352,1048576,1048592,1048832])
private def c0_27 : Palette := (17,[4352,4368,1048576,1048592,1048832])
private def c0_28 : Palette := (17,[4112,4352,1048592,1048832])
private def c0_29 : Palette := (17,[4096,4352,4368,1048592,1048832])
private def c0_30 : Palette := (17,[4352,4368,1048592,1048832])
private def c0_31 : Palette := (25,[272,1048577,1048592,1048832])
private def c0_32 : Palette := (17,[256,4112,4352,1048592,1048832])
private def c0_33 : Palette := (17,[16,4352,1048592,1048832])
private def c0_34 : Palette := (17,[256,4368,1048592,1048832])
private def c0_35 : Palette := (17,[4352,1048592,1048832])
private def c0_36 : Palette := (17,[4112,4368,1048576,1048832])
private def c0_37 : Palette := (14,[65536,1048577,1048832])
private def c0_38 : Palette := (14,[1048577,1048832])
private def c0_39 : Palette := (17,[4112,4368,1048576,1048592,1048832])
private def c0_40 : Palette := (17,[4096,4112,4368,1048592,1048832])
private def c0_41 : Palette := (17,[4112,4368,1048592,1048832])
private def c0_42 : Palette := (17,[256,4112,1048592,1048832])
private def c0_43 : Palette := (17,[16,4112,4352,1048592,1048832])
private def c0_44 : Palette := (17,[16,4368,1048592,1048832])
private def c0_45 : Palette := (17,[4368,1048592,1048832])
private def c0_46 : Palette := (17,[4112,1048576,1048832])
private def c0_47 : Palette := (17,[4112,1048832])
private def c0_48 : Palette := (14,[65537,1048577,1048832])
private def c0_49 : Palette := (17,[4112,1048592,1048832])
private def c0_50 : Palette := (17,[4368,1048576,1048848])
private def c0_51 : Palette := (14,[1,65536,1048576,1048577])
private def c0_52 : Palette := (14,[1,1048576,1048577])
private def c0_53 : Palette := (14,[1048576,1048577,1048848])
private def c0_54 : Palette := (14,[0,1048576,1048577])
private def c0_55 : Palette := (17,[4112,4352,1048576,1048592,1048848])
private def c0_56 : Palette := (17,[4352,4368,1048576,1048592,1048848])
private def c0_57 : Palette := (17,[4096,4352,4368,1048576,1048592,1048848])
private def c0_58 : Palette := (25,[272,1048576,1048577,1048592,1048848])
private def c0_59 : Palette := (17,[256,4368,1048576,1048592,1048848])
private def c0_60 : Palette := (28,[16,1048577,1048592,1048848])
private def c0_61 : Palette := (24,[256,272,1048577,1048592,1048848])
private def c0_62 : Palette := (14,[0,1048577,1048592])
private def c0_63 : Palette := (17,[4352,1048576,1048592,1048848])
private def c0_64 : Palette := (17,[4096,4352,1048592,1048848])
private def c0_65 : Palette := (17,[4352,1048592,1048848])
private def c0_66 : Palette := (25,[256,1048577,1048592,1048848])
private def c0_67 : Palette := (17,[4112,4352,1048576,1048832,1048848])
private def c0_68 : Palette := (17,[4112,4368,1048576,1048832,1048848])
private def c0_69 : Palette := (17,[4096,4112,4368,1048576,1048832,1048848])
private def c0_70 : Palette := (25,[272,1048576,1048577,1048832,1048848])
private def c0_71 : Palette := (17,[16,4368,1048576,1048832,1048848])
private def c0_72 : Palette := (26,[256,1048577,1048832,1048848])
private def c0_73 : Palette := (24,[16,272,1048577,1048832,1048848])
private def c0_74 : Palette := (14,[0,1048577,1048832])
private def c0_75 : Palette := (17,[4112,4352,1048576,1048592,1048832,1048848])
private def c0_76 : Palette := (17,[4368,1048576,1048592,1048832,1048848])
private def c0_77 : Palette := (17,[4096,4112,4352,1048592,1048832,1048848])
private def c0_78 : Palette := (17,[4096,4368,1048592,1048832,1048848])
private def c0_79 : Palette := (17,[4112,4352,1048592,1048832,1048848])
private def c0_80 : Palette := (25,[272,1048577,1048592,1048832,1048848])
private def c0_81 : Palette := (25,[256,1048577,1048592,1048832,1048848])
private def c0_82 : Palette := (25,[16,1048577,1048592,1048832,1048848])
private def c0_83 : Palette := (17,[4368,1048577,1048592,1048832,1048848])
private def c0_84 : Palette := (17,[4352,1048592,1048832,1048848])
private def c0_85 : Palette := (17,[4112,1048576,1048832,1048848])
private def c0_86 : Palette := (17,[4096,4112,1048832,1048848])
private def c0_87 : Palette := (17,[4112,1048832,1048848])
private def c0_88 : Palette := (25,[16,1048577,1048832,1048848])
private def c0_89 : Palette := (17,[4112,1048592,1048832,1048848])
private def c0_90 : Palette := (17,[4112,4352,1048576,1048848])
private def c0_91 : Palette := (17,[4096,4112,4352,1048576,1048848])
private def c0_92 : Palette := (17,[4096,4368,1048576,1048848])
private def c0_93 : Palette := (25,[272,1048576,1048577,1048848])
private def c0_94 : Palette := (25,[256,1048576,1048577,1048848])
private def c0_95 : Palette := (25,[16,1048576,1048577,1048848])
private def c0_96 : Palette := (17,[4368,1048576,1048577,1048848])
private def c0_97 : Palette := (24,[272,1048577,1048848])
private def c0_98 : Palette := (14,[65536,69632,1048577])
private def c0_99 : Palette := (14,[0,65536,1048577])
private def c0_100 : Palette := (24,[16,256,1048577,1048848])
private def c0_101 : Palette := (24,[256,1048577,1048848])
private def c0_102 : Palette := (24,[16,1048577,1048848])
private def c0_103 : Palette := (14,[0,1048577])
private def c0_104 : Palette := (17,[4352,1048577,1048592,1048848])
private def c0_105 : Palette := (17,[4112,1048577,1048832,1048848])
private def c0_106 : Palette := (25,[1048592,1048832,1048848])
private def c0_107 : Palette := (25,[1048576,1048848])
private def c0_108 : Palette := (25,[1048577,1048848])
private theorem p0_3 : Group 3 0 (exceptions 0) [] 9 ((alphabet 3).drop 2) 4338482 :=
  closeGroup [c0_0,c0_1,c0_2,c0_3,c0_3,c0_4,c0_0,c0_1,c0_5,c0_5,c0_3,c0_6,c0_6,c0_7,c0_7,c0_8,c0_8,c0_5,c0_5,c0_9,c0_10,c0_10,c0_11,c0_11,c0_12,c0_13,c0_14] (by decide +kernel)
private theorem p0_6 : Group 3 0 (exceptions 0) [1048832] 8 ((alphabet 3).drop 3) 3289650 :=
  closeGroup [c0_0,c0_1,c0_15,c0_15,c0_3,c0_16,c0_16,c0_17,c0_17] (by decide +kernel)
private theorem p0_8 : Group 3 0 (exceptions 0) [1048832,1048592] 7 ((alphabet 3).drop 3) 2241058 :=
  closeGroup [c0_18,c0_19,c0_19,c0_18,c0_20,c0_19,c0_21,c0_21,c0_21,c0_21,c0_19,c0_22,c0_9,c0_9,c0_23,c0_23,c0_23,c0_23,c0_23,c0_24,c0_25,c0_25,c0_25,c0_25] (by decide +kernel)
private theorem p0_9 : Group 3 0 (exceptions 0) [1048832,1048592,1048592] 6 ((alphabet 3).drop 2) 1192466 :=
  closeGroup [c0_26,c0_27,c0_27,c0_28,c0_29,c0_30,c0_31,c0_32,c0_33,c0_34,c0_30,c0_31,c0_34,c0_35,c0_35] (by decide +kernel)
private theorem p0_7 : Group 3 0 (exceptions 0) [1048832,1048592] 7 ((alphabet 3).drop 2) 2241058 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p0_8 p0_9
private theorem p0_5 : Group 3 0 (exceptions 0) [1048832] 8 ((alphabet 3).drop 2) 3289650 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p0_6 p0_7
private theorem p0_11 : Group 3 0 (exceptions 0) [1048832,1048832] 7 ((alphabet 3).drop 2) 2240818 :=
  closeGroup [c0_36,c0_36,c0_15,c0_15,c0_9,c0_37,c0_37,c0_38,c0_38,c0_26,c0_39,c0_39,c0_28,c0_40,c0_41,c0_31,c0_42,c0_43,c0_44,c0_41,c0_31,c0_44,c0_28,c0_45,c0_28,c0_45,c0_45] (by decide +kernel)
private theorem p0_12 : Group 3 0 (exceptions 0) [1048832,1048832,1048832] 6 ((alphabet 3).drop 1) 1191986 :=
  closeGroup [c0_46,c0_47,c0_48,c0_49,c0_49] (by decide +kernel)
private theorem p0_10 : Group 3 0 (exceptions 0) [1048832,1048832] 7 ((alphabet 3).drop 1) 2240818 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p0_11 p0_12
private theorem p0_4 : Group 3 0 (exceptions 0) [1048832] 8 ((alphabet 3).drop 1) 3289650 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p0_5 p0_10
private theorem p0_2 : Group 3 0 (exceptions 0) [] 9 ((alphabet 3).drop 1) 4338482 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p0_3 p0_4
private theorem p0_16 : Group 3 0 (exceptions 0) [1048848] 8 ((alphabet 3).drop 3) 3289634 :=
  closeGroup [c0_0,c0_0,c0_50,c0_1,c0_1,c0_51,c0_2,c0_2,c0_2,c0_2,c0_2,c0_52,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_3,c0_53,c0_4,c0_4,c0_4,c0_54] (by decide +kernel)
private theorem p0_18 : Group 3 0 (exceptions 0) [1048848,1048592] 7 ((alphabet 3).drop 3) 2241042 :=
  closeGroup [c0_55,c0_56,c0_56,c0_55,c0_57,c0_56,c0_58,c0_5,c0_5,c0_5,c0_56,c0_58,c0_59,c0_9,c0_9,c0_10,c0_10,c0_60,c0_10,c0_10,c0_61,c0_11,c0_60,c0_62,c0_62] (by decide +kernel)
private theorem p0_19 : Group 3 0 (exceptions 0) [1048848,1048592,1048592] 6 ((alphabet 3).drop 2) 1192450 :=
  closeGroup [c0_63,c0_63,c0_64,c0_65,c0_66,c0_65,c0_66] (by decide +kernel)
private theorem p0_17 : Group 3 0 (exceptions 0) [1048848,1048592] 7 ((alphabet 3).drop 2) 2241042 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p0_18 p0_19
private theorem p0_15 : Group 3 0 (exceptions 0) [1048848] 8 ((alphabet 3).drop 2) 3289634 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p0_16 p0_17
private theorem p0_22 : Group 3 0 (exceptions 0) [1048848,1048832] 7 ((alphabet 3).drop 3) 2240802 :=
  closeGroup [c0_67,c0_68,c0_68,c0_67,c0_69,c0_68,c0_70,c0_15,c0_15,c0_15,c0_68,c0_70,c0_71,c0_9,c0_9,c0_37,c0_72,c0_37,c0_37,c0_37,c0_73,c0_72,c0_74,c0_38,c0_74] (by decide +kernel)
private theorem p0_23 : Group 3 0 (exceptions 0) [1048848,1048832,1048592] 6 ((alphabet 3).drop 2) 1192210 :=
  closeGroup [c0_75,c0_76,c0_75,c0_76,c0_76,c0_77,c0_78,c0_79,c0_78,c0_80,c0_81,c0_82,c0_79,c0_78,c0_80,c0_81,c0_82,c0_83,c0_84,c0_84,c0_84] (by decide +kernel)
private theorem p0_21 : Group 3 0 (exceptions 0) [1048848,1048832] 7 ((alphabet 3).drop 2) 2240802 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p0_22 p0_23
private theorem p0_24 : Group 3 0 (exceptions 0) [1048848,1048832,1048832] 6 ((alphabet 3).drop 1) 1191970 :=
  closeGroup [c0_85,c0_85,c0_86,c0_87,c0_88,c0_87,c0_88,c0_89,c0_89,c0_89] (by decide +kernel)
private theorem p0_20 : Group 3 0 (exceptions 0) [1048848,1048832] 7 ((alphabet 3).drop 1) 2240802 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p0_21 p0_24
private theorem p0_14 : Group 3 0 (exceptions 0) [1048848] 8 ((alphabet 3).drop 1) 3289634 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p0_15 p0_20
private theorem p0_28 : Group 3 0 (exceptions 0) [1048848,1048848] 7 ((alphabet 3).drop 3) 2240786 :=
  closeGroup [c0_90,c0_50,c0_90,c0_50,c0_50,c0_91,c0_92,c0_90,c0_92,c0_93,c0_94,c0_95,c0_90,c0_92,c0_93,c0_94,c0_95,c0_96,c0_9,c0_9,c0_97,c0_98,c0_98,c0_99,c0_99,c0_100,c0_97,c0_101,c0_102,c0_103] (by decide +kernel)
private theorem p0_29 : Group 3 0 (exceptions 0) [1048848,1048848,1048592] 6 ((alphabet 3).drop 2) 1192194 :=
  closeGroup [c0_63,c0_63,c0_63,c0_64,c0_64,c0_66,c0_64,c0_66,c0_104] (by decide +kernel)
private theorem p0_27 : Group 3 0 (exceptions 0) [1048848,1048848] 7 ((alphabet 3).drop 2) 2240786 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p0_28 p0_29
private theorem p0_30 : Group 3 0 (exceptions 0) [1048848,1048848,1048832] 6 ((alphabet 3).drop 1) 1191954 :=
  closeGroup [c0_85,c0_85,c0_85,c0_86,c0_86,c0_88,c0_86,c0_88,c0_105,c0_106,c0_106,c0_106] (by decide +kernel)
private theorem p0_26 : Group 3 0 (exceptions 0) [1048848,1048848] 7 ((alphabet 3).drop 1) 2240786 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p0_27 p0_30
private theorem p0_31 : Group 3 0 (exceptions 0) [1048848,1048848,1048848] 6 ((alphabet 3).drop 0) 1191938 :=
  closeGroup [c0_107,c0_107,c0_107,c0_108,c0_108,c0_108,c0_108] (by decide +kernel)
private theorem p0_25 : Group 3 0 (exceptions 0) [1048848,1048848] 7 ((alphabet 3).drop 0) 2240786 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p0_26 p0_31
private theorem p0_13 : Group 3 0 (exceptions 0) [1048848] 8 ((alphabet 3).drop 0) 3289634 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p0_14 p0_25
private theorem p0_1 : Group 3 0 (exceptions 0) [] 9 ((alphabet 3).drop 0) 4338482 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p0_2 p0_13
private theorem pos0 : Possible 3 0 → Group 3 0 (exceptions 0) [] 9 (alphabet 3) (columns (row 3 0) (digit 0)) := by
  intro _
  have h : columns (row 3 0) (digit 0)=4338482 := by decide +kernel
  rw [h]; exact p0_1
private def c1_0 : Palette := (14,[65537,1048576])
private def c1_1 : Palette := (14,[65536,1048576,1048577])
private def c1_2 : Palette := (14,[1048576,1048577])
private def c1_3 : Palette := (14,[1048576,1048577,1048592])
private def c1_4 : Palette := (17,[4352,4368,1048592])
private def c1_5 : Palette := (25,[272,1048577,1048592])
private def c1_6 : Palette := (28,[1048577,1048592])
private def c1_7 : Palette := (25,[1048592])
private def c1_8 : Palette := (14,[1048576,1048577,1048832])
private def c1_9 : Palette := (17,[4368,1048576,1048592,1048832])
private def c1_10 : Palette := (14,[1048576,1048577,1048592,1048832])
private def c1_11 : Palette := (14,[0,1048576,1048577])
private def c1_12 : Palette := (17,[4112,4352,4368,1048592,1048832])
private def c1_13 : Palette := (17,[4352,4368,1048576,1048592,1048832])
private def c1_14 : Palette := (17,[4096,4352,4368,1048592,1048832])
private def c1_15 : Palette := (17,[272,4112,4352,1048592,1048832])
private def c1_16 : Palette := (25,[272,4368,1048577,1048592,1048832])
private def c1_17 : Palette := (17,[256,4112,4352,4368,1048592,1048832])
private def c1_18 : Palette := (25,[16,4368,1048577,1048592,1048832])
private def c1_19 : Palette := (17,[256,4368,1048592,1048832])
private def c1_20 : Palette := (17,[4352,4368,1048592,1048832])
private def c1_21 : Palette := (17,[4112,4352,1048592,1048832])
private def c1_22 : Palette := (14,[65537,1048576,1048832])
private def c1_23 : Palette := (14,[65536,1048576,1048577,1048832])
private def c1_24 : Palette := (17,[4112,4368,1048576,1048592,1048832])
private def c1_25 : Palette := (17,[4096,4112,4368,1048592,1048832])
private def c1_26 : Palette := (14,[1048577,1048592,1048832])
private def c1_27 : Palette := (17,[16,4368,1048592,1048832])
private def c1_28 : Palette := (17,[4112,4368,1048592,1048832])
private def c1_29 : Palette := (17,[4368,1048592,1048832])
private def c1_30 : Palette := (14,[65536,1048577,1048832])
private def c1_31 : Palette := (14,[1048577,1048832])
private def c1_32 : Palette := (10,[65537,1048832])
private def c1_33 : Palette := (14,[1,1048576])
private def c1_34 : Palette := (17,[4352,4368,1048576,1048592,1048848])
private def c1_35 : Palette := (25,[272,4368,1048576,1048577,1048592,1048848])
private def c1_36 : Palette := (17,[4112,4352,1048592,1048848])
private def c1_37 : Palette := (17,[4096,4352,4368,1048592,1048848])
private def c1_38 : Palette := (25,[272,1048577,1048592,1048848])
private def c1_39 : Palette := (17,[256,4112,4352,1048592,1048848])
private def c1_40 : Palette := (25,[16,1048577,1048592,1048848])
private def c1_41 : Palette := (25,[256,4368,1048577,1048592,1048848])
private def c1_42 : Palette := (17,[4352,4368,1048592,1048848])
private def c1_43 : Palette := (25,[1048592,1048848])
private def c1_44 : Palette := (14,[1,1048576,1048832])
private def c1_45 : Palette := (14,[0,1048576,1048577,1048832])
private def c1_46 : Palette := (17,[4112,4352,1048592,1048832,1048848])
private def c1_47 : Palette := (17,[4112,4352,4368,1048576,1048592,1048832,1048848])
private def c1_48 : Palette := (17,[4368,1048576,1048592,1048832,1048848])
private def c1_49 : Palette := (17,[4096,4112,4352,4368,1048592,1048832,1048848])
private def c1_50 : Palette := (17,[4096,4368,1048592,1048832,1048848])
private def c1_51 : Palette := (25,[272,1048577,1048592,1048832,1048848])
private def c1_52 : Palette := (17,[256,4112,4352,1048592,1048832,1048848])
private def c1_53 : Palette := (17,[16,4112,4352,1048592,1048832,1048848])
private def c1_54 : Palette := (25,[272,4368,1048577,1048592,1048832,1048848])
private def c1_55 : Palette := (25,[256,4368,1048577,1048592,1048832,1048848])
private def c1_56 : Palette := (25,[16,4368,1048577,1048592,1048832,1048848])
private def c1_57 : Palette := (17,[4112,4352,4368,1048592,1048832,1048848])
private def c1_58 : Palette := (17,[4368,1048577,1048592,1048832,1048848])
private def c1_59 : Palette := (25,[4368,1048592,1048832,1048848])
private def c1_60 : Palette := (17,[4112,4368,1048576,1048832,1048848])
private def c1_61 : Palette := (25,[272,1048577,1048832,1048848])
private def c1_62 : Palette := (26,[256,1048577,1048832,1048848])
private def c1_63 : Palette := (25,[16,4368,1048577,1048832,1048848])
private def c1_64 : Palette := (17,[4112,4368,1048832,1048848])
private def c1_65 : Palette := (17,[4112,4368,1048592,1048832,1048848])
private def c1_66 : Palette := (14,[65537,1048832])
private def c1_67 : Palette := (17,[4112,1048832,1048848])
private def c1_68 : Palette := (17,[4112,4352,4368,1048576,1048848])
private def c1_69 : Palette := (17,[4368,1048576,1048848])
private def c1_70 : Palette := (25,[272,1048576,1048577,1048848])
private def c1_71 : Palette := (14,[69632,1048576,1048577])
private def c1_72 : Palette := (25,[272,4368,1048576,1048577,1048848])
private def c1_73 : Palette := (25,[256,4368,1048576,1048577,1048848])
private def c1_74 : Palette := (25,[16,4368,1048576,1048577,1048848])
private def c1_75 : Palette := (17,[4112,4352,1048576,1048592,1048848])
private def c1_76 : Palette := (25,[4368,1048576,1048592,1048848])
private def c1_77 : Palette := (17,[4096,4112,4352,1048592,1048848])
private def c1_78 : Palette := (25,[256,1048577,1048592,1048848])
private def c1_79 : Palette := (25,[4368,1048577,1048592,1048848])
private def c1_80 : Palette := (17,[4112,4352,1048576,1048832,1048848])
private def c1_81 : Palette := (17,[4096,4112,4352,1048832,1048848])
private def c1_82 : Palette := (17,[4096,4112,4368,1048832,1048848])
private def c1_83 : Palette := (25,[256,1048577,1048832,1048848])
private def c1_84 : Palette := (25,[16,1048577,1048832,1048848])
private def c1_85 : Palette := (17,[4112,4352,1048832,1048848])
private def c1_86 : Palette := (17,[4112,4368,1048577,1048832,1048848])
private def c1_87 : Palette := (17,[4112,4352,1048576,1048848])
private def c1_88 : Palette := (25,[4368,1048576,1048848])
private def c1_89 : Palette := (17,[4096,4112,4352,1048848])
private def c1_90 : Palette := (25,[4368,1048577,1048848])
private def c1_91 : Palette := (25,[272,1048577,1048848])
private def c1_92 : Palette := (25,[256,1048577,1048848])
private def c1_93 : Palette := (25,[16,1048577,1048848])
private def c1_94 : Palette := (17,[4112,4352,1048577,1048848])
private def c1_95 : Palette := (25,[4112,1048832,1048848])
private def c1_96 : Palette := (25,[1048848])
private theorem p1_3 : Group 3 1 (exceptions 1) [] 9 ((alphabet 3).drop 2) 4277313 :=
  closeGroup [c1_0,c1_1,c1_2,c1_0,c1_1,c1_3,c1_3,c1_0,c1_1,c1_3,c1_3,c1_4,c1_4,c1_5,c1_6,c1_7] (by decide +kernel)
private theorem p1_5 : Group 3 1 (exceptions 1) [1048832] 8 ((alphabet 3).drop 2) 3228481 :=
  closeGroup [c1_0,c1_1,c1_8,c1_8,c1_0,c1_0,c1_9,c1_1,c1_1,c1_10,c1_10,c1_10,c1_10,c1_11,c1_12,c1_13,c1_13,c1_12,c1_14,c1_15,c1_16,c1_17,c1_18,c1_19,c1_20,c1_21,c1_20,c1_20] (by decide +kernel)
private theorem p1_6 : Group 3 1 (exceptions 1) [1048832,1048832] 7 ((alphabet 3).drop 1) 2179649 :=
  closeGroup [c1_22,c1_23,c1_8,c1_8,c1_12,c1_24,c1_24,c1_12,c1_25,c1_26,c1_16,c1_26,c1_26,c1_27,c1_28,c1_21,c1_12,c1_29,c1_12,c1_29,c1_22,c1_30,c1_31,c1_31,c1_21,c1_28,c1_28,c1_32] (by decide +kernel)
private theorem p1_4 : Group 3 1 (exceptions 1) [1048832] 8 ((alphabet 3).drop 1) 3228481 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p1_5 p1_6
private theorem p1_2 : Group 3 1 (exceptions 1) [] 9 ((alphabet 3).drop 1) 4277313 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p1_3 p1_4
private theorem p1_10 : Group 3 1 (exceptions 1) [1048848] 8 ((alphabet 3).drop 3) 3228465 :=
  closeGroup [c1_0,c1_0,c1_33,c1_1,c1_1,c1_2,c1_2,c1_2,c1_2,c1_11] (by decide +kernel)
private theorem p1_11 : Group 3 1 (exceptions 1) [1048848,1048592] 7 ((alphabet 3).drop 2) 2179873 :=
  closeGroup [c1_0,c1_0,c1_34,c1_1,c1_1,c1_3,c1_35,c1_3,c1_3,c1_3,c1_11,c1_36,c1_34,c1_34,c1_36,c1_37,c1_38,c1_39,c1_40,c1_41,c1_42,c1_43,c1_43] (by decide +kernel)
private theorem p1_9 : Group 3 1 (exceptions 1) [1048848] 8 ((alphabet 3).drop 2) 3228465 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p1_10 p1_11
private theorem p1_14 : Group 3 1 (exceptions 1) [1048848,1048832] 7 ((alphabet 3).drop 3) 2179633 :=
  closeGroup [c1_22,c1_22,c1_44,c1_23,c1_23,c1_8,c1_8,c1_8,c1_8,c1_8,c1_45] (by decide +kernel)
private theorem p1_15 : Group 3 1 (exceptions 1) [1048848,1048832,1048592] 6 ((alphabet 3).drop 2) 1131041 :=
  closeGroup [c1_46,c1_47,c1_48,c1_47,c1_48,c1_46,c1_49,c1_50,c1_51,c1_52,c1_53,c1_54,c1_55,c1_56,c1_57,c1_58,c1_46,c1_59,c1_46,c1_59] (by decide +kernel)
private theorem p1_13 : Group 3 1 (exceptions 1) [1048848,1048832] 7 ((alphabet 3).drop 2) 2179633 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p1_14 p1_15
private theorem p1_16 : Group 3 1 (exceptions 1) [1048848,1048832,1048832] 6 ((alphabet 3).drop 1) 1130801 :=
  closeGroup [c1_22,c1_22,c1_60,c1_30,c1_30,c1_61,c1_62,c1_31,c1_63,c1_64,c1_46,c1_65,c1_46,c1_65,c1_66,c1_67] (by decide +kernel)
private theorem p1_12 : Group 3 1 (exceptions 1) [1048848,1048832] 7 ((alphabet 3).drop 1) 2179633 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p1_13 p1_16
private theorem p1_8 : Group 3 1 (exceptions 1) [1048848] 8 ((alphabet 3).drop 1) 3228465 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p1_9 p1_12
private theorem p1_19 : Group 3 1 (exceptions 1) [1048848,1048848] 7 ((alphabet 3).drop 2) 2179617 :=
  closeGroup [c1_0,c1_0,c1_0,c1_68,c1_69,c1_1,c1_1,c1_1,c1_70,c1_71,c1_71,c1_72,c1_73,c1_74,c1_11,c1_11,c1_75,c1_76,c1_75,c1_76,c1_77,c1_37,c1_38,c1_78,c1_40,c1_36,c1_41,c1_79,c1_43,c1_43] (by decide +kernel)
private theorem p1_20 : Group 3 1 (exceptions 1) [1048848,1048848,1048832] 6 ((alphabet 3).drop 1) 1130785 :=
  closeGroup [c1_80,c1_60,c1_80,c1_60,c1_81,c1_82,c1_61,c1_83,c1_84,c1_85,c1_63,c1_86,c1_46,c1_59,c1_46,c1_59,c1_67,c1_67] (by decide +kernel)
private theorem p1_18 : Group 3 1 (exceptions 1) [1048848,1048848] 7 ((alphabet 3).drop 1) 2179617 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p1_19 p1_20
private theorem p1_21 : Group 3 1 (exceptions 1) [1048848,1048848,1048848] 6 ((alphabet 3).drop 0) 1130769 :=
  closeGroup [c1_87,c1_88,c1_87,c1_88,c1_89,c1_90,c1_91,c1_92,c1_93,c1_94,c1_90,c1_43,c1_43,c1_95,c1_95,c1_96,c1_96] (by decide +kernel)
private theorem p1_17 : Group 3 1 (exceptions 1) [1048848,1048848] 7 ((alphabet 3).drop 0) 2179617 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p1_18 p1_21
private theorem p1_7 : Group 3 1 (exceptions 1) [1048848] 8 ((alphabet 3).drop 0) 3228465 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p1_8 p1_17
private theorem p1_1 : Group 3 1 (exceptions 1) [] 9 ((alphabet 3).drop 0) 4277313 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p1_2 p1_7
private theorem pos1 : Possible 3 1 → Group 3 1 (exceptions 1) [] 9 (alphabet 3) (columns (row 3 1) (digit 1)) := by
  intro _
  have h : columns (row 3 1) (digit 1)=4277313 := by decide +kernel
  rw [h]; exact p1_1
private def c2_0 : Palette := (14,[65537,1048576])
private def c2_1 : Palette := (14,[65536,1048576,1048577])
private def c2_2 : Palette := (14,[1048576,1048577])
private def c2_3 : Palette := (14,[1048576,1048577,1048592])
private def c2_4 : Palette := (14,[65537,1048576,1048592])
private def c2_5 : Palette := (14,[65536,1048576,1048577,1048592])
private def c2_6 : Palette := (14,[65536,1048577,1048592])
private def c2_7 : Palette := (14,[1048577,1048592])
private def c2_8 : Palette := (12,[65537,1048592])
private def c2_9 : Palette := (14,[1048576,1048577,1048832])
private def c2_10 : Palette := (17,[4368,1048576,1048592,1048832])
private def c2_11 : Palette := (14,[1048576,1048577,1048592,1048832])
private def c2_12 : Palette := (14,[0,1048576,1048577])
private def c2_13 : Palette := (17,[4112,4352,4368,1048592,1048832])
private def c2_14 : Palette := (17,[4352,4368,1048576,1048592,1048832])
private def c2_15 : Palette := (17,[4096,4352,4368,1048592,1048832])
private def c2_16 : Palette := (14,[1048577,1048592,1048832])
private def c2_17 : Palette := (25,[272,4368,1048577,1048592,1048832])
private def c2_18 : Palette := (17,[256,4368,1048592,1048832])
private def c2_19 : Palette := (17,[4352,4368,1048592,1048832])
private def c2_20 : Palette := (17,[4112,4352,1048592,1048832])
private def c2_21 : Palette := (17,[4112,4368,1048576,1048592,1048832])
private def c2_22 : Palette := (17,[4096,4112,4368,1048592,1048832])
private def c2_23 : Palette := (17,[272,4112,4352,1048592,1048832])
private def c2_24 : Palette := (25,[256,4368,1048577,1048592,1048832])
private def c2_25 : Palette := (17,[16,4112,4352,4368,1048592,1048832])
private def c2_26 : Palette := (17,[16,4368,1048592,1048832])
private def c2_27 : Palette := (17,[4112,4368,1048592,1048832])
private def c2_28 : Palette := (17,[4368,1048592,1048832])
private def c2_29 : Palette := (17,[4112,4368,1048832])
private def c2_30 : Palette := (25,[272,1048577,1048832])
private def c2_31 : Palette := (26,[1048577,1048832])
private def c2_32 : Palette := (25,[1048832])
private def c2_33 : Palette := (14,[1,1048576])
private def c2_34 : Palette := (14,[1,1048576,1048592])
private def c2_35 : Palette := (14,[0,1048576,1048577,1048592])
private def c2_36 : Palette := (17,[4352,4368,1048576,1048592,1048848])
private def c2_37 : Palette := (25,[272,1048577,1048592,1048848])
private def c2_38 : Palette := (28,[16,1048577,1048592,1048848])
private def c2_39 : Palette := (25,[256,4368,1048577,1048592,1048848])
private def c2_40 : Palette := (17,[4352,4368,1048592,1048848])
private def c2_41 : Palette := (14,[65537,1048592])
private def c2_42 : Palette := (17,[4352,1048592,1048848])
private def c2_43 : Palette := (17,[4112,4368,1048576,1048832,1048848])
private def c2_44 : Palette := (25,[272,4368,1048576,1048577,1048832,1048848])
private def c2_45 : Palette := (17,[4112,4352,1048592,1048832,1048848])
private def c2_46 : Palette := (17,[4112,4352,4368,1048576,1048592,1048832,1048848])
private def c2_47 : Palette := (17,[4368,1048576,1048592,1048832,1048848])
private def c2_48 : Palette := (17,[4096,4112,4352,4368,1048592,1048832,1048848])
private def c2_49 : Palette := (17,[4096,4368,1048592,1048832,1048848])
private def c2_50 : Palette := (25,[272,1048577,1048592,1048832,1048848])
private def c2_51 : Palette := (17,[256,4112,4352,1048592,1048832,1048848])
private def c2_52 : Palette := (17,[16,4112,4352,1048592,1048832,1048848])
private def c2_53 : Palette := (25,[272,4368,1048577,1048592,1048832,1048848])
private def c2_54 : Palette := (25,[256,4368,1048577,1048592,1048832,1048848])
private def c2_55 : Palette := (25,[16,4368,1048577,1048592,1048832,1048848])
private def c2_56 : Palette := (17,[4112,4352,4368,1048592,1048832,1048848])
private def c2_57 : Palette := (17,[4368,1048577,1048592,1048832,1048848])
private def c2_58 : Palette := (17,[4352,4368,1048592,1048832,1048848])
private def c2_59 : Palette := (17,[4112,4352,1048832,1048848])
private def c2_60 : Palette := (17,[4096,4112,4368,1048832,1048848])
private def c2_61 : Palette := (25,[272,1048577,1048832,1048848])
private def c2_62 : Palette := (25,[256,1048577,1048832,1048848])
private def c2_63 : Palette := (17,[16,4112,4352,1048832,1048848])
private def c2_64 : Palette := (25,[16,4368,1048577,1048832,1048848])
private def c2_65 : Palette := (17,[4112,4368,1048832,1048848])
private def c2_66 : Palette := (25,[4368,1048592,1048832,1048848])
private def c2_67 : Palette := (25,[1048832,1048848])
private def c2_68 : Palette := (17,[4112,4352,4368,1048576,1048848])
private def c2_69 : Palette := (17,[4368,1048576,1048848])
private def c2_70 : Palette := (25,[272,1048576,1048577,1048848])
private def c2_71 : Palette := (14,[69632,1048576,1048577])
private def c2_72 : Palette := (25,[272,4368,1048576,1048577,1048848])
private def c2_73 : Palette := (25,[256,4368,1048576,1048577,1048848])
private def c2_74 : Palette := (25,[16,4368,1048576,1048577,1048848])
private def c2_75 : Palette := (17,[4112,4352,1048576,1048592,1048848])
private def c2_76 : Palette := (17,[4096,4112,4352,1048592,1048848])
private def c2_77 : Palette := (17,[4096,4352,4368,1048592,1048848])
private def c2_78 : Palette := (25,[256,1048577,1048592,1048848])
private def c2_79 : Palette := (25,[16,1048577,1048592,1048848])
private def c2_80 : Palette := (17,[4112,4352,1048592,1048848])
private def c2_81 : Palette := (17,[4352,4368,1048577,1048592,1048848])
private def c2_82 : Palette := (17,[4112,4352,1048576,1048832,1048848])
private def c2_83 : Palette := (25,[4368,1048576,1048832,1048848])
private def c2_84 : Palette := (17,[4096,4112,4352,1048832,1048848])
private def c2_85 : Palette := (25,[16,1048577,1048832,1048848])
private def c2_86 : Palette := (25,[4368,1048577,1048832,1048848])
private def c2_87 : Palette := (17,[4112,4352,1048576,1048848])
private def c2_88 : Palette := (25,[4368,1048576,1048848])
private def c2_89 : Palette := (17,[4096,4112,4352,1048848])
private def c2_90 : Palette := (25,[4368,1048577,1048848])
private def c2_91 : Palette := (25,[272,1048577,1048848])
private def c2_92 : Palette := (25,[256,1048577,1048848])
private def c2_93 : Palette := (25,[16,1048577,1048848])
private def c2_94 : Palette := (17,[4112,4352,1048577,1048848])
private def c2_95 : Palette := (25,[4352,1048592,1048848])
private def c2_96 : Palette := (25,[1048848])
private theorem p2_3 : Group 3 2 (exceptions 2) [] 9 ((alphabet 3).drop 2) 4277313 :=
  closeGroup [c2_0,c2_1,c2_2,c2_0,c2_1,c2_3,c2_3,c2_4,c2_5,c2_3,c2_3,c2_4,c2_6,c2_7,c2_7,c2_8] (by decide +kernel)
private theorem p2_5 : Group 3 2 (exceptions 2) [1048832] 8 ((alphabet 3).drop 2) 3228481 :=
  closeGroup [c2_0,c2_1,c2_9,c2_9,c2_0,c2_0,c2_10,c2_1,c2_1,c2_11,c2_11,c2_11,c2_11,c2_12,c2_13,c2_14,c2_14,c2_13,c2_15,c2_16,c2_17,c2_16,c2_16,c2_18,c2_19,c2_20,c2_19,c2_19] (by decide +kernel)
private theorem p2_6 : Group 3 2 (exceptions 2) [1048832,1048832] 7 ((alphabet 3).drop 1) 2179649 :=
  closeGroup [c2_0,c2_1,c2_9,c2_9,c2_13,c2_21,c2_21,c2_13,c2_22,c2_23,c2_17,c2_24,c2_25,c2_26,c2_27,c2_20,c2_13,c2_28,c2_13,c2_28,c2_29,c2_29,c2_30,c2_31,c2_20,c2_27,c2_27,c2_32] (by decide +kernel)
private theorem p2_4 : Group 3 2 (exceptions 2) [1048832] 8 ((alphabet 3).drop 1) 3228481 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p2_5 p2_6
private theorem p2_2 : Group 3 2 (exceptions 2) [] 9 ((alphabet 3).drop 1) 4277313 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p2_3 p2_4
private theorem p2_10 : Group 3 2 (exceptions 2) [1048848] 8 ((alphabet 3).drop 3) 3228465 :=
  closeGroup [c2_0,c2_0,c2_33,c2_1,c2_1,c2_2,c2_2,c2_2,c2_2,c2_12] (by decide +kernel)
private theorem p2_11 : Group 3 2 (exceptions 2) [1048848,1048592] 7 ((alphabet 3).drop 2) 2179873 :=
  closeGroup [c2_4,c2_4,c2_34,c2_5,c2_5,c2_3,c2_3,c2_3,c2_3,c2_3,c2_35,c2_4,c2_4,c2_36,c2_6,c2_6,c2_37,c2_7,c2_38,c2_39,c2_40,c2_41,c2_42] (by decide +kernel)
private theorem p2_9 : Group 3 2 (exceptions 2) [1048848] 8 ((alphabet 3).drop 2) 3228465 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p2_10 p2_11
private theorem p2_14 : Group 3 2 (exceptions 2) [1048848,1048832] 7 ((alphabet 3).drop 3) 2179633 :=
  closeGroup [c2_0,c2_0,c2_43,c2_1,c2_1,c2_9,c2_44,c2_9,c2_9,c2_9,c2_12] (by decide +kernel)
private theorem p2_15 : Group 3 2 (exceptions 2) [1048848,1048832,1048592] 6 ((alphabet 3).drop 2) 1131041 :=
  closeGroup [c2_45,c2_46,c2_47,c2_46,c2_47,c2_45,c2_48,c2_49,c2_50,c2_51,c2_52,c2_53,c2_54,c2_55,c2_56,c2_57,c2_45,c2_58,c2_45,c2_58] (by decide +kernel)
private theorem p2_13 : Group 3 2 (exceptions 2) [1048848,1048832] 7 ((alphabet 3).drop 2) 2179633 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p2_14 p2_15
private theorem p2_16 : Group 3 2 (exceptions 2) [1048848,1048832,1048832] 6 ((alphabet 3).drop 1) 1130801 :=
  closeGroup [c2_59,c2_43,c2_43,c2_59,c2_60,c2_61,c2_62,c2_63,c2_64,c2_65,c2_45,c2_66,c2_45,c2_66,c2_67,c2_67] (by decide +kernel)
private theorem p2_12 : Group 3 2 (exceptions 2) [1048848,1048832] 7 ((alphabet 3).drop 1) 2179633 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p2_13 p2_16
private theorem p2_8 : Group 3 2 (exceptions 2) [1048848] 8 ((alphabet 3).drop 1) 3228465 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p2_9 p2_12
private theorem p2_19 : Group 3 2 (exceptions 2) [1048848,1048848] 7 ((alphabet 3).drop 2) 2179617 :=
  closeGroup [c2_0,c2_0,c2_0,c2_68,c2_69,c2_1,c2_1,c2_1,c2_70,c2_71,c2_71,c2_72,c2_73,c2_74,c2_12,c2_12,c2_75,c2_36,c2_75,c2_36,c2_76,c2_77,c2_37,c2_78,c2_79,c2_80,c2_39,c2_81,c2_42,c2_42] (by decide +kernel)
private theorem p2_20 : Group 3 2 (exceptions 2) [1048848,1048848,1048832] 6 ((alphabet 3).drop 1) 1130785 :=
  closeGroup [c2_82,c2_83,c2_82,c2_83,c2_84,c2_60,c2_61,c2_62,c2_85,c2_59,c2_64,c2_86,c2_45,c2_66,c2_45,c2_66,c2_67,c2_67] (by decide +kernel)
private theorem p2_18 : Group 3 2 (exceptions 2) [1048848,1048848] 7 ((alphabet 3).drop 1) 2179617 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p2_19 p2_20
private theorem p2_21 : Group 3 2 (exceptions 2) [1048848,1048848,1048848] 6 ((alphabet 3).drop 0) 1130769 :=
  closeGroup [c2_87,c2_88,c2_87,c2_88,c2_89,c2_90,c2_91,c2_92,c2_93,c2_94,c2_90,c2_95,c2_95,c2_67,c2_67,c2_96,c2_96] (by decide +kernel)
private theorem p2_17 : Group 3 2 (exceptions 2) [1048848,1048848] 7 ((alphabet 3).drop 0) 2179617 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p2_18 p2_21
private theorem p2_7 : Group 3 2 (exceptions 2) [1048848] 8 ((alphabet 3).drop 0) 3228465 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p2_8 p2_17
private theorem p2_1 : Group 3 2 (exceptions 2) [] 9 ((alphabet 3).drop 0) 4277313 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p2_2 p2_7
private theorem pos2 : Possible 3 2 → Group 3 2 (exceptions 2) [] 9 (alphabet 3) (columns (row 3 2) (digit 2)) := by
  intro _
  have h : columns (row 3 2) (digit 2)=4277313 := by decide +kernel
  rw [h]; exact p2_1
private def c3_0 : Palette := (14,[65536,65537,1048576])
private def c3_1 : Palette := (14,[65537,1048576])
private def c3_2 : Palette := (14,[65536,1048576,1048577])
private def c3_3 : Palette := (14,[1048576,1048577])
private def c3_4 : Palette := (14,[65537,1048576,1048592])
private def c3_5 : Palette := (14,[65536,1048576,1048577,1048592])
private def c3_6 : Palette := (14,[1048576,1048577,1048592])
private def c3_7 : Palette := (14,[65536,1048577])
private def c3_8 : Palette := (14,[65536,1048577,1048592])
private def c3_9 : Palette := (24,[272,1048577,1048592])
private def c3_10 : Palette := (28,[272,1048577,1048592])
private def c3_11 : Palette := (14,[1048577,1048592])
private def c3_12 : Palette := (17,[4352,4368,1048592])
private def c3_13 : Palette := (25,[272,1048592])
private def c3_14 : Palette := (14,[65537,1048592])
private def c3_15 : Palette := (14,[65537,1048576,1048832])
private def c3_16 : Palette := (14,[65536,1048576,1048577,1048832])
private def c3_17 : Palette := (14,[1048576,1048577,1048832])
private def c3_18 : Palette := (17,[4368,1048576,1048592,1048832])
private def c3_19 : Palette := (14,[65537,1048576,1048592,1048832])
private def c3_20 : Palette := (14,[1,1048576,1048592,1048832])
private def c3_21 : Palette := (14,[65536,1048577,1048592,1048832])
private def c3_22 : Palette := (14,[0,65536,1048577])
private def c3_23 : Palette := (24,[272,1048577,1048592,1048832])
private def c3_24 : Palette := (14,[1048577,1048592,1048832])
private def c3_25 : Palette := (14,[0,1048577,1048592,1048832])
private def c3_26 : Palette := (17,[4112,4352,4368,1048592,1048832])
private def c3_27 : Palette := (17,[4096,4352,4368,1048592,1048832])
private def c3_28 : Palette := (17,[4352,4368,1048592,1048832])
private def c3_29 : Palette := (17,[272,4112,4352,1048592,1048832])
private def c3_30 : Palette := (25,[272,4368,1048592,1048832])
private def c3_31 : Palette := (17,[256,4112,4352,4368,1048592,1048832])
private def c3_32 : Palette := (17,[16,4352,4368,1048592,1048832])
private def c3_33 : Palette := (17,[256,4368,1048592,1048832])
private def c3_34 : Palette := (14,[65536,1048577,1048832])
private def c3_35 : Palette := (24,[272,1048577,1048832])
private def c3_36 : Palette := (26,[272,1048577,1048832])
private def c3_37 : Palette := (14,[1048577,1048832])
private def c3_38 : Palette := (17,[4096,4112,4368,1048592,1048832])
private def c3_39 : Palette := (17,[4112,4368,1048592,1048832])
private def c3_40 : Palette := (17,[256,4112,4368,1048592,1048832])
private def c3_41 : Palette := (17,[16,4112,4352,4368,1048592,1048832])
private def c3_42 : Palette := (17,[16,4368,1048592,1048832])
private def c3_43 : Palette := (17,[4112,4368,1048832])
private def c3_44 : Palette := (25,[272,1048832])
private def c3_45 : Palette := (14,[65537,1048832])
private def c3_46 : Palette := (14,[1,65536,1048576])
private def c3_47 : Palette := (14,[0,65537,1048576])
private def c3_48 : Palette := (14,[1,1048576])
private def c3_49 : Palette := (14,[0,65536,1048576,1048577])
private def c3_50 : Palette := (24,[272,1048576,1048577,1048848])
private def c3_51 : Palette := (14,[0,1048576,1048577])
private def c3_52 : Palette := (17,[4352,4368,1048576,1048592,1048848])
private def c3_53 : Palette := (25,[272,4368,1048576,1048592,1048848])
private def c3_54 : Palette := (14,[1,1048576,1048592])
private def c3_55 : Palette := (24,[272,1048577,1048592,1048848])
private def c3_56 : Palette := (24,[256,272,1048577,1048592,1048848])
private def c3_57 : Palette := (24,[16,272,1048577,1048592,1048848])
private def c3_58 : Palette := (24,[256,1048577,1048592,1048848])
private def c3_59 : Palette := (28,[16,1048577,1048592,1048848])
private def c3_60 : Palette := (14,[0,1048577,1048592])
private def c3_61 : Palette := (17,[4112,4352,1048592,1048848])
private def c3_62 : Palette := (17,[4096,4352,4368,1048592,1048848])
private def c3_63 : Palette := (17,[4352,4368,1048592,1048848])
private def c3_64 : Palette := (25,[272,1048592,1048848])
private def c3_65 : Palette := (17,[256,4112,4352,1048592,1048848])
private def c3_66 : Palette := (25,[16,1048592,1048848])
private def c3_67 : Palette := (25,[256,4368,1048592,1048848])
private def c3_68 : Palette := (17,[4112,4368,1048576,1048832,1048848])
private def c3_69 : Palette := (25,[272,4368,1048576,1048832,1048848])
private def c3_70 : Palette := (14,[1,1048576,1048832])
private def c3_71 : Palette := (24,[272,1048577,1048832,1048848])
private def c3_72 : Palette := (24,[256,272,1048577,1048832,1048848])
private def c3_73 : Palette := (24,[16,272,1048577,1048832,1048848])
private def c3_74 : Palette := (26,[256,1048577,1048832,1048848])
private def c3_75 : Palette := (14,[0,1048577,1048832])
private def c3_76 : Palette := (24,[16,1048577,1048832,1048848])
private def c3_77 : Palette := (17,[4112,4352,1048592,1048832,1048848])
private def c3_78 : Palette := (17,[4096,4112,4352,4368,1048592,1048832,1048848])
private def c3_79 : Palette := (17,[4096,4368,1048592,1048832,1048848])
private def c3_80 : Palette := (17,[4112,4352,4368,1048592,1048832,1048848])
private def c3_81 : Palette := (25,[272,1048592,1048832,1048848])
private def c3_82 : Palette := (17,[256,4112,4352,1048592,1048832,1048848])
private def c3_83 : Palette := (17,[16,4112,4352,1048592,1048832,1048848])
private def c3_84 : Palette := (25,[272,4368,1048592,1048832,1048848])
private def c3_85 : Palette := (25,[256,4368,1048592,1048832,1048848])
private def c3_86 : Palette := (25,[16,4368,1048592,1048832,1048848])
private def c3_87 : Palette := (17,[4368,1048592,1048832,1048848])
private def c3_88 : Palette := (17,[4112,4352,1048832,1048848])
private def c3_89 : Palette := (17,[4096,4112,4368,1048832,1048848])
private def c3_90 : Palette := (17,[4112,4368,1048832,1048848])
private def c3_91 : Palette := (25,[272,1048832,1048848])
private def c3_92 : Palette := (25,[256,1048832,1048848])
private def c3_93 : Palette := (17,[16,4112,4352,1048832,1048848])
private def c3_94 : Palette := (25,[16,4368,1048832,1048848])
private def c3_95 : Palette := (17,[4112,4352,4368,1048576,1048848])
private def c3_96 : Palette := (17,[4096,4368,1048576,1048848])
private def c3_97 : Palette := (25,[272,1048576,1048848])
private def c3_98 : Palette := (14,[65537,69632,1048576])
private def c3_99 : Palette := (25,[272,4368,1048576,1048848])
private def c3_100 : Palette := (25,[256,4368,1048576,1048848])
private def c3_101 : Palette := (25,[16,4368,1048576,1048848])
private def c3_102 : Palette := (14,[0,1,1048576])
private def c3_103 : Palette := (14,[65536,69632,1048577])
private def c3_104 : Palette := (24,[272,4368,1048577,1048848])
private def c3_105 : Palette := (24,[272,1048577,1048848])
private def c3_106 : Palette := (24,[256,272,1048577,1048848])
private def c3_107 : Palette := (24,[256,1048577,1048848])
private def c3_108 : Palette := (24,[16,272,1048577,1048848])
private def c3_109 : Palette := (24,[16,256,1048577,1048848])
private def c3_110 : Palette := (24,[16,1048577,1048848])
private def c3_111 : Palette := (24,[256,4368,1048577,1048848])
private def c3_112 : Palette := (24,[16,4368,1048577,1048848])
private def c3_113 : Palette := (14,[0,1048577])
private def c3_114 : Palette := (17,[4096,4112,4352,1048592,1048848])
private def c3_115 : Palette := (25,[256,1048592,1048848])
private def c3_116 : Palette := (17,[4096,4112,4352,1048832,1048848])
private def c3_117 : Palette := (25,[16,1048832,1048848])
private def c3_118 : Palette := (17,[4096,4112,4352,1048848])
private def c3_119 : Palette := (17,[4096,4368,1048848])
private def c3_120 : Palette := (25,[4368,1048848])
private def c3_121 : Palette := (25,[272,1048848])
private def c3_122 : Palette := (25,[256,1048848])
private def c3_123 : Palette := (25,[16,1048848])
private def c3_124 : Palette := (17,[4112,4352,1048848])
private theorem p3_3 : Group 3 3 (exceptions 3) [] 9 ((alphabet 3).drop 2) 3294273 :=
  closeGroup [c3_0,c3_1,c3_2,c3_2,c3_3,c3_0,c3_4,c3_4,c3_2,c3_5,c3_5,c3_6,c3_6,c3_0,c3_4,c3_4,c3_7,c3_8,c3_8,c3_9,c3_10,c3_11,c3_12,c3_13,c3_14] (by decide +kernel)
private theorem p3_6 : Group 3 3 (exceptions 3) [1048832] 8 ((alphabet 3).drop 3) 2245441 :=
  closeGroup [c3_0,c3_15,c3_15,c3_2,c3_16,c3_16,c3_17,c3_17] (by decide +kernel)
private theorem p3_8 : Group 3 3 (exceptions 3) [1048832,1048592] 7 ((alphabet 3).drop 3) 1196849 :=
  closeGroup [c3_0,c3_0,c3_18,c3_19,c3_19,c3_19,c3_19,c3_18,c3_20,c3_7,c3_7,c3_21,c3_21,c3_21,c3_21,c3_22,c3_23,c3_23,c3_24,c3_24,c3_24,c3_25] (by decide +kernel)
private theorem p3_9 : Group 3 3 (exceptions 3) [1048832,1048592,1048592] 6 ((alphabet 3).drop 2) 148257 :=
  closeGroup [c3_26,c3_27,c3_28,c3_29,c3_30,c3_31,c3_32,c3_33,c3_28,c3_30,c3_33] (by decide +kernel)
private theorem p3_7 : Group 3 3 (exceptions 3) [1048832,1048592] 7 ((alphabet 3).drop 2) 1196849 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p3_8 p3_9
private theorem p3_5 : Group 3 3 (exceptions 3) [1048832] 8 ((alphabet 3).drop 2) 2245441 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p3_6 p3_7
private theorem p3_10 : Group 3 3 (exceptions 3) [1048832,1048832] 7 ((alphabet 3).drop 1) 1196609 :=
  closeGroup [c3_0,c3_15,c3_15,c3_7,c3_34,c3_34,c3_35,c3_36,c3_37,c3_26,c3_38,c3_39,c3_29,c3_30,c3_40,c3_41,c3_42,c3_39,c3_30,c3_42,c3_43,c3_44,c3_45] (by decide +kernel)
private theorem p3_4 : Group 3 3 (exceptions 3) [1048832] 8 ((alphabet 3).drop 1) 2245441 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p3_5 p3_10
private theorem p3_2 : Group 3 3 (exceptions 3) [] 9 ((alphabet 3).drop 1) 3294273 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p3_3 p3_4
private theorem p3_14 : Group 3 3 (exceptions 3) [1048848] 8 ((alphabet 3).drop 3) 2245425 :=
  closeGroup [c3_0,c3_0,c3_46,c3_1,c3_1,c3_1,c3_1,c3_47,c3_48,c3_2,c3_2,c3_2,c3_2,c3_2,c3_2,c3_49,c3_3,c3_50,c3_3,c3_3,c3_3,c3_51] (by decide +kernel)
private theorem p3_16 : Group 3 3 (exceptions 3) [1048848,1048592] 7 ((alphabet 3).drop 3) 1196833 :=
  closeGroup [c3_0,c3_0,c3_52,c3_4,c3_53,c3_4,c3_4,c3_4,c3_52,c3_53,c3_54,c3_7,c3_7,c3_8,c3_8,c3_8,c3_8,c3_8,c3_22,c3_55,c3_56,c3_57,c3_56,c3_58,c3_59,c3_60,c3_60] (by decide +kernel)
private theorem p3_17 : Group 3 3 (exceptions 3) [1048848,1048592,1048592] 6 ((alphabet 3).drop 2) 148241 :=
  closeGroup [c3_61,c3_62,c3_63,c3_64,c3_65,c3_66,c3_67,c3_63,c3_64,c3_67] (by decide +kernel)
private theorem p3_15 : Group 3 3 (exceptions 3) [1048848,1048592] 7 ((alphabet 3).drop 2) 1196833 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p3_16 p3_17
private theorem p3_13 : Group 3 3 (exceptions 3) [1048848] 8 ((alphabet 3).drop 2) 2245425 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p3_14 p3_15
private theorem p3_20 : Group 3 3 (exceptions 3) [1048848,1048832] 7 ((alphabet 3).drop 3) 1196593 :=
  closeGroup [c3_0,c3_0,c3_68,c3_15,c3_69,c3_15,c3_15,c3_15,c3_68,c3_69,c3_70,c3_7,c3_7,c3_34,c3_34,c3_34,c3_34,c3_34,c3_22,c3_71,c3_72,c3_73,c3_73,c3_74,c3_75,c3_76,c3_75] (by decide +kernel)
private theorem p3_21 : Group 3 3 (exceptions 3) [1048848,1048832,1048592] 6 ((alphabet 3).drop 2) 148001 :=
  closeGroup [c3_77,c3_78,c3_79,c3_80,c3_79,c3_81,c3_82,c3_83,c3_84,c3_85,c3_86,c3_80,c3_79,c3_81,c3_84,c3_85,c3_86,c3_87] (by decide +kernel)
private theorem p3_19 : Group 3 3 (exceptions 3) [1048848,1048832] 7 ((alphabet 3).drop 2) 1196593 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p3_20 p3_21
private theorem p3_22 : Group 3 3 (exceptions 3) [1048848,1048832,1048832] 6 ((alphabet 3).drop 1) 147761 :=
  closeGroup [c3_88,c3_89,c3_90,c3_91,c3_92,c3_93,c3_94,c3_90,c3_91,c3_94] (by decide +kernel)
private theorem p3_18 : Group 3 3 (exceptions 3) [1048848,1048832] 7 ((alphabet 3).drop 1) 1196593 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p3_19 p3_22
private theorem p3_12 : Group 3 3 (exceptions 3) [1048848] 8 ((alphabet 3).drop 1) 2245425 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p3_13 p3_18
private theorem p3_27 : Group 3 3 (exceptions 3) [1048848,1048848] 7 ((alphabet 3).drop 4) 1196577 :=
  closeGroup [c3_0,c3_0,c3_0,c3_95,c3_96,c3_97,c3_98,c3_98,c3_99,c3_100,c3_101,c3_95,c3_96,c3_97,c3_99,c3_100,c3_101,c3_102] (by decide +kernel)
private theorem p3_28 : Group 3 3 (exceptions 3) [1048848,1048848,1048577] 6 ((alphabet 3).drop 3) 148000 :=
  closeGroup [c3_7,c3_7,c3_7,c3_103,c3_103,c3_103,c3_104,c3_103,c3_103,c3_22,c3_22,c3_105,c3_106,c3_107,c3_108,c3_109,c3_105,c3_110,c3_109,c3_104,c3_111,c3_112,c3_113] (by decide +kernel)
private theorem p3_26 : Group 3 3 (exceptions 3) [1048848,1048848] 7 ((alphabet 3).drop 3) 1196577 :=
  fork (a:=1048577) (tail:=(alphabet 3).drop 4) p3_27 p3_28
private theorem p3_29 : Group 3 3 (exceptions 3) [1048848,1048848,1048592] 6 ((alphabet 3).drop 2) 147985 :=
  closeGroup [c3_114,c3_62,c3_61,c3_62,c3_64,c3_115,c3_66,c3_61,c3_67,c3_62,c3_64,c3_115,c3_66,c3_67,c3_63] (by decide +kernel)
private theorem p3_25 : Group 3 3 (exceptions 3) [1048848,1048848] 7 ((alphabet 3).drop 2) 1196577 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p3_26 p3_29
private theorem p3_30 : Group 3 3 (exceptions 3) [1048848,1048848,1048832] 6 ((alphabet 3).drop 1) 147745 :=
  closeGroup [c3_116,c3_89,c3_88,c3_89,c3_91,c3_92,c3_117,c3_88,c3_94,c3_89,c3_91,c3_92,c3_117,c3_94,c3_90] (by decide +kernel)
private theorem p3_24 : Group 3 3 (exceptions 3) [1048848,1048848] 7 ((alphabet 3).drop 1) 1196577 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p3_25 p3_30
private theorem p3_31 : Group 3 3 (exceptions 3) [1048848,1048848,1048848] 6 ((alphabet 3).drop 0) 147729 :=
  closeGroup [c3_118,c3_119,c3_118,c3_120,c3_121,c3_122,c3_123,c3_118,c3_120,c3_121,c3_122,c3_123,c3_124,c3_120] (by decide +kernel)
private theorem p3_23 : Group 3 3 (exceptions 3) [1048848,1048848] 7 ((alphabet 3).drop 0) 1196577 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p3_24 p3_31
private theorem p3_11 : Group 3 3 (exceptions 3) [1048848] 8 ((alphabet 3).drop 0) 2245425 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p3_12 p3_23
private theorem p3_1 : Group 3 3 (exceptions 3) [] 9 ((alphabet 3).drop 0) 3294273 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p3_2 p3_11
private theorem pos3 : Possible 3 3 → Group 3 3 (exceptions 3) [] 9 (alphabet 3) (columns (row 3 3) (digit 3)) := by
  intro _
  have h : columns (row 3 3) (digit 3)=3294273 := by decide +kernel
  rw [h]; exact p3_1
private def c4_0 : Palette := (14,[65537,1048576])
private def c4_1 : Palette := (14,[1,65537,1048576])
private def c4_2 : Palette := (14,[65536,65537,1048576,1048577])
private def c4_3 : Palette := (14,[1,65536,1048576,1048577])
private def c4_4 : Palette := (14,[65537,1048576,1048577])
private def c4_5 : Palette := (14,[1,1048576,1048577])
private def c4_6 : Palette := (14,[65536,1048576,1048577])
private def c4_7 : Palette := (14,[1048576,1048577])
private def c4_8 : Palette := (14,[0,1048576,1048577])
private def c4_9 : Palette := (17,[4352,4368,1048576,1048592])
private def c4_10 : Palette := (14,[65537,1048576,1048577,1048592])
private def c4_11 : Palette := (25,[272,4368,1048576,1048577,1048592])
private def c4_12 : Palette := (14,[1,1048576,1048577,1048592])
private def c4_13 : Palette := (14,[65536,1048577])
private def c4_14 : Palette := (14,[65536,1048577,1048592])
private def c4_15 : Palette := (24,[272,1048577,1048592])
private def c4_16 : Palette := (24,[256,272,1048577,1048592])
private def c4_17 : Palette := (24,[16,272,1048577,1048592])
private def c4_18 : Palette := (14,[1048577,1048592])
private def c4_19 : Palette := (28,[16,1048577,1048592])
private def c4_20 : Palette := (14,[0,1048577,1048592])
private def c4_21 : Palette := (17,[4112,4352,1048592])
private def c4_22 : Palette := (17,[4096,4352,4368,1048592])
private def c4_23 : Palette := (17,[4352,4368,1048592])
private def c4_24 : Palette := (25,[272,1048577,1048592])
private def c4_25 : Palette := (17,[256,4112,4352,1048592])
private def c4_26 : Palette := (25,[16,1048577,1048592])
private def c4_27 : Palette := (17,[256,4096,4352,4368,1048592])
private def c4_28 : Palette := (28,[1,1048577,1048592])
private def c4_29 : Palette := (17,[4096,4352,1048592])
private def c4_30 : Palette := (17,[4352,1048592])
private def c4_31 : Palette := (17,[4112,4368,1048576,1048832])
private def c4_32 : Palette := (14,[65537,1048576,1048577,1048832])
private def c4_33 : Palette := (25,[272,4368,1048576,1048577,1048832])
private def c4_34 : Palette := (14,[1,1048576,1048577,1048832])
private def c4_35 : Palette := (14,[65536,1048577,1048832])
private def c4_36 : Palette := (24,[272,1048577,1048832])
private def c4_37 : Palette := (24,[256,272,1048577,1048832])
private def c4_38 : Palette := (24,[16,272,1048577,1048832])
private def c4_39 : Palette := (26,[256,1048577,1048832])
private def c4_40 : Palette := (14,[0,1048577,1048832])
private def c4_41 : Palette := (14,[1048577,1048832])
private def c4_42 : Palette := (17,[4112,4352,1048592,1048832])
private def c4_43 : Palette := (17,[4096,4112,4352,4368,1048592,1048832])
private def c4_44 : Palette := (17,[4096,4368,1048592,1048832])
private def c4_45 : Palette := (17,[4112,4352,4368,1048576,1048592,1048832])
private def c4_46 : Palette := (17,[4096,4368,1048576,1048592,1048832])
private def c4_47 : Palette := (17,[4368,1048576,1048592,1048832])
private def c4_48 : Palette := (17,[4112,4352,4368,1048592,1048832])
private def c4_49 : Palette := (17,[272,4096,4112,4352,1048592,1048832])
private def c4_50 : Palette := (17,[256,4112,4352,1048592,1048832])
private def c4_51 : Palette := (17,[16,4112,4352,1048592,1048832])
private def c4_52 : Palette := (25,[272,4368,1048577,1048592,1048832])
private def c4_53 : Palette := (17,[256,4096,4112,4368,1048592,1048832])
private def c4_54 : Palette := (17,[16,4096,4352,4368,1048592,1048832])
private def c4_55 : Palette := (25,[272,1048577,1048592,1048832])
private def c4_56 : Palette := (25,[256,4368,1048577,1048592,1048832])
private def c4_57 : Palette := (25,[16,4368,1048577,1048592,1048832])
private def c4_58 : Palette := (17,[4368,1048577,1048592,1048832])
private def c4_59 : Palette := (17,[4096,4112,4352,1048592,1048832])
private def c4_60 : Palette := (17,[4096,4352,4368,1048592,1048832])
private def c4_61 : Palette := (17,[4352,4368,1048592,1048832])
private def c4_62 : Palette := (17,[4112,4352,1048832])
private def c4_63 : Palette := (17,[4096,4112,4368,1048832])
private def c4_64 : Palette := (17,[4112,4368,1048832])
private def c4_65 : Palette := (25,[272,1048577,1048832])
private def c4_66 : Palette := (25,[256,1048577,1048832])
private def c4_67 : Palette := (17,[16,4112,4352,1048832])
private def c4_68 : Palette := (17,[16,4096,4112,4368,1048832])
private def c4_69 : Palette := (26,[1,1048577,1048832])
private def c4_70 : Palette := (17,[4096,4112,4368,1048592,1048832])
private def c4_71 : Palette := (17,[4112,4368,1048592,1048832])
private def c4_72 : Palette := (17,[4096,4112,1048832])
private def c4_73 : Palette := (17,[4112,1048832])
private def c4_74 : Palette := (17,[4112,4352,4368,1048576,1048848])
private def c4_75 : Palette := (17,[4096,4368,1048576,1048848])
private def c4_76 : Palette := (17,[4368,1048576,1048848])
private def c4_77 : Palette := (14,[65537,69632,1048576,1048577])
private def c4_78 : Palette := (25,[272,4368,1048576,1048577,1048848])
private def c4_79 : Palette := (25,[272,1048576,1048577,1048848])
private def c4_80 : Palette := (25,[256,4368,1048576,1048577,1048848])
private def c4_81 : Palette := (25,[16,4368,1048576,1048577,1048848])
private def c4_82 : Palette := (17,[4368,1048576,1048577,1048848])
private def c4_83 : Palette := (14,[65536,69632,1048577])
private def c4_84 : Palette := (24,[272,4368,1048577,1048848])
private def c4_85 : Palette := (14,[0,65536,1048577])
private def c4_86 : Palette := (24,[272,1048577,1048848])
private def c4_87 : Palette := (24,[256,272,1048577,1048848])
private def c4_88 : Palette := (24,[256,1048577,1048848])
private def c4_89 : Palette := (24,[16,272,1048577,1048848])
private def c4_90 : Palette := (24,[16,256,1048577,1048848])
private def c4_91 : Palette := (24,[16,1048577,1048848])
private def c4_92 : Palette := (24,[256,4368,1048577,1048848])
private def c4_93 : Palette := (24,[16,4368,1048577,1048848])
private def c4_94 : Palette := (14,[0,1048577])
private def c4_95 : Palette := (17,[4096,4112,4352,1048592,1048848])
private def c4_96 : Palette := (17,[4096,4352,4368,1048592,1048848])
private def c4_97 : Palette := (17,[4112,4352,1048576,1048592,1048848])
private def c4_98 : Palette := (17,[4096,4352,4368,1048576,1048592,1048848])
private def c4_99 : Palette := (17,[4352,4368,1048576,1048592,1048848])
private def c4_100 : Palette := (17,[4112,4352,1048592,1048848])
private def c4_101 : Palette := (25,[272,1048577,1048592,1048848])
private def c4_102 : Palette := (17,[256,4096,4112,4352,1048592,1048848])
private def c4_103 : Palette := (25,[16,1048577,1048592,1048848])
private def c4_104 : Palette := (25,[256,4368,1048577,1048592,1048848])
private def c4_105 : Palette := (25,[256,1048577,1048592,1048848])
private def c4_106 : Palette := (17,[4352,4368,1048577,1048592,1048848])
private def c4_107 : Palette := (17,[4096,4352,1048592,1048848])
private def c4_108 : Palette := (17,[4352,1048592,1048848])
private def c4_109 : Palette := (17,[4096,4112,4352,1048832,1048848])
private def c4_110 : Palette := (17,[4096,4112,4368,1048832,1048848])
private def c4_111 : Palette := (17,[4112,4352,1048576,1048832,1048848])
private def c4_112 : Palette := (17,[4096,4112,4368,1048576,1048832,1048848])
private def c4_113 : Palette := (17,[4112,4368,1048576,1048832,1048848])
private def c4_114 : Palette := (17,[4112,4352,1048832,1048848])
private def c4_115 : Palette := (25,[272,1048577,1048832,1048848])
private def c4_116 : Palette := (25,[256,1048577,1048832,1048848])
private def c4_117 : Palette := (17,[16,4096,4112,4352,1048832,1048848])
private def c4_118 : Palette := (25,[16,4368,1048577,1048832,1048848])
private def c4_119 : Palette := (25,[16,1048577,1048832,1048848])
private def c4_120 : Palette := (17,[4112,4368,1048577,1048832,1048848])
private def c4_121 : Palette := (17,[4096,4112,4352,1048592,1048832,1048848])
private def c4_122 : Palette := (25,[4368,1048592,1048832,1048848])
private def c4_123 : Palette := (17,[4112,4352,1048592,1048832,1048848])
private def c4_124 : Palette := (17,[4096,4112,1048832,1048848])
private def c4_125 : Palette := (17,[4112,1048832,1048848])
private def c4_126 : Palette := (17,[4096,4112,4352,1048848])
private def c4_127 : Palette := (25,[4368,1048576,1048848])
private def c4_128 : Palette := (17,[4096,4112,4352,1048576,1048848])
private def c4_129 : Palette := (17,[4112,4352,1048576,1048848])
private def c4_130 : Palette := (17,[4096,4368,1048848])
private def c4_131 : Palette := (25,[4368,1048577,1048848])
private def c4_132 : Palette := (25,[272,1048577,1048848])
private def c4_133 : Palette := (25,[256,1048577,1048848])
private def c4_134 : Palette := (25,[16,1048577,1048848])
private def c4_135 : Palette := (17,[4112,4352,1048577,1048848])
private def c4_136 : Palette := (25,[4352,1048592,1048848])
private def c4_137 : Palette := (25,[4112,1048832,1048848])
private def c4_138 : Palette := (25,[1048848])
private theorem p4_4 : Group 3 4 (exceptions 4) [] 9 ((alphabet 3).drop 3) 3294002 :=
  closeGroup [c4_0,c4_0,c4_1,c4_2,c4_2,c4_3,c4_4,c4_4,c4_4,c4_4,c4_4,c4_5,c4_6,c4_6,c4_6,c4_6,c4_6,c4_6,c4_6,c4_7,c4_7,c4_7,c4_7,c4_7,c4_8] (by decide +kernel)
private theorem p4_6 : Group 3 4 (exceptions 4) [1048592] 8 ((alphabet 3).drop 3) 2245410 :=
  closeGroup [c4_0,c4_0,c4_9,c4_2,c4_2,c4_9,c4_10,c4_10,c4_10,c4_10,c4_10,c4_9,c4_11,c4_12,c4_13,c4_13,c4_14,c4_14,c4_14,c4_14,c4_14,c4_14,c4_15,c4_16,c4_17,c4_16,c4_18,c4_19,c4_20,c4_20] (by decide +kernel)
private theorem p4_7 : Group 3 4 (exceptions 4) [1048592,1048592] 7 ((alphabet 3).drop 2) 1196818 :=
  closeGroup [c4_21,c4_22,c4_9,c4_21,c4_22,c4_23,c4_24,c4_25,c4_26,c4_27,c4_23,c4_24,c4_28,c4_29,c4_30] (by decide +kernel)
private theorem p4_5 : Group 3 4 (exceptions 4) [1048592] 8 ((alphabet 3).drop 2) 2245410 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p4_6 p4_7
private theorem p4_3 : Group 3 4 (exceptions 4) [] 9 ((alphabet 3).drop 2) 3294002 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p4_4 p4_5
private theorem p4_10 : Group 3 4 (exceptions 4) [1048832] 8 ((alphabet 3).drop 3) 2245170 :=
  closeGroup [c4_0,c4_0,c4_31,c4_2,c4_2,c4_31,c4_32,c4_32,c4_32,c4_32,c4_32,c4_31,c4_33,c4_34,c4_13,c4_13,c4_35,c4_35,c4_35,c4_35,c4_35,c4_35,c4_36,c4_37,c4_38,c4_38,c4_39,c4_40,c4_41,c4_40] (by decide +kernel)
private theorem p4_11 : Group 3 4 (exceptions 4) [1048832,1048592] 7 ((alphabet 3).drop 2) 1196578 :=
  closeGroup [c4_42,c4_43,c4_44,c4_45,c4_46,c4_47,c4_42,c4_43,c4_44,c4_48,c4_44,c4_49,c4_50,c4_51,c4_52,c4_53,c4_54,c4_48,c4_44,c4_55,c4_52,c4_56,c4_57,c4_58,c4_59,c4_60,c4_42,c4_60,c4_61] (by decide +kernel)
private theorem p4_9 : Group 3 4 (exceptions 4) [1048832] 8 ((alphabet 3).drop 2) 2245170 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p4_10 p4_11
private theorem p4_12 : Group 3 4 (exceptions 4) [1048832,1048832] 7 ((alphabet 3).drop 1) 1196338 :=
  closeGroup [c4_62,c4_63,c4_31,c4_62,c4_63,c4_64,c4_65,c4_66,c4_67,c4_68,c4_64,c4_65,c4_69,c4_59,c4_70,c4_42,c4_70,c4_71,c4_72,c4_73] (by decide +kernel)
private theorem p4_8 : Group 3 4 (exceptions 4) [1048832] 8 ((alphabet 3).drop 1) 2245170 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p4_9 p4_12
private theorem p4_2 : Group 3 4 (exceptions 4) [] 9 ((alphabet 3).drop 1) 3294002 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p4_3 p4_8
private theorem p4_17 : Group 3 4 (exceptions 4) [1048848] 8 ((alphabet 3).drop 4) 2245154 :=
  closeGroup [c4_0,c4_0,c4_0,c4_74,c4_75,c4_76] (by decide +kernel)
private theorem p4_19 : Group 3 4 (exceptions 4) [1048848,1048577] 7 ((alphabet 3).drop 4) 1196577 :=
  closeGroup [c4_2,c4_2,c4_2,c4_74,c4_75,c4_77,c4_77,c4_77,c4_78,c4_77,c4_77,c4_74,c4_75,c4_79,c4_78,c4_80,c4_81,c4_82] (by decide +kernel)
private theorem p4_20 : Group 3 4 (exceptions 4) [1048848,1048577,1048577] 6 ((alphabet 3).drop 3) 148000 :=
  closeGroup [c4_13,c4_13,c4_13,c4_83,c4_83,c4_83,c4_84,c4_83,c4_83,c4_85,c4_85,c4_86,c4_87,c4_88,c4_89,c4_90,c4_86,c4_91,c4_90,c4_84,c4_92,c4_93,c4_94] (by decide +kernel)
private theorem p4_18 : Group 3 4 (exceptions 4) [1048848,1048577] 7 ((alphabet 3).drop 3) 1196577 :=
  fork (a:=1048577) (tail:=(alphabet 3).drop 4) p4_19 p4_20
private theorem p4_16 : Group 3 4 (exceptions 4) [1048848] 8 ((alphabet 3).drop 3) 2245154 :=
  fork (a:=1048577) (tail:=(alphabet 3).drop 4) p4_17 p4_18
private theorem p4_21 : Group 3 4 (exceptions 4) [1048848,1048592] 7 ((alphabet 3).drop 2) 1196562 :=
  closeGroup [c4_95,c4_96,c4_97,c4_98,c4_99,c4_95,c4_96,c4_100,c4_96,c4_101,c4_102,c4_103,c4_100,c4_104,c4_96,c4_101,c4_105,c4_103,c4_104,c4_106,c4_107,c4_107,c4_108] (by decide +kernel)
private theorem p4_15 : Group 3 4 (exceptions 4) [1048848] 8 ((alphabet 3).drop 2) 2245154 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p4_16 p4_21
private theorem p4_22 : Group 3 4 (exceptions 4) [1048848,1048832] 7 ((alphabet 3).drop 1) 1196322 :=
  closeGroup [c4_109,c4_110,c4_111,c4_112,c4_113,c4_109,c4_110,c4_114,c4_110,c4_115,c4_116,c4_117,c4_114,c4_118,c4_110,c4_115,c4_116,c4_119,c4_118,c4_120,c4_121,c4_122,c4_121,c4_122,c4_123,c4_122,c4_124,c4_124,c4_125] (by decide +kernel)
private theorem p4_14 : Group 3 4 (exceptions 4) [1048848] 8 ((alphabet 3).drop 1) 2245154 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p4_15 p4_22
private theorem p4_23 : Group 3 4 (exceptions 4) [1048848,1048848] 7 ((alphabet 3).drop 0) 1196306 :=
  closeGroup [c4_126,c4_127,c4_128,c4_127,c4_129,c4_127,c4_126,c4_130,c4_126,c4_131,c4_132,c4_133,c4_134,c4_126,c4_131,c4_132,c4_133,c4_134,c4_135,c4_131,c4_136,c4_136,c4_136,c4_137,c4_137,c4_137,c4_138,c4_138,c4_138] (by decide +kernel)
private theorem p4_13 : Group 3 4 (exceptions 4) [1048848] 8 ((alphabet 3).drop 0) 2245154 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p4_14 p4_23
private theorem p4_1 : Group 3 4 (exceptions 4) [] 9 ((alphabet 3).drop 0) 3294002 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p4_2 p4_13
private theorem pos4 : Possible 3 4 → Group 3 4 (exceptions 4) [] 9 (alphabet 3) (columns (row 3 4) (digit 4)) := by
  intro _
  have h : columns (row 3 4) (digit 4)=3294002 := by decide +kernel
  rw [h]; exact p4_1
private def c5_0 : Palette := (14,[65537,1048576,1048577])
private def c5_1 : Palette := (14,[65536,1048576,1048577])
private def c5_2 : Palette := (14,[1048576,1048577])
private def c5_3 : Palette := (14,[65537,1048576,1048577,1048592])
private def c5_4 : Palette := (14,[65536,1048576,1048577,1048592])
private def c5_5 : Palette := (14,[1048576,1048577,1048592])
private def c5_6 : Palette := (14,[65536,1048577,1048592])
private def c5_7 : Palette := (14,[1048577,1048592])
private def c5_8 : Palette := (14,[65537,1048577,1048592])
private def c5_9 : Palette := (14,[65537,1048576,1048577,1048832])
private def c5_10 : Palette := (14,[65536,1048576,1048577,1048832])
private def c5_11 : Palette := (14,[1048576,1048577,1048832])
private def c5_12 : Palette := (17,[4368,1048576,1048592,1048832])
private def c5_13 : Palette := (14,[65537,1048576,1048577,1048592,1048832])
private def c5_14 : Palette := (14,[1,1048576,1048577,1048592,1048832])
private def c5_15 : Palette := (14,[65536,1048577,1048592,1048832])
private def c5_16 : Palette := (14,[1048577,1048592,1048832])
private def c5_17 : Palette := (17,[4352,4368,1048576,1048592,1048832])
private def c5_18 : Palette := (17,[4352,4368,1048592,1048832])
private def c5_19 : Palette := (17,[272,4112,4352,1048592,1048832])
private def c5_20 : Palette := (25,[272,4368,1048577,1048592,1048832])
private def c5_21 : Palette := (17,[256,4112,4352,4368,1048592,1048832])
private def c5_22 : Palette := (17,[16,4352,4368,1048592,1048832])
private def c5_23 : Palette := (17,[256,4368,1048592,1048832])
private def c5_24 : Palette := (14,[65536,1048577,1048832])
private def c5_25 : Palette := (14,[1048577,1048832])
private def c5_26 : Palette := (17,[4112,4368,1048576,1048592,1048832])
private def c5_27 : Palette := (17,[4112,4368,1048592,1048832])
private def c5_28 : Palette := (17,[256,4112,4368,1048592,1048832])
private def c5_29 : Palette := (17,[16,4112,4352,4368,1048592,1048832])
private def c5_30 : Palette := (17,[16,4368,1048592,1048832])
private def c5_31 : Palette := (17,[4112,4352,4368,1048592,1048832])
private def c5_32 : Palette := (17,[4368,1048592,1048832])
private def c5_33 : Palette := (14,[65537,1048577,1048832])
private def c5_34 : Palette := (14,[1,65537,1048576])
private def c5_35 : Palette := (14,[1,65536,1048576,1048577])
private def c5_36 : Palette := (14,[1,1048576,1048577])
private def c5_37 : Palette := (14,[1048576,1048577,1048848])
private def c5_38 : Palette := (14,[0,1048576,1048577])
private def c5_39 : Palette := (17,[4352,4368,1048576,1048592,1048848])
private def c5_40 : Palette := (25,[272,4368,1048576,1048577,1048592,1048848])
private def c5_41 : Palette := (14,[1,1048576,1048577,1048592])
private def c5_42 : Palette := (24,[272,1048577,1048592,1048848])
private def c5_43 : Palette := (28,[16,1048577,1048592,1048848])
private def c5_44 : Palette := (24,[256,272,1048577,1048592,1048848])
private def c5_45 : Palette := (14,[0,1048577,1048592])
private def c5_46 : Palette := (17,[4352,4368,1048592,1048848])
private def c5_47 : Palette := (25,[272,1048577,1048592,1048848])
private def c5_48 : Palette := (25,[16,1048577,1048592,1048848])
private def c5_49 : Palette := (25,[256,4368,1048577,1048592,1048848])
private def c5_50 : Palette := (17,[4352,1048592,1048848])
private def c5_51 : Palette := (17,[4112,4368,1048576,1048832,1048848])
private def c5_52 : Palette := (25,[272,4368,1048576,1048577,1048832,1048848])
private def c5_53 : Palette := (14,[1,1048576,1048577,1048832])
private def c5_54 : Palette := (24,[272,1048577,1048832,1048848])
private def c5_55 : Palette := (26,[256,1048577,1048832,1048848])
private def c5_56 : Palette := (24,[16,272,1048577,1048832,1048848])
private def c5_57 : Palette := (14,[0,1048577,1048832])
private def c5_58 : Palette := (17,[4112,4352,4368,1048576,1048592,1048832,1048848])
private def c5_59 : Palette := (17,[4368,1048576,1048592,1048832,1048848])
private def c5_60 : Palette := (17,[4112,4352,4368,1048592,1048832,1048848])
private def c5_61 : Palette := (17,[4096,4368,1048592,1048832,1048848])
private def c5_62 : Palette := (25,[272,1048577,1048592,1048832,1048848])
private def c5_63 : Palette := (17,[256,4112,4352,1048592,1048832,1048848])
private def c5_64 : Palette := (17,[16,4112,4352,1048592,1048832,1048848])
private def c5_65 : Palette := (25,[272,4368,1048577,1048592,1048832,1048848])
private def c5_66 : Palette := (25,[256,4368,1048577,1048592,1048832,1048848])
private def c5_67 : Palette := (25,[16,4368,1048577,1048592,1048832,1048848])
private def c5_68 : Palette := (17,[4368,1048577,1048592,1048832,1048848])
private def c5_69 : Palette := (17,[4112,4352,1048592,1048832,1048848])
private def c5_70 : Palette := (17,[4352,4368,1048592,1048832,1048848])
private def c5_71 : Palette := (17,[4112,4368,1048832,1048848])
private def c5_72 : Palette := (25,[272,1048577,1048832,1048848])
private def c5_73 : Palette := (25,[256,1048577,1048832,1048848])
private def c5_74 : Palette := (25,[16,4368,1048577,1048832,1048848])
private def c5_75 : Palette := (17,[4112,4368,1048592,1048832,1048848])
private def c5_76 : Palette := (17,[4112,1048832,1048848])
private def c5_77 : Palette := (17,[4112,4352,4368,1048576,1048848])
private def c5_78 : Palette := (17,[4368,1048576,1048848])
private def c5_79 : Palette := (17,[4096,4368,1048576,1048848])
private def c5_80 : Palette := (25,[272,1048576,1048577,1048848])
private def c5_81 : Palette := (25,[272,4368,1048576,1048577,1048848])
private def c5_82 : Palette := (25,[256,4368,1048576,1048577,1048848])
private def c5_83 : Palette := (25,[16,4368,1048576,1048577,1048848])
private def c5_84 : Palette := (17,[4368,1048576,1048577,1048848])
private def c5_85 : Palette := (14,[65536,1048577])
private def c5_86 : Palette := (24,[272,4368,1048577,1048848])
private def c5_87 : Palette := (14,[0,65536,1048577])
private def c5_88 : Palette := (24,[272,1048577,1048848])
private def c5_89 : Palette := (24,[256,272,1048577,1048848])
private def c5_90 : Palette := (24,[256,1048577,1048848])
private def c5_91 : Palette := (24,[16,272,1048577,1048848])
private def c5_92 : Palette := (24,[16,256,1048577,1048848])
private def c5_93 : Palette := (24,[16,1048577,1048848])
private def c5_94 : Palette := (24,[256,4368,1048577,1048848])
private def c5_95 : Palette := (24,[16,4368,1048577,1048848])
private def c5_96 : Palette := (17,[4368,1048577,1048848])
private def c5_97 : Palette := (17,[4112,4352,1048576,1048592,1048848])
private def c5_98 : Palette := (17,[4112,4352,1048592,1048848])
private def c5_99 : Palette := (17,[4096,4352,4368,1048592,1048848])
private def c5_100 : Palette := (25,[256,1048577,1048592,1048848])
private def c5_101 : Palette := (17,[4352,4368,1048577,1048592,1048848])
private def c5_102 : Palette := (17,[4112,4352,1048576,1048832,1048848])
private def c5_103 : Palette := (17,[4112,4352,1048832,1048848])
private def c5_104 : Palette := (17,[4096,4112,4368,1048832,1048848])
private def c5_105 : Palette := (25,[16,1048577,1048832,1048848])
private def c5_106 : Palette := (17,[4112,4368,1048577,1048832,1048848])
private def c5_107 : Palette := (25,[4368,1048592,1048832,1048848])
private def c5_108 : Palette := (17,[4112,4352,1048576,1048848])
private def c5_109 : Palette := (25,[4368,1048576,1048848])
private def c5_110 : Palette := (17,[4096,4112,4352,1048848])
private def c5_111 : Palette := (25,[4368,1048577,1048848])
private def c5_112 : Palette := (25,[272,1048577,1048848])
private def c5_113 : Palette := (25,[256,1048577,1048848])
private def c5_114 : Palette := (25,[16,1048577,1048848])
private def c5_115 : Palette := (17,[4112,4352,1048577,1048848])
private def c5_116 : Palette := (25,[4352,1048592,1048848])
private def c5_117 : Palette := (25,[4112,1048832,1048848])
private def c5_118 : Palette := (25,[1048848])
private theorem p5_3 : Group 3 5 (exceptions 5) [] 9 ((alphabet 3).drop 2) 4273218 :=
  closeGroup [c5_0,c5_1,c5_2,c5_3,c5_3,c5_4,c5_4,c5_5,c5_5,c5_3,c5_3,c5_6,c5_6,c5_7,c5_7,c5_7,c5_8,c5_8] (by decide +kernel)
private theorem p5_6 : Group 3 5 (exceptions 5) [1048832] 8 ((alphabet 3).drop 3) 3224386 :=
  closeGroup [c5_9,c5_9,c5_10,c5_10,c5_11,c5_11] (by decide +kernel)
private theorem p5_7 : Group 3 5 (exceptions 5) [1048832,1048592] 7 ((alphabet 3).drop 2) 2175794 :=
  closeGroup [c5_12,c5_12,c5_13,c5_13,c5_13,c5_13,c5_12,c5_14,c5_15,c5_15,c5_15,c5_15,c5_15,c5_16,c5_16,c5_16,c5_16,c5_16,c5_16,c5_17,c5_18,c5_19,c5_20,c5_21,c5_22,c5_23,c5_18,c5_20,c5_23,c5_18] (by decide +kernel)
private theorem p5_5 : Group 3 5 (exceptions 5) [1048832] 8 ((alphabet 3).drop 2) 3224386 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p5_6 p5_7
private theorem p5_8 : Group 3 5 (exceptions 5) [1048832,1048832] 7 ((alphabet 3).drop 1) 2175554 :=
  closeGroup [c5_9,c5_9,c5_24,c5_24,c5_25,c5_25,c5_25,c5_26,c5_27,c5_19,c5_20,c5_28,c5_29,c5_30,c5_27,c5_20,c5_30,c5_31,c5_32,c5_32,c5_33,c5_33,c5_27] (by decide +kernel)
private theorem p5_4 : Group 3 5 (exceptions 5) [1048832] 8 ((alphabet 3).drop 1) 3224386 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p5_5 p5_8
private theorem p5_2 : Group 3 5 (exceptions 5) [] 9 ((alphabet 3).drop 1) 4273218 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p5_3 p5_4
private theorem p5_12 : Group 3 5 (exceptions 5) [1048848] 8 ((alphabet 3).drop 3) 3224370 :=
  closeGroup [c5_34,c5_35,c5_0,c5_0,c5_0,c5_0,c5_0,c5_36,c5_1,c5_1,c5_1,c5_1,c5_1,c5_2,c5_37,c5_2,c5_2,c5_2,c5_38] (by decide +kernel)
private theorem p5_14 : Group 3 5 (exceptions 5) [1048848,1048592] 7 ((alphabet 3).drop 3) 2175778 :=
  closeGroup [c5_39,c5_39,c5_3,c5_3,c5_3,c5_3,c5_3,c5_39,c5_40,c5_41,c5_6,c5_6,c5_6,c5_6,c5_6,c5_6,c5_42,c5_7,c5_43,c5_44,c5_7,c5_43,c5_45,c5_45] (by decide +kernel)
private theorem p5_15 : Group 3 5 (exceptions 5) [1048848,1048592,1048592] 6 ((alphabet 3).drop 2) 1127186 :=
  closeGroup [c5_39,c5_46,c5_47,c5_8,c5_48,c5_49,c5_46,c5_47,c5_49,c5_50] (by decide +kernel)
private theorem p5_13 : Group 3 5 (exceptions 5) [1048848,1048592] 7 ((alphabet 3).drop 2) 2175778 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p5_14 p5_15
private theorem p5_11 : Group 3 5 (exceptions 5) [1048848] 8 ((alphabet 3).drop 2) 3224370 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p5_12 p5_13
private theorem p5_18 : Group 3 5 (exceptions 5) [1048848,1048832] 7 ((alphabet 3).drop 3) 2175538 :=
  closeGroup [c5_51,c5_51,c5_9,c5_9,c5_9,c5_9,c5_9,c5_51,c5_52,c5_53,c5_24,c5_24,c5_24,c5_24,c5_24,c5_24,c5_54,c5_55,c5_25,c5_56,c5_55,c5_57,c5_25,c5_57] (by decide +kernel)
private theorem p5_19 : Group 3 5 (exceptions 5) [1048848,1048832,1048592] 6 ((alphabet 3).drop 2) 1126946 :=
  closeGroup [c5_58,c5_59,c5_59,c5_60,c5_61,c5_62,c5_63,c5_64,c5_65,c5_66,c5_67,c5_60,c5_61,c5_62,c5_65,c5_66,c5_67,c5_68,c5_69,c5_70,c5_70] (by decide +kernel)
private theorem p5_17 : Group 3 5 (exceptions 5) [1048848,1048832] 7 ((alphabet 3).drop 2) 2175538 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p5_18 p5_19
private theorem p5_20 : Group 3 5 (exceptions 5) [1048848,1048832,1048832] 6 ((alphabet 3).drop 1) 1126706 :=
  closeGroup [c5_51,c5_71,c5_72,c5_73,c5_33,c5_74,c5_71,c5_72,c5_74,c5_69,c5_75,c5_75,c5_76] (by decide +kernel)
private theorem p5_16 : Group 3 5 (exceptions 5) [1048848,1048832] 7 ((alphabet 3).drop 1) 2175538 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p5_17 p5_20
private theorem p5_10 : Group 3 5 (exceptions 5) [1048848] 8 ((alphabet 3).drop 1) 3224370 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p5_11 p5_16
private theorem p5_25 : Group 3 5 (exceptions 5) [1048848,1048848] 7 ((alphabet 3).drop 4) 2175522 :=
  closeGroup [c5_77,c5_78,c5_78] (by decide +kernel)
private theorem p5_27 : Group 3 5 (exceptions 5) [1048848,1048848,1048577] 6 ((alphabet 3).drop 4) 1126945 :=
  closeGroup [c5_77,c5_79,c5_80,c5_0,c5_0,c5_81,c5_82,c5_83,c5_77,c5_79,c5_80,c5_81,c5_82,c5_83,c5_84] (by decide +kernel)
private theorem p5_28 : Group 3 5 (exceptions 5) [1048848,1048848,1048577,1048577] 5 ((alphabet 3).drop 3) 78368 :=
  closeGroup [c5_85,c5_85,c5_85,c5_86,c5_85,c5_85,c5_87,c5_87,c5_88,c5_89,c5_90,c5_91,c5_92,c5_88,c5_93,c5_92,c5_86,c5_94,c5_95,c5_96] (by decide +kernel)
private theorem p5_26 : Group 3 5 (exceptions 5) [1048848,1048848,1048577] 6 ((alphabet 3).drop 3) 1126945 :=
  fork (a:=1048577) (tail:=(alphabet 3).drop 4) p5_27 p5_28
private theorem p5_24 : Group 3 5 (exceptions 5) [1048848,1048848] 7 ((alphabet 3).drop 3) 2175522 :=
  fork (a:=1048577) (tail:=(alphabet 3).drop 4) p5_25 p5_26
private theorem p5_29 : Group 3 5 (exceptions 5) [1048848,1048848,1048592] 6 ((alphabet 3).drop 2) 1126930 :=
  closeGroup [c5_97,c5_39,c5_39,c5_98,c5_99,c5_47,c5_100,c5_48,c5_98,c5_49,c5_99,c5_47,c5_100,c5_48,c5_49,c5_101,c5_50,c5_50] (by decide +kernel)
private theorem p5_23 : Group 3 5 (exceptions 5) [1048848,1048848] 7 ((alphabet 3).drop 2) 2175522 :=
  fork (a:=1048592) (tail:=(alphabet 3).drop 3) p5_24 p5_29
private theorem p5_30 : Group 3 5 (exceptions 5) [1048848,1048848,1048832] 6 ((alphabet 3).drop 1) 1126690 :=
  closeGroup [c5_102,c5_51,c5_51,c5_103,c5_104,c5_72,c5_73,c5_105,c5_103,c5_74,c5_104,c5_72,c5_73,c5_105,c5_74,c5_106,c5_69,c5_107,c5_69,c5_107,c5_76,c5_76] (by decide +kernel)
private theorem p5_22 : Group 3 5 (exceptions 5) [1048848,1048848] 7 ((alphabet 3).drop 1) 2175522 :=
  fork (a:=1048832) (tail:=(alphabet 3).drop 2) p5_23 p5_30
private theorem p5_31 : Group 3 5 (exceptions 5) [1048848,1048848,1048848] 6 ((alphabet 3).drop 0) 1126674 :=
  closeGroup [c5_108,c5_109,c5_108,c5_109,c5_110,c5_111,c5_112,c5_113,c5_114,c5_110,c5_111,c5_112,c5_113,c5_114,c5_115,c5_111,c5_116,c5_116,c5_117,c5_117,c5_118,c5_118] (by decide +kernel)
private theorem p5_21 : Group 3 5 (exceptions 5) [1048848,1048848] 7 ((alphabet 3).drop 0) 2175522 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p5_22 p5_31
private theorem p5_9 : Group 3 5 (exceptions 5) [1048848] 8 ((alphabet 3).drop 0) 3224370 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p5_10 p5_21
private theorem p5_1 : Group 3 5 (exceptions 5) [] 9 ((alphabet 3).drop 0) 4273218 :=
  fork (a:=1048848) (tail:=(alphabet 3).drop 1) p5_2 p5_9
private theorem pos5 : Possible 3 5 → Group 3 5 (exceptions 5) [] 9 (alphabet 3) (columns (row 3 5) (digit 5)) := by
  intro _
  have h : columns (row 3 5) (digit 5)=4273218 := by decide +kernel
  rw [h]; exact p5_1

theorem checked_shape : Nonempty (SevenShapeCut15.Checked 3) := by
  refine ⟨⟨exceptions,?_,?_⟩⟩
  · intro b; fin_cases b
    · exact pos0
    · exact pos1
    · exact pos2
    · exact pos3
    · exact pos4
    · exact pos5
  · intro b L m; fin_cases b
    · exact CycleSplitPosition0.certificates L m
    · exact False.elim (List.not_mem_nil m)
    · exact False.elim (List.not_mem_nil m)
    · exact CycleSplitPosition3.certificates L m
    · exact CycleSplitPosition4.certificates L m
    · exact CycleSplitPosition5.certificates L m

#print axioms checked_shape
end Erdos23AdjacentNine.FiveCycleSeven15
