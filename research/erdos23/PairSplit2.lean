import PairProfileCheck15
namespace Erdos23AdjacentNine.PairSplit2
open PairWords15
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private def x0 : List ℕ := [16846848,16846848,16777233,16777232,1048832,1048832,1,0]
private theorem n0_0 : Certified x0 62839832 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_1 : Certified x0 129944600 :=
  leaf 88 116 (by decide +kernel)
private theorem n0_2 : Certified x0 129947672 :=
  leaf 7 51 (by decide +kernel)
private theorem n0_3 : Certified x0 62840400 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_4 : Certified x0 113171992 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_5 : Certified x0 129818192 :=
  leaf 7 27 (by decide +kernel)
private theorem n0_6 : Certified x0 129916496 :=
  leaf 7 27 (by decide +kernel)
private theorem n0_7 : Certified x0 129945112 :=
  leaf 88 116 (by decide +kernel)
private theorem n0_8 : Certified x0 129948696 :=
  split 1 5 7 (by decide) n0_2 n0_1 n0_0
private theorem n0_9 : Certified x0 62840432 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_10 : Certified x0 113172056 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_11 : Certified x0 129818224 :=
  leaf 7 27 (by decide +kernel)
private theorem n0_12 : Certified x0 129916528 :=
  leaf 7 27 (by decide +kernel)
private theorem n0_13 : Certified x0 129949208 :=
  split 1 4 7 (by decide) n0_8 n0_7 n0_4
private theorem n0_14 : Certified x0 129949264 :=
  split 2 5 7 (by decide) n0_6 n0_5 n0_3
private theorem n0_15 : Certified x0 113172088 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_16 : Certified x0 121560696 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_17 : Certified x0 129949272 :=
  split 0 4 7 (by decide) n0_14 n0_13 n0_10
private theorem n0_18 : Certified x0 129949296 :=
  split 2 5 7 (by decide) n0_12 n0_11 n0_9
private theorem n0_19 : Certified x0 180280952 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_20 : Certified x0 188669560 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_21 : Certified x0 213835384 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_22 : Certified x0 222223992 :=
  leaf 7 15 (by decide +kernel)
private theorem n0_23 : Certified x0 129949304 :=
  split 0 4 6 (by decide) n0_18 n0_17 n0_16
private theorem n0_24 : Certified x0 247389816 :=
  split 5 6 7 (by decide) n0_21 n0_19 n0_15
private theorem n0_25 : Certified x0 255778424 :=
  split 5 6 7 (by decide) n0_22 n0_20 n0_16
private theorem n0_26 : Certified x0 264167032 :=
  split 4 6 7 (by decide) n0_25 n0_24 n0_23
private theorem c0 : Good x0 := ⟨264167032,by decide +kernel,n0_26⟩

private def x1 : List ℕ := [16846848,16842752,16777233,16777233,1048832,1048832,4096,0]
private theorem n1_0 : Certified x1 62905936 :=
  leaf 44 15 (by decide +kernel)
private theorem n1_1 : Certified x1 121626136 :=
  leaf 44 15 (by decide +kernel)
private theorem n1_2 : Certified x1 130012696 :=
  leaf 56 60 (by decide +kernel)
private theorem n1_3 : Certified x1 130014232 :=
  leaf 56 30 (by decide +kernel)
private theorem n1_4 : Certified x1 130014736 :=
  leaf 56 14 (by decide +kernel)
private theorem n1_5 : Certified x1 130014784 :=
  leaf 56 14 (by decide +kernel)
private theorem n1_6 : Certified x1 113237592 :=
  leaf 44 15 (by decide +kernel)
private theorem n1_7 : Certified x1 121626200 :=
  leaf 44 15 (by decide +kernel)
private theorem n1_8 : Certified x1 130014744 :=
  split 1 4 6 (by decide) n1_3 n1_2 n1_1
private theorem n1_9 : Certified x1 130014800 :=
  split 0 5 7 (by decide) n1_5 n1_4 n1_0
private theorem n1_10 : Certified x1 180346456 :=
  leaf 44 15 (by decide +kernel)
private theorem n1_11 : Certified x1 188735064 :=
  leaf 44 15 (by decide +kernel)
private theorem n1_12 : Certified x1 213900888 :=
  leaf 44 15 (by decide +kernel)
private theorem n1_13 : Certified x1 222289496 :=
  leaf 44 15 (by decide +kernel)
private theorem n1_14 : Certified x1 130014808 :=
  split 0 4 7 (by decide) n1_9 n1_8 n1_6
private theorem n1_15 : Certified x1 247455320 :=
  split 5 6 7 (by decide) n1_12 n1_10 n1_6
private theorem n1_16 : Certified x1 255843928 :=
  split 5 6 7 (by decide) n1_13 n1_11 n1_7
private theorem n1_17 : Certified x1 264232536 :=
  split 4 6 7 (by decide) n1_16 n1_15 n1_14
private theorem c1 : Good x1 := ⟨264232536,by decide +kernel,n1_17⟩

private def x2 : List ℕ := [16846848,16781312,16777233,16777217,1048832,1048832,65536,16]
private theorem n2_0 : Certified x2 121493528 :=
  leaf 7 115 (by decide +kernel)
private theorem n2_1 : Certified x2 128833560 :=
  leaf 7 75 (by decide +kernel)
private theorem n2_2 : Certified x2 129619992 :=
  leaf 56 62 (by decide +kernel)
private theorem n2_3 : Certified x2 129882136 :=
  split 3 4 6 (by decide) n2_2 n2_1 n2_0
private theorem n2_4 : Certified x2 264095768 :=
  leaf 67 112 (by decide +kernel)
private theorem n2_5 : Certified x2 264097816 :=
  leaf 7 75 (by decide +kernel)
private theorem n2_6 : Certified x2 230546456 :=
  leaf 67 112 (by decide +kernel)
private theorem n2_7 : Certified x2 264098840 :=
  leaf 7 75 (by decide +kernel)
private theorem n2_8 : Certified x2 264099864 :=
  split 1 6 7 (by decide) n2_5 n2_4 n2_3
private theorem n2_9 : Certified x2 255712792 :=
  leaf 67 112 (by decide +kernel)
private theorem n2_10 : Certified x2 264099352 :=
  leaf 7 75 (by decide +kernel)
private theorem n2_11 : Certified x2 264100888 :=
  split 1 5 6 (by decide) n2_8 n2_7 n2_6
private theorem n2_12 : Certified x2 247324248 :=
  leaf 7 75 (by decide +kernel)
private theorem n2_13 : Certified x2 264101400 :=
  split 1 4 6 (by decide) n2_11 n2_10 n2_9
private theorem n2_14 : Certified x2 264101456 :=
  leaf 67 113 (by decide +kernel)
private theorem n2_15 : Certified x2 264101464 :=
  split 0 4 7 (by decide) n2_14 n2_13 n2_12
private theorem c2 : Good x2 := ⟨264101464,by decide +kernel,n2_15⟩

private def x3 : List ℕ := [16846848,16781312,16777233,16777232,1048832,1048832,65536,1]
private theorem n3_0 : Certified x3 121493528 :=
  leaf 7 115 (by decide +kernel)
private theorem n3_1 : Certified x3 128833560 :=
  leaf 7 75 (by decide +kernel)
private theorem n3_2 : Certified x3 129619992 :=
  leaf 56 62 (by decide +kernel)
private theorem n3_3 : Certified x3 129882136 :=
  split 3 4 6 (by decide) n3_2 n3_1 n3_0
private theorem n3_4 : Certified x3 264095768 :=
  leaf 67 112 (by decide +kernel)
private theorem n3_5 : Certified x3 264097816 :=
  leaf 7 75 (by decide +kernel)
private theorem n3_6 : Certified x3 230546456 :=
  leaf 67 112 (by decide +kernel)
private theorem n3_7 : Certified x3 264098840 :=
  leaf 7 75 (by decide +kernel)
private theorem n3_8 : Certified x3 264099864 :=
  split 1 6 7 (by decide) n3_5 n3_4 n3_3
private theorem n3_9 : Certified x3 255712792 :=
  leaf 67 112 (by decide +kernel)
private theorem n3_10 : Certified x3 264099352 :=
  leaf 7 75 (by decide +kernel)
private theorem n3_11 : Certified x3 264100888 :=
  split 1 5 6 (by decide) n3_8 n3_7 n3_6
private theorem n3_12 : Certified x3 247324248 :=
  leaf 7 75 (by decide +kernel)
private theorem n3_13 : Certified x3 264101400 :=
  split 1 4 6 (by decide) n3_11 n3_10 n3_9
private theorem n3_14 : Certified x3 264101456 :=
  leaf 67 113 (by decide +kernel)
private theorem n3_15 : Certified x3 264101464 :=
  split 0 4 7 (by decide) n3_14 n3_13 n3_12
private theorem c3 : Good x3 := ⟨264101464,by decide +kernel,n3_15⟩

private def x4 : List ℕ := [16846848,16842752,16777233,16777232,1048832,1048832,4096,1]
private theorem n4_0 : Certified x4 121493528 :=
  leaf 7 115 (by decide +kernel)
private theorem n4_1 : Certified x4 128833560 :=
  leaf 7 75 (by decide +kernel)
private theorem n4_2 : Certified x4 129619992 :=
  leaf 56 62 (by decide +kernel)
private theorem n4_3 : Certified x4 129882136 :=
  split 3 4 6 (by decide) n4_2 n4_1 n4_0
private theorem n4_4 : Certified x4 264095768 :=
  leaf 67 112 (by decide +kernel)
private theorem n4_5 : Certified x4 264097816 :=
  leaf 7 75 (by decide +kernel)
private theorem n4_6 : Certified x4 230546456 :=
  leaf 67 112 (by decide +kernel)
private theorem n4_7 : Certified x4 264098840 :=
  leaf 7 75 (by decide +kernel)
private theorem n4_8 : Certified x4 264099864 :=
  split 1 6 7 (by decide) n4_5 n4_4 n4_3
private theorem n4_9 : Certified x4 255712792 :=
  leaf 67 112 (by decide +kernel)
private theorem n4_10 : Certified x4 264099352 :=
  leaf 7 75 (by decide +kernel)
private theorem n4_11 : Certified x4 264100888 :=
  split 1 5 6 (by decide) n4_8 n4_7 n4_6
private theorem n4_12 : Certified x4 247324248 :=
  leaf 7 75 (by decide +kernel)
private theorem n4_13 : Certified x4 264101400 :=
  split 1 4 6 (by decide) n4_11 n4_10 n4_9
private theorem n4_14 : Certified x4 264101456 :=
  leaf 67 113 (by decide +kernel)
private theorem n4_15 : Certified x4 264101464 :=
  split 0 4 7 (by decide) n4_14 n4_13 n4_12
private theorem c4 : Good x4 := ⟨264101464,by decide +kernel,n4_15⟩
def cases : List (List ℕ) := [x0,x1,x2,x3,x4]
theorem checked (L : List ℕ) (h : L∈cases) : Good L := by
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
#print axioms checked
end Erdos23AdjacentNine.PairSplit2
