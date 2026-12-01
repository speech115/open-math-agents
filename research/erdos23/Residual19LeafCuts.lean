import Residual19LeafData

/-! Check the 836 admissible attachments. The degree flags used to select
them are independently verified against the adjacency matrix of each core. -/
namespace Erdos23Leaf19
open Finset TriangleFreeNeighborhoodCut Erdos23Puncture21

private def degreeOf (t : Fin 116) (i : Fin 10) := ∑ j, (coreAdj t i j).toNat
private def one (t : Fin 116) (y : Fin 10) :=
  if allowed t y then decide (CutCertificate (pair t y) (cuts t y) (charge t y) 10 17) else true
private def checkCore (t : Fin 116) :=
  (decide (degreeOf t (root t) = 1) && (List.finRange 10).all
    (fun i => !marked t i || decide (degreeOf t i = 1))) &&
    (List.finRange 10).all (one t)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
private theorem c0 : checkCore 0 = true := by decide +kernel
private theorem c1 : checkCore 1 = true := by decide +kernel
private theorem c2 : checkCore 2 = true := by decide +kernel
private theorem c3 : checkCore 3 = true := by decide +kernel
private theorem c4 : checkCore 4 = true := by decide +kernel
private theorem c5 : checkCore 5 = true := by decide +kernel
private theorem c6 : checkCore 6 = true := by decide +kernel
private theorem c7 : checkCore 7 = true := by decide +kernel
private theorem c8 : checkCore 8 = true := by decide +kernel
private theorem c9 : checkCore 9 = true := by decide +kernel
private theorem c10 : checkCore 10 = true := by decide +kernel
private theorem c11 : checkCore 11 = true := by decide +kernel
private theorem c12 : checkCore 12 = true := by decide +kernel
private theorem c13 : checkCore 13 = true := by decide +kernel
private theorem c14 : checkCore 14 = true := by decide +kernel
private theorem c15 : checkCore 15 = true := by decide +kernel
private theorem c16 : checkCore 16 = true := by decide +kernel
private theorem c17 : checkCore 17 = true := by decide +kernel
private theorem c18 : checkCore 18 = true := by decide +kernel
private theorem c19 : checkCore 19 = true := by decide +kernel
private theorem c20 : checkCore 20 = true := by decide +kernel
private theorem c21 : checkCore 21 = true := by decide +kernel
private theorem c22 : checkCore 22 = true := by decide +kernel
private theorem c23 : checkCore 23 = true := by decide +kernel
private theorem c24 : checkCore 24 = true := by decide +kernel
private theorem c25 : checkCore 25 = true := by decide +kernel
private theorem c26 : checkCore 26 = true := by decide +kernel
private theorem c27 : checkCore 27 = true := by decide +kernel
private theorem c28 : checkCore 28 = true := by decide +kernel
private theorem c29 : checkCore 29 = true := by decide +kernel
private theorem c30 : checkCore 30 = true := by decide +kernel
private theorem c31 : checkCore 31 = true := by decide +kernel
private theorem c32 : checkCore 32 = true := by decide +kernel
private theorem c33 : checkCore 33 = true := by decide +kernel
private theorem c34 : checkCore 34 = true := by decide +kernel
private theorem c35 : checkCore 35 = true := by decide +kernel
private theorem c36 : checkCore 36 = true := by decide +kernel
private theorem c37 : checkCore 37 = true := by decide +kernel
private theorem c38 : checkCore 38 = true := by decide +kernel
private theorem c39 : checkCore 39 = true := by decide +kernel
private theorem c40 : checkCore 40 = true := by decide +kernel
private theorem c41 : checkCore 41 = true := by decide +kernel
private theorem c42 : checkCore 42 = true := by decide +kernel
private theorem c43 : checkCore 43 = true := by decide +kernel
private theorem c44 : checkCore 44 = true := by decide +kernel
private theorem c45 : checkCore 45 = true := by decide +kernel
private theorem c46 : checkCore 46 = true := by decide +kernel
private theorem c47 : checkCore 47 = true := by decide +kernel
private theorem c48 : checkCore 48 = true := by decide +kernel
private theorem c49 : checkCore 49 = true := by decide +kernel
private theorem c50 : checkCore 50 = true := by decide +kernel
private theorem c51 : checkCore 51 = true := by decide +kernel
private theorem c52 : checkCore 52 = true := by decide +kernel
private theorem c53 : checkCore 53 = true := by decide +kernel
private theorem c54 : checkCore 54 = true := by decide +kernel
private theorem c55 : checkCore 55 = true := by decide +kernel
private theorem c56 : checkCore 56 = true := by decide +kernel
private theorem c57 : checkCore 57 = true := by decide +kernel
private theorem c58 : checkCore 58 = true := by decide +kernel
private theorem c59 : checkCore 59 = true := by decide +kernel
private theorem c60 : checkCore 60 = true := by decide +kernel
private theorem c61 : checkCore 61 = true := by decide +kernel
private theorem c62 : checkCore 62 = true := by decide +kernel
private theorem c63 : checkCore 63 = true := by decide +kernel
private theorem c64 : checkCore 64 = true := by decide +kernel
private theorem c65 : checkCore 65 = true := by decide +kernel
private theorem c66 : checkCore 66 = true := by decide +kernel
private theorem c67 : checkCore 67 = true := by decide +kernel
private theorem c68 : checkCore 68 = true := by decide +kernel
private theorem c69 : checkCore 69 = true := by decide +kernel
private theorem c70 : checkCore 70 = true := by decide +kernel
private theorem c71 : checkCore 71 = true := by decide +kernel
private theorem c72 : checkCore 72 = true := by decide +kernel
private theorem c73 : checkCore 73 = true := by decide +kernel
private theorem c74 : checkCore 74 = true := by decide +kernel
private theorem c75 : checkCore 75 = true := by decide +kernel
private theorem c76 : checkCore 76 = true := by decide +kernel
private theorem c77 : checkCore 77 = true := by decide +kernel
private theorem c78 : checkCore 78 = true := by decide +kernel
private theorem c79 : checkCore 79 = true := by decide +kernel
private theorem c80 : checkCore 80 = true := by decide +kernel
private theorem c81 : checkCore 81 = true := by decide +kernel
private theorem c82 : checkCore 82 = true := by decide +kernel
private theorem c83 : checkCore 83 = true := by decide +kernel
private theorem c84 : checkCore 84 = true := by decide +kernel
private theorem c85 : checkCore 85 = true := by decide +kernel
private theorem c86 : checkCore 86 = true := by decide +kernel
private theorem c87 : checkCore 87 = true := by decide +kernel
private theorem c88 : checkCore 88 = true := by decide +kernel
private theorem c89 : checkCore 89 = true := by decide +kernel
private theorem c90 : checkCore 90 = true := by decide +kernel
private theorem c91 : checkCore 91 = true := by decide +kernel
private theorem c92 : checkCore 92 = true := by decide +kernel
private theorem c93 : checkCore 93 = true := by decide +kernel
private theorem c94 : checkCore 94 = true := by decide +kernel
private theorem c95 : checkCore 95 = true := by decide +kernel
private theorem c96 : checkCore 96 = true := by decide +kernel
private theorem c97 : checkCore 97 = true := by decide +kernel
private theorem c98 : checkCore 98 = true := by decide +kernel
private theorem c99 : checkCore 99 = true := by decide +kernel
private theorem c100 : checkCore 100 = true := by decide +kernel
private theorem c101 : checkCore 101 = true := by decide +kernel
private theorem c102 : checkCore 102 = true := by decide +kernel
private theorem c103 : checkCore 103 = true := by decide +kernel
private theorem c104 : checkCore 104 = true := by decide +kernel
private theorem c105 : checkCore 105 = true := by decide +kernel
private theorem c106 : checkCore 106 = true := by decide +kernel
private theorem c107 : checkCore 107 = true := by decide +kernel
private theorem c108 : checkCore 108 = true := by decide +kernel
private theorem c109 : checkCore 109 = true := by decide +kernel
private theorem c110 : checkCore 110 = true := by decide +kernel
private theorem c111 : checkCore 111 = true := by decide +kernel
private theorem c112 : checkCore 112 = true := by decide +kernel
private theorem c113 : checkCore 113 = true := by decide +kernel
private theorem c114 : checkCore 114 = true := by decide +kernel
private theorem c115 : checkCore 115 = true := by decide +kernel
private theorem allCores : run (fun i => checkCore (Fin.ofNat 116 i)) 116 = true := by
  apply (@Bool.and_eq_true_iff (checkCore 115) (run (fun i => checkCore (Fin.ofNat 116 i)) 115)).mpr
  refine ⟨c115,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 114) (run (fun i => checkCore (Fin.ofNat 116 i)) 114)).mpr
  refine ⟨c114,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 113) (run (fun i => checkCore (Fin.ofNat 116 i)) 113)).mpr
  refine ⟨c113,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 112) (run (fun i => checkCore (Fin.ofNat 116 i)) 112)).mpr
  refine ⟨c112,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 111) (run (fun i => checkCore (Fin.ofNat 116 i)) 111)).mpr
  refine ⟨c111,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 110) (run (fun i => checkCore (Fin.ofNat 116 i)) 110)).mpr
  refine ⟨c110,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 109) (run (fun i => checkCore (Fin.ofNat 116 i)) 109)).mpr
  refine ⟨c109,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 108) (run (fun i => checkCore (Fin.ofNat 116 i)) 108)).mpr
  refine ⟨c108,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 107) (run (fun i => checkCore (Fin.ofNat 116 i)) 107)).mpr
  refine ⟨c107,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 106) (run (fun i => checkCore (Fin.ofNat 116 i)) 106)).mpr
  refine ⟨c106,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 105) (run (fun i => checkCore (Fin.ofNat 116 i)) 105)).mpr
  refine ⟨c105,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 104) (run (fun i => checkCore (Fin.ofNat 116 i)) 104)).mpr
  refine ⟨c104,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 103) (run (fun i => checkCore (Fin.ofNat 116 i)) 103)).mpr
  refine ⟨c103,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 102) (run (fun i => checkCore (Fin.ofNat 116 i)) 102)).mpr
  refine ⟨c102,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 101) (run (fun i => checkCore (Fin.ofNat 116 i)) 101)).mpr
  refine ⟨c101,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 100) (run (fun i => checkCore (Fin.ofNat 116 i)) 100)).mpr
  refine ⟨c100,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 99) (run (fun i => checkCore (Fin.ofNat 116 i)) 99)).mpr
  refine ⟨c99,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 98) (run (fun i => checkCore (Fin.ofNat 116 i)) 98)).mpr
  refine ⟨c98,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 97) (run (fun i => checkCore (Fin.ofNat 116 i)) 97)).mpr
  refine ⟨c97,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 96) (run (fun i => checkCore (Fin.ofNat 116 i)) 96)).mpr
  refine ⟨c96,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 95) (run (fun i => checkCore (Fin.ofNat 116 i)) 95)).mpr
  refine ⟨c95,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 94) (run (fun i => checkCore (Fin.ofNat 116 i)) 94)).mpr
  refine ⟨c94,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 93) (run (fun i => checkCore (Fin.ofNat 116 i)) 93)).mpr
  refine ⟨c93,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 92) (run (fun i => checkCore (Fin.ofNat 116 i)) 92)).mpr
  refine ⟨c92,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 91) (run (fun i => checkCore (Fin.ofNat 116 i)) 91)).mpr
  refine ⟨c91,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 90) (run (fun i => checkCore (Fin.ofNat 116 i)) 90)).mpr
  refine ⟨c90,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 89) (run (fun i => checkCore (Fin.ofNat 116 i)) 89)).mpr
  refine ⟨c89,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 88) (run (fun i => checkCore (Fin.ofNat 116 i)) 88)).mpr
  refine ⟨c88,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 87) (run (fun i => checkCore (Fin.ofNat 116 i)) 87)).mpr
  refine ⟨c87,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 86) (run (fun i => checkCore (Fin.ofNat 116 i)) 86)).mpr
  refine ⟨c86,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 85) (run (fun i => checkCore (Fin.ofNat 116 i)) 85)).mpr
  refine ⟨c85,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 84) (run (fun i => checkCore (Fin.ofNat 116 i)) 84)).mpr
  refine ⟨c84,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 83) (run (fun i => checkCore (Fin.ofNat 116 i)) 83)).mpr
  refine ⟨c83,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 82) (run (fun i => checkCore (Fin.ofNat 116 i)) 82)).mpr
  refine ⟨c82,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 81) (run (fun i => checkCore (Fin.ofNat 116 i)) 81)).mpr
  refine ⟨c81,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 80) (run (fun i => checkCore (Fin.ofNat 116 i)) 80)).mpr
  refine ⟨c80,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 79) (run (fun i => checkCore (Fin.ofNat 116 i)) 79)).mpr
  refine ⟨c79,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 78) (run (fun i => checkCore (Fin.ofNat 116 i)) 78)).mpr
  refine ⟨c78,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 77) (run (fun i => checkCore (Fin.ofNat 116 i)) 77)).mpr
  refine ⟨c77,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 76) (run (fun i => checkCore (Fin.ofNat 116 i)) 76)).mpr
  refine ⟨c76,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 75) (run (fun i => checkCore (Fin.ofNat 116 i)) 75)).mpr
  refine ⟨c75,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 74) (run (fun i => checkCore (Fin.ofNat 116 i)) 74)).mpr
  refine ⟨c74,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 73) (run (fun i => checkCore (Fin.ofNat 116 i)) 73)).mpr
  refine ⟨c73,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 72) (run (fun i => checkCore (Fin.ofNat 116 i)) 72)).mpr
  refine ⟨c72,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 71) (run (fun i => checkCore (Fin.ofNat 116 i)) 71)).mpr
  refine ⟨c71,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 70) (run (fun i => checkCore (Fin.ofNat 116 i)) 70)).mpr
  refine ⟨c70,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 69) (run (fun i => checkCore (Fin.ofNat 116 i)) 69)).mpr
  refine ⟨c69,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 68) (run (fun i => checkCore (Fin.ofNat 116 i)) 68)).mpr
  refine ⟨c68,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 67) (run (fun i => checkCore (Fin.ofNat 116 i)) 67)).mpr
  refine ⟨c67,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 66) (run (fun i => checkCore (Fin.ofNat 116 i)) 66)).mpr
  refine ⟨c66,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 65) (run (fun i => checkCore (Fin.ofNat 116 i)) 65)).mpr
  refine ⟨c65,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 64) (run (fun i => checkCore (Fin.ofNat 116 i)) 64)).mpr
  refine ⟨c64,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 63) (run (fun i => checkCore (Fin.ofNat 116 i)) 63)).mpr
  refine ⟨c63,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 62) (run (fun i => checkCore (Fin.ofNat 116 i)) 62)).mpr
  refine ⟨c62,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 61) (run (fun i => checkCore (Fin.ofNat 116 i)) 61)).mpr
  refine ⟨c61,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 60) (run (fun i => checkCore (Fin.ofNat 116 i)) 60)).mpr
  refine ⟨c60,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 59) (run (fun i => checkCore (Fin.ofNat 116 i)) 59)).mpr
  refine ⟨c59,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 58) (run (fun i => checkCore (Fin.ofNat 116 i)) 58)).mpr
  refine ⟨c58,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 57) (run (fun i => checkCore (Fin.ofNat 116 i)) 57)).mpr
  refine ⟨c57,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 56) (run (fun i => checkCore (Fin.ofNat 116 i)) 56)).mpr
  refine ⟨c56,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 55) (run (fun i => checkCore (Fin.ofNat 116 i)) 55)).mpr
  refine ⟨c55,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 54) (run (fun i => checkCore (Fin.ofNat 116 i)) 54)).mpr
  refine ⟨c54,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 53) (run (fun i => checkCore (Fin.ofNat 116 i)) 53)).mpr
  refine ⟨c53,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 52) (run (fun i => checkCore (Fin.ofNat 116 i)) 52)).mpr
  refine ⟨c52,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 51) (run (fun i => checkCore (Fin.ofNat 116 i)) 51)).mpr
  refine ⟨c51,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 50) (run (fun i => checkCore (Fin.ofNat 116 i)) 50)).mpr
  refine ⟨c50,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 49) (run (fun i => checkCore (Fin.ofNat 116 i)) 49)).mpr
  refine ⟨c49,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 48) (run (fun i => checkCore (Fin.ofNat 116 i)) 48)).mpr
  refine ⟨c48,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 47) (run (fun i => checkCore (Fin.ofNat 116 i)) 47)).mpr
  refine ⟨c47,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 46) (run (fun i => checkCore (Fin.ofNat 116 i)) 46)).mpr
  refine ⟨c46,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 45) (run (fun i => checkCore (Fin.ofNat 116 i)) 45)).mpr
  refine ⟨c45,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 44) (run (fun i => checkCore (Fin.ofNat 116 i)) 44)).mpr
  refine ⟨c44,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 43) (run (fun i => checkCore (Fin.ofNat 116 i)) 43)).mpr
  refine ⟨c43,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 42) (run (fun i => checkCore (Fin.ofNat 116 i)) 42)).mpr
  refine ⟨c42,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 41) (run (fun i => checkCore (Fin.ofNat 116 i)) 41)).mpr
  refine ⟨c41,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 40) (run (fun i => checkCore (Fin.ofNat 116 i)) 40)).mpr
  refine ⟨c40,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 39) (run (fun i => checkCore (Fin.ofNat 116 i)) 39)).mpr
  refine ⟨c39,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 38) (run (fun i => checkCore (Fin.ofNat 116 i)) 38)).mpr
  refine ⟨c38,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 37) (run (fun i => checkCore (Fin.ofNat 116 i)) 37)).mpr
  refine ⟨c37,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 36) (run (fun i => checkCore (Fin.ofNat 116 i)) 36)).mpr
  refine ⟨c36,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 35) (run (fun i => checkCore (Fin.ofNat 116 i)) 35)).mpr
  refine ⟨c35,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 34) (run (fun i => checkCore (Fin.ofNat 116 i)) 34)).mpr
  refine ⟨c34,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 33) (run (fun i => checkCore (Fin.ofNat 116 i)) 33)).mpr
  refine ⟨c33,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 32) (run (fun i => checkCore (Fin.ofNat 116 i)) 32)).mpr
  refine ⟨c32,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 31) (run (fun i => checkCore (Fin.ofNat 116 i)) 31)).mpr
  refine ⟨c31,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 30) (run (fun i => checkCore (Fin.ofNat 116 i)) 30)).mpr
  refine ⟨c30,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 29) (run (fun i => checkCore (Fin.ofNat 116 i)) 29)).mpr
  refine ⟨c29,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 28) (run (fun i => checkCore (Fin.ofNat 116 i)) 28)).mpr
  refine ⟨c28,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 27) (run (fun i => checkCore (Fin.ofNat 116 i)) 27)).mpr
  refine ⟨c27,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 26) (run (fun i => checkCore (Fin.ofNat 116 i)) 26)).mpr
  refine ⟨c26,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 25) (run (fun i => checkCore (Fin.ofNat 116 i)) 25)).mpr
  refine ⟨c25,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 24) (run (fun i => checkCore (Fin.ofNat 116 i)) 24)).mpr
  refine ⟨c24,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 23) (run (fun i => checkCore (Fin.ofNat 116 i)) 23)).mpr
  refine ⟨c23,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 22) (run (fun i => checkCore (Fin.ofNat 116 i)) 22)).mpr
  refine ⟨c22,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 21) (run (fun i => checkCore (Fin.ofNat 116 i)) 21)).mpr
  refine ⟨c21,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 20) (run (fun i => checkCore (Fin.ofNat 116 i)) 20)).mpr
  refine ⟨c20,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 19) (run (fun i => checkCore (Fin.ofNat 116 i)) 19)).mpr
  refine ⟨c19,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 18) (run (fun i => checkCore (Fin.ofNat 116 i)) 18)).mpr
  refine ⟨c18,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 17) (run (fun i => checkCore (Fin.ofNat 116 i)) 17)).mpr
  refine ⟨c17,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 16) (run (fun i => checkCore (Fin.ofNat 116 i)) 16)).mpr
  refine ⟨c16,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 15) (run (fun i => checkCore (Fin.ofNat 116 i)) 15)).mpr
  refine ⟨c15,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 14) (run (fun i => checkCore (Fin.ofNat 116 i)) 14)).mpr
  refine ⟨c14,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 13) (run (fun i => checkCore (Fin.ofNat 116 i)) 13)).mpr
  refine ⟨c13,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 12) (run (fun i => checkCore (Fin.ofNat 116 i)) 12)).mpr
  refine ⟨c12,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 11) (run (fun i => checkCore (Fin.ofNat 116 i)) 11)).mpr
  refine ⟨c11,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 10) (run (fun i => checkCore (Fin.ofNat 116 i)) 10)).mpr
  refine ⟨c10,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 9) (run (fun i => checkCore (Fin.ofNat 116 i)) 9)).mpr
  refine ⟨c9,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 8) (run (fun i => checkCore (Fin.ofNat 116 i)) 8)).mpr
  refine ⟨c8,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 7) (run (fun i => checkCore (Fin.ofNat 116 i)) 7)).mpr
  refine ⟨c7,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 6) (run (fun i => checkCore (Fin.ofNat 116 i)) 6)).mpr
  refine ⟨c6,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 5) (run (fun i => checkCore (Fin.ofNat 116 i)) 5)).mpr
  refine ⟨c5,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 4) (run (fun i => checkCore (Fin.ofNat 116 i)) 4)).mpr
  refine ⟨c4,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 3) (run (fun i => checkCore (Fin.ofNat 116 i)) 3)).mpr
  refine ⟨c3,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 2) (run (fun i => checkCore (Fin.ofNat 116 i)) 2)).mpr
  refine ⟨c2,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 1) (run (fun i => checkCore (Fin.ofNat 116 i)) 1)).mpr
  refine ⟨c1,?_⟩
  apply (@Bool.and_eq_true_iff (checkCore 0) (run (fun i => checkCore (Fin.ofNat 116 i)) 0)).mpr
  refine ⟨c0,?_⟩
  rfl
private theorem checked (t : Fin 116) : checkCore t = true := by
  simpa using run_get (i := t.val) allCores t.isLt

theorem leaf_flags (t : Fin 116) :
    (∑ j, (coreAdj t (root t) j).toNat) = 1 ∧
    ∀ i, marked t i = true → (∑ j, (coreAdj t i j).toNat) = 1 := by
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked t)).1
  refine ⟨of_decide_eq_true h.1,fun i yes => ?_⟩
  have atI := List.all_eq_true.mp h.2 i (by simp)
  simp only [yes,Bool.not_true,Bool.false_or] at atI
  exact of_decide_eq_true atI

theorem pair_certificate (t : Fin 116) (y : Fin 10) (ok : allowed t y) :
    CutCertificate (pair t y) (cuts t y) (charge t y) 10 17 := by
  have tested := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked t)).2 y (by simp)
  simpa [one,ok] using tested

#print axioms leaf_flags
#print axioms pair_certificate
end Erdos23Leaf19
