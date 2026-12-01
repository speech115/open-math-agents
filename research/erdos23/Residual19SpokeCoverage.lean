import Residual19SpokeData
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Erdos23Pair19
open Erdos23Puncture21 Erdos23Triple20 TriangleFreeNeighborhoodCut
def compatible (t : Fin 392) (a b : Fin 10) : Bool :=
  let c := chosen t a b
  let r := ruleIndex c
  decide (core r = t ∧ (mode r ≠ 0 → first r = leftEnd c a b) ∧
    (mode r = 2 → second r = rightEnd c a b))

private def one (t : Fin 392) (a b : Fin 10) :=
  if a < b ∧ parentAdj t a b = false then compatible t a b else true
private def checkCore (t : Fin 392) := run (fun a => run (fun b =>
  one t (Fin.ofNat 10 a) (Fin.ofNat 10 b)) 10) 10
private def block (q : Nat) := run (fun i => checkCore (Fin.ofNat 392 (4*q+i))) 4
private theorem b0 : block 0 = true := by decide +kernel
private theorem b1 : block 1 = true := by decide +kernel
private theorem b2 : block 2 = true := by decide +kernel
private theorem b3 : block 3 = true := by decide +kernel
private theorem b4 : block 4 = true := by decide +kernel
private theorem b5 : block 5 = true := by decide +kernel
private theorem b6 : block 6 = true := by decide +kernel
private theorem b7 : block 7 = true := by decide +kernel
private theorem b8 : block 8 = true := by decide +kernel
private theorem b9 : block 9 = true := by decide +kernel
private theorem b10 : block 10 = true := by decide +kernel
private theorem b11 : block 11 = true := by decide +kernel
private theorem b12 : block 12 = true := by decide +kernel
private theorem b13 : block 13 = true := by decide +kernel
private theorem b14 : block 14 = true := by decide +kernel
private theorem b15 : block 15 = true := by decide +kernel
private theorem b16 : block 16 = true := by decide +kernel
private theorem b17 : block 17 = true := by decide +kernel
private theorem b18 : block 18 = true := by decide +kernel
private theorem b19 : block 19 = true := by decide +kernel
private theorem b20 : block 20 = true := by decide +kernel
private theorem b21 : block 21 = true := by decide +kernel
private theorem b22 : block 22 = true := by decide +kernel
private theorem b23 : block 23 = true := by decide +kernel
private theorem b24 : block 24 = true := by decide +kernel
private theorem b25 : block 25 = true := by decide +kernel
private theorem b26 : block 26 = true := by decide +kernel
private theorem b27 : block 27 = true := by decide +kernel
private theorem b28 : block 28 = true := by decide +kernel
private theorem b29 : block 29 = true := by decide +kernel
private theorem b30 : block 30 = true := by decide +kernel
private theorem b31 : block 31 = true := by decide +kernel
private theorem b32 : block 32 = true := by decide +kernel
private theorem b33 : block 33 = true := by decide +kernel
private theorem b34 : block 34 = true := by decide +kernel
private theorem b35 : block 35 = true := by decide +kernel
private theorem b36 : block 36 = true := by decide +kernel
private theorem b37 : block 37 = true := by decide +kernel
private theorem b38 : block 38 = true := by decide +kernel
private theorem b39 : block 39 = true := by decide +kernel
private theorem b40 : block 40 = true := by decide +kernel
private theorem b41 : block 41 = true := by decide +kernel
private theorem b42 : block 42 = true := by decide +kernel
private theorem b43 : block 43 = true := by decide +kernel
private theorem b44 : block 44 = true := by decide +kernel
private theorem b45 : block 45 = true := by decide +kernel
private theorem b46 : block 46 = true := by decide +kernel
private theorem b47 : block 47 = true := by decide +kernel
private theorem b48 : block 48 = true := by decide +kernel
private theorem b49 : block 49 = true := by decide +kernel
private theorem b50 : block 50 = true := by decide +kernel
private theorem b51 : block 51 = true := by decide +kernel
private theorem b52 : block 52 = true := by decide +kernel
private theorem b53 : block 53 = true := by decide +kernel
private theorem b54 : block 54 = true := by decide +kernel
private theorem b55 : block 55 = true := by decide +kernel
private theorem b56 : block 56 = true := by decide +kernel
private theorem b57 : block 57 = true := by decide +kernel
private theorem b58 : block 58 = true := by decide +kernel
private theorem b59 : block 59 = true := by decide +kernel
private theorem b60 : block 60 = true := by decide +kernel
private theorem b61 : block 61 = true := by decide +kernel
private theorem b62 : block 62 = true := by decide +kernel
private theorem b63 : block 63 = true := by decide +kernel
private theorem b64 : block 64 = true := by decide +kernel
private theorem b65 : block 65 = true := by decide +kernel
private theorem b66 : block 66 = true := by decide +kernel
private theorem b67 : block 67 = true := by decide +kernel
private theorem b68 : block 68 = true := by decide +kernel
private theorem b69 : block 69 = true := by decide +kernel
private theorem b70 : block 70 = true := by decide +kernel
private theorem b71 : block 71 = true := by decide +kernel
private theorem b72 : block 72 = true := by decide +kernel
private theorem b73 : block 73 = true := by decide +kernel
private theorem b74 : block 74 = true := by decide +kernel
private theorem b75 : block 75 = true := by decide +kernel
private theorem b76 : block 76 = true := by decide +kernel
private theorem b77 : block 77 = true := by decide +kernel
private theorem b78 : block 78 = true := by decide +kernel
private theorem b79 : block 79 = true := by decide +kernel
private theorem b80 : block 80 = true := by decide +kernel
private theorem b81 : block 81 = true := by decide +kernel
private theorem b82 : block 82 = true := by decide +kernel
private theorem b83 : block 83 = true := by decide +kernel
private theorem b84 : block 84 = true := by decide +kernel
private theorem b85 : block 85 = true := by decide +kernel
private theorem b86 : block 86 = true := by decide +kernel
private theorem b87 : block 87 = true := by decide +kernel
private theorem b88 : block 88 = true := by decide +kernel
private theorem b89 : block 89 = true := by decide +kernel
private theorem b90 : block 90 = true := by decide +kernel
private theorem b91 : block 91 = true := by decide +kernel
private theorem b92 : block 92 = true := by decide +kernel
private theorem b93 : block 93 = true := by decide +kernel
private theorem b94 : block 94 = true := by decide +kernel
private theorem b95 : block 95 = true := by decide +kernel
private theorem b96 : block 96 = true := by decide +kernel
private theorem b97 : block 97 = true := by decide +kernel
private theorem allBlocks : run block 98 = true := by
  apply (@Bool.and_eq_true_iff (block 97) (run block 97)).mpr
  refine ⟨b97,?_⟩
  apply (@Bool.and_eq_true_iff (block 96) (run block 96)).mpr
  refine ⟨b96,?_⟩
  apply (@Bool.and_eq_true_iff (block 95) (run block 95)).mpr
  refine ⟨b95,?_⟩
  apply (@Bool.and_eq_true_iff (block 94) (run block 94)).mpr
  refine ⟨b94,?_⟩
  apply (@Bool.and_eq_true_iff (block 93) (run block 93)).mpr
  refine ⟨b93,?_⟩
  apply (@Bool.and_eq_true_iff (block 92) (run block 92)).mpr
  refine ⟨b92,?_⟩
  apply (@Bool.and_eq_true_iff (block 91) (run block 91)).mpr
  refine ⟨b91,?_⟩
  apply (@Bool.and_eq_true_iff (block 90) (run block 90)).mpr
  refine ⟨b90,?_⟩
  apply (@Bool.and_eq_true_iff (block 89) (run block 89)).mpr
  refine ⟨b89,?_⟩
  apply (@Bool.and_eq_true_iff (block 88) (run block 88)).mpr
  refine ⟨b88,?_⟩
  apply (@Bool.and_eq_true_iff (block 87) (run block 87)).mpr
  refine ⟨b87,?_⟩
  apply (@Bool.and_eq_true_iff (block 86) (run block 86)).mpr
  refine ⟨b86,?_⟩
  apply (@Bool.and_eq_true_iff (block 85) (run block 85)).mpr
  refine ⟨b85,?_⟩
  apply (@Bool.and_eq_true_iff (block 84) (run block 84)).mpr
  refine ⟨b84,?_⟩
  apply (@Bool.and_eq_true_iff (block 83) (run block 83)).mpr
  refine ⟨b83,?_⟩
  apply (@Bool.and_eq_true_iff (block 82) (run block 82)).mpr
  refine ⟨b82,?_⟩
  apply (@Bool.and_eq_true_iff (block 81) (run block 81)).mpr
  refine ⟨b81,?_⟩
  apply (@Bool.and_eq_true_iff (block 80) (run block 80)).mpr
  refine ⟨b80,?_⟩
  apply (@Bool.and_eq_true_iff (block 79) (run block 79)).mpr
  refine ⟨b79,?_⟩
  apply (@Bool.and_eq_true_iff (block 78) (run block 78)).mpr
  refine ⟨b78,?_⟩
  apply (@Bool.and_eq_true_iff (block 77) (run block 77)).mpr
  refine ⟨b77,?_⟩
  apply (@Bool.and_eq_true_iff (block 76) (run block 76)).mpr
  refine ⟨b76,?_⟩
  apply (@Bool.and_eq_true_iff (block 75) (run block 75)).mpr
  refine ⟨b75,?_⟩
  apply (@Bool.and_eq_true_iff (block 74) (run block 74)).mpr
  refine ⟨b74,?_⟩
  apply (@Bool.and_eq_true_iff (block 73) (run block 73)).mpr
  refine ⟨b73,?_⟩
  apply (@Bool.and_eq_true_iff (block 72) (run block 72)).mpr
  refine ⟨b72,?_⟩
  apply (@Bool.and_eq_true_iff (block 71) (run block 71)).mpr
  refine ⟨b71,?_⟩
  apply (@Bool.and_eq_true_iff (block 70) (run block 70)).mpr
  refine ⟨b70,?_⟩
  apply (@Bool.and_eq_true_iff (block 69) (run block 69)).mpr
  refine ⟨b69,?_⟩
  apply (@Bool.and_eq_true_iff (block 68) (run block 68)).mpr
  refine ⟨b68,?_⟩
  apply (@Bool.and_eq_true_iff (block 67) (run block 67)).mpr
  refine ⟨b67,?_⟩
  apply (@Bool.and_eq_true_iff (block 66) (run block 66)).mpr
  refine ⟨b66,?_⟩
  apply (@Bool.and_eq_true_iff (block 65) (run block 65)).mpr
  refine ⟨b65,?_⟩
  apply (@Bool.and_eq_true_iff (block 64) (run block 64)).mpr
  refine ⟨b64,?_⟩
  apply (@Bool.and_eq_true_iff (block 63) (run block 63)).mpr
  refine ⟨b63,?_⟩
  apply (@Bool.and_eq_true_iff (block 62) (run block 62)).mpr
  refine ⟨b62,?_⟩
  apply (@Bool.and_eq_true_iff (block 61) (run block 61)).mpr
  refine ⟨b61,?_⟩
  apply (@Bool.and_eq_true_iff (block 60) (run block 60)).mpr
  refine ⟨b60,?_⟩
  apply (@Bool.and_eq_true_iff (block 59) (run block 59)).mpr
  refine ⟨b59,?_⟩
  apply (@Bool.and_eq_true_iff (block 58) (run block 58)).mpr
  refine ⟨b58,?_⟩
  apply (@Bool.and_eq_true_iff (block 57) (run block 57)).mpr
  refine ⟨b57,?_⟩
  apply (@Bool.and_eq_true_iff (block 56) (run block 56)).mpr
  refine ⟨b56,?_⟩
  apply (@Bool.and_eq_true_iff (block 55) (run block 55)).mpr
  refine ⟨b55,?_⟩
  apply (@Bool.and_eq_true_iff (block 54) (run block 54)).mpr
  refine ⟨b54,?_⟩
  apply (@Bool.and_eq_true_iff (block 53) (run block 53)).mpr
  refine ⟨b53,?_⟩
  apply (@Bool.and_eq_true_iff (block 52) (run block 52)).mpr
  refine ⟨b52,?_⟩
  apply (@Bool.and_eq_true_iff (block 51) (run block 51)).mpr
  refine ⟨b51,?_⟩
  apply (@Bool.and_eq_true_iff (block 50) (run block 50)).mpr
  refine ⟨b50,?_⟩
  apply (@Bool.and_eq_true_iff (block 49) (run block 49)).mpr
  refine ⟨b49,?_⟩
  apply (@Bool.and_eq_true_iff (block 48) (run block 48)).mpr
  refine ⟨b48,?_⟩
  apply (@Bool.and_eq_true_iff (block 47) (run block 47)).mpr
  refine ⟨b47,?_⟩
  apply (@Bool.and_eq_true_iff (block 46) (run block 46)).mpr
  refine ⟨b46,?_⟩
  apply (@Bool.and_eq_true_iff (block 45) (run block 45)).mpr
  refine ⟨b45,?_⟩
  apply (@Bool.and_eq_true_iff (block 44) (run block 44)).mpr
  refine ⟨b44,?_⟩
  apply (@Bool.and_eq_true_iff (block 43) (run block 43)).mpr
  refine ⟨b43,?_⟩
  apply (@Bool.and_eq_true_iff (block 42) (run block 42)).mpr
  refine ⟨b42,?_⟩
  apply (@Bool.and_eq_true_iff (block 41) (run block 41)).mpr
  refine ⟨b41,?_⟩
  apply (@Bool.and_eq_true_iff (block 40) (run block 40)).mpr
  refine ⟨b40,?_⟩
  apply (@Bool.and_eq_true_iff (block 39) (run block 39)).mpr
  refine ⟨b39,?_⟩
  apply (@Bool.and_eq_true_iff (block 38) (run block 38)).mpr
  refine ⟨b38,?_⟩
  apply (@Bool.and_eq_true_iff (block 37) (run block 37)).mpr
  refine ⟨b37,?_⟩
  apply (@Bool.and_eq_true_iff (block 36) (run block 36)).mpr
  refine ⟨b36,?_⟩
  apply (@Bool.and_eq_true_iff (block 35) (run block 35)).mpr
  refine ⟨b35,?_⟩
  apply (@Bool.and_eq_true_iff (block 34) (run block 34)).mpr
  refine ⟨b34,?_⟩
  apply (@Bool.and_eq_true_iff (block 33) (run block 33)).mpr
  refine ⟨b33,?_⟩
  apply (@Bool.and_eq_true_iff (block 32) (run block 32)).mpr
  refine ⟨b32,?_⟩
  apply (@Bool.and_eq_true_iff (block 31) (run block 31)).mpr
  refine ⟨b31,?_⟩
  apply (@Bool.and_eq_true_iff (block 30) (run block 30)).mpr
  refine ⟨b30,?_⟩
  apply (@Bool.and_eq_true_iff (block 29) (run block 29)).mpr
  refine ⟨b29,?_⟩
  apply (@Bool.and_eq_true_iff (block 28) (run block 28)).mpr
  refine ⟨b28,?_⟩
  apply (@Bool.and_eq_true_iff (block 27) (run block 27)).mpr
  refine ⟨b27,?_⟩
  apply (@Bool.and_eq_true_iff (block 26) (run block 26)).mpr
  refine ⟨b26,?_⟩
  apply (@Bool.and_eq_true_iff (block 25) (run block 25)).mpr
  refine ⟨b25,?_⟩
  apply (@Bool.and_eq_true_iff (block 24) (run block 24)).mpr
  refine ⟨b24,?_⟩
  apply (@Bool.and_eq_true_iff (block 23) (run block 23)).mpr
  refine ⟨b23,?_⟩
  apply (@Bool.and_eq_true_iff (block 22) (run block 22)).mpr
  refine ⟨b22,?_⟩
  apply (@Bool.and_eq_true_iff (block 21) (run block 21)).mpr
  refine ⟨b21,?_⟩
  apply (@Bool.and_eq_true_iff (block 20) (run block 20)).mpr
  refine ⟨b20,?_⟩
  apply (@Bool.and_eq_true_iff (block 19) (run block 19)).mpr
  refine ⟨b19,?_⟩
  apply (@Bool.and_eq_true_iff (block 18) (run block 18)).mpr
  refine ⟨b18,?_⟩
  apply (@Bool.and_eq_true_iff (block 17) (run block 17)).mpr
  refine ⟨b17,?_⟩
  apply (@Bool.and_eq_true_iff (block 16) (run block 16)).mpr
  refine ⟨b16,?_⟩
  apply (@Bool.and_eq_true_iff (block 15) (run block 15)).mpr
  refine ⟨b15,?_⟩
  apply (@Bool.and_eq_true_iff (block 14) (run block 14)).mpr
  refine ⟨b14,?_⟩
  apply (@Bool.and_eq_true_iff (block 13) (run block 13)).mpr
  refine ⟨b13,?_⟩
  apply (@Bool.and_eq_true_iff (block 12) (run block 12)).mpr
  refine ⟨b12,?_⟩
  apply (@Bool.and_eq_true_iff (block 11) (run block 11)).mpr
  refine ⟨b11,?_⟩
  apply (@Bool.and_eq_true_iff (block 10) (run block 10)).mpr
  refine ⟨b10,?_⟩
  apply (@Bool.and_eq_true_iff (block 9) (run block 9)).mpr
  refine ⟨b9,?_⟩
  apply (@Bool.and_eq_true_iff (block 8) (run block 8)).mpr
  refine ⟨b8,?_⟩
  apply (@Bool.and_eq_true_iff (block 7) (run block 7)).mpr
  refine ⟨b7,?_⟩
  apply (@Bool.and_eq_true_iff (block 6) (run block 6)).mpr
  refine ⟨b6,?_⟩
  apply (@Bool.and_eq_true_iff (block 5) (run block 5)).mpr
  refine ⟨b5,?_⟩
  apply (@Bool.and_eq_true_iff (block 4) (run block 4)).mpr
  refine ⟨b4,?_⟩
  apply (@Bool.and_eq_true_iff (block 3) (run block 3)).mpr
  refine ⟨b3,?_⟩
  apply (@Bool.and_eq_true_iff (block 2) (run block 2)).mpr
  refine ⟨b2,?_⟩
  apply (@Bool.and_eq_true_iff (block 1) (run block 1)).mpr
  refine ⟨b1,?_⟩
  apply (@Bool.and_eq_true_iff (block 0) (run block 0)).mpr
  refine ⟨b0,?_⟩
  rfl

private theorem coverage (t : Fin 392) : checkCore t = true := by
  have group := run_get (i := t.val/4) allBlocks (by omega)
  have cell := run_get (i := t.val%4) group (by omega)
  have eq : 4*(t.val/4)+t.val%4 = t.val := by omega
  simpa [eq] using cell

theorem cover_pair (t : Fin 392) (a b : Fin 10) (lt : a<b) (ind : parentAdj t a b = false) :
    compatible t a b = true := by
  have row := run_get (p := fun x => run (fun y => one t (Fin.ofNat 10 x) (Fin.ofNat 10 y)) 10)
    (i := a.val) (coverage t) a.isLt
  have point := run_get (p := fun y => one t (Fin.ofNat 10 a.val) (Fin.ofNat 10 y))
    (i := b.val) row b.isLt
  simpa [one,lt,ind] using point

#print axioms cover_pair
end Erdos23Pair19
