import Residual19SpokeData
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Erdos23Pair19
open Erdos23Puncture21 Erdos23Triple20 TriangleFreeNeighborhoodCut
def ruleOK (r : Index) := decide (CutCertificate (ruleGraph r) (cuts r) (charge r) 10 (15+(mode r).val))
private def block (q : Nat) := run (fun i => ruleOK (Fin.ofNat 1487 (12*q+i))) 12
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
private theorem b98 : block 98 = true := by decide +kernel
private theorem b99 : block 99 = true := by decide +kernel
private theorem b100 : block 100 = true := by decide +kernel
private theorem b101 : block 101 = true := by decide +kernel
private theorem b102 : block 102 = true := by decide +kernel
private theorem b103 : block 103 = true := by decide +kernel
private theorem b104 : block 104 = true := by decide +kernel
private theorem b105 : block 105 = true := by decide +kernel
private theorem b106 : block 106 = true := by decide +kernel
private theorem b107 : block 107 = true := by decide +kernel
private theorem b108 : block 108 = true := by decide +kernel
private theorem b109 : block 109 = true := by decide +kernel
private theorem b110 : block 110 = true := by decide +kernel
private theorem b111 : block 111 = true := by decide +kernel
private theorem b112 : block 112 = true := by decide +kernel
private theorem b113 : block 113 = true := by decide +kernel
private theorem b114 : block 114 = true := by decide +kernel
private theorem b115 : block 115 = true := by decide +kernel
private theorem b116 : block 116 = true := by decide +kernel
private theorem b117 : block 117 = true := by decide +kernel
private theorem b118 : block 118 = true := by decide +kernel
private theorem b119 : block 119 = true := by decide +kernel
private theorem b120 : block 120 = true := by decide +kernel
private theorem b121 : block 121 = true := by decide +kernel
private theorem b122 : block 122 = true := by decide +kernel
private theorem b123 : block 123 = true := by decide +kernel
private theorem allBlocks : run block 124 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨b123,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b122,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b121,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b120,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b119,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b118,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b117,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b116,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b115,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b114,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b113,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b112,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b111,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b110,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b109,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b108,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b107,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b106,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b105,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b104,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b103,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b102,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b101,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b100,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b99,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b98,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b97,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b96,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b95,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b94,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b93,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b92,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b91,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b90,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b89,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b88,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b87,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b86,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b85,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b84,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b83,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b82,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b81,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b80,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b79,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b78,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b77,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b76,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b75,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b74,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b73,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b72,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b71,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b70,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b69,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b68,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b67,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b66,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b65,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b64,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b63,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b62,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b61,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b60,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b59,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b58,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b57,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b56,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b55,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b54,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b53,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b52,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b51,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b50,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b49,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b48,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b47,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b46,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b45,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b44,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b43,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b42,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b41,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b40,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b39,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b38,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b37,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b36,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b35,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b34,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b33,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b32,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b31,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b30,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b29,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b28,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b27,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b26,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b25,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b24,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b23,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b22,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b21,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b20,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b19,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b18,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b17,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b16,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b15,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b14,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b13,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b12,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b11,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b10,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b9,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b8,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b7,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b6,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b5,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b4,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b3,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b2,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b1,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨b0,?_⟩
  rfl
theorem rules_checked (r : Fin 1487) : ruleOK r = true := by
  have group := run_get (i := r.val/12) allBlocks (by omega)
  have cell := run_get (i := r.val%12) group (by omega)
  have eq : 12*(r.val/12)+r.val%12 = r.val := by omega
  simpa [eq] using cell

theorem rule_certificate (r : Index) :
    CutCertificate (ruleGraph r) (cuts r) (charge r) 10 (15+(mode r).val) :=
  of_decide_eq_true (rules_checked r)

#print axioms rule_certificate
end Erdos23Pair19
