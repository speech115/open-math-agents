import ResidualPairData
import ResidualPairLookup

/-! All eligible independent pairs in the exceptional cores have cut certificates. -/
set_option maxRecDepth 12000

namespace Erdos23DegreeTwo
open Erdos23Puncture21 Erdos23Isolated TriangleFreeNeighborhoodCut

private def pairOK (t : Fin 418) (a b : Fin 10) :=
  if a < b ∧ parentAdj (parentIndex t) a b = false then
    decide (CutCertificate (pairAdj t a b) (pairCuts t a b) (pairCharge t a b) 10 17)
  else true

private def row (r : Fin 29) (a : Fin 10) :=
  run (fun b => pairOK (core r) a (Fin.ofNat 10 b)) 10

private theorem b0 (a : Fin 10) : row 0 a = true := by
  fin_cases a <;> decide +kernel
private theorem b1 (a : Fin 10) : row 1 a = true := by
  fin_cases a <;> decide +kernel
private theorem b2 (a : Fin 10) : row 2 a = true := by
  fin_cases a <;> decide +kernel
private theorem b3 (a : Fin 10) : row 3 a = true := by
  fin_cases a <;> decide +kernel
private theorem b4 (a : Fin 10) : row 4 a = true := by
  fin_cases a <;> decide +kernel
private theorem b5 (a : Fin 10) : row 5 a = true := by
  fin_cases a <;> decide +kernel
private theorem b6 (a : Fin 10) : row 6 a = true := by
  fin_cases a <;> decide +kernel
private theorem b7 (a : Fin 10) : row 7 a = true := by
  fin_cases a <;> decide +kernel
private theorem b8 (a : Fin 10) : row 8 a = true := by
  fin_cases a <;> decide +kernel
private theorem b9 (a : Fin 10) : row 9 a = true := by
  fin_cases a <;> decide +kernel
private theorem b10 (a : Fin 10) : row 10 a = true := by
  fin_cases a <;> decide +kernel
private theorem b11 (a : Fin 10) : row 11 a = true := by
  fin_cases a <;> decide +kernel
private theorem b12 (a : Fin 10) : row 12 a = true := by
  fin_cases a <;> decide +kernel
private theorem b13 (a : Fin 10) : row 13 a = true := by
  fin_cases a <;> decide +kernel
private theorem b14 (a : Fin 10) : row 14 a = true := by
  fin_cases a <;> decide +kernel
private theorem b15 (a : Fin 10) : row 15 a = true := by
  fin_cases a <;> decide +kernel
private theorem b16 (a : Fin 10) : row 16 a = true := by
  fin_cases a <;> decide +kernel
private theorem b17 (a : Fin 10) : row 17 a = true := by
  fin_cases a <;> decide +kernel
private theorem b18 (a : Fin 10) : row 18 a = true := by
  fin_cases a <;> decide +kernel
private theorem b19 (a : Fin 10) : row 19 a = true := by
  fin_cases a <;> decide +kernel
private theorem b20 (a : Fin 10) : row 20 a = true := by
  fin_cases a <;> decide +kernel
private theorem b21 (a : Fin 10) : row 21 a = true := by
  fin_cases a <;> decide +kernel
private theorem b22 (a : Fin 10) : row 22 a = true := by
  fin_cases a <;> decide +kernel
private theorem b23 (a : Fin 10) : row 23 a = true := by
  fin_cases a <;> decide +kernel
private theorem b24 (a : Fin 10) : row 24 a = true := by
  fin_cases a <;> decide +kernel
private theorem b25 (a : Fin 10) : row 25 a = true := by
  fin_cases a <;> decide +kernel
private theorem b26 (a : Fin 10) : row 26 a = true := by
  fin_cases a <;> decide +kernel
private theorem b27 (a : Fin 10) : row 27 a = true := by
  fin_cases a <;> decide +kernel
private theorem b28 (a : Fin 10) : row 28 a = true := by
  fin_cases a <;> decide +kernel
private theorem all_rows (r : Fin 29) (a : Fin 10) : row r a = true := by
  fin_cases r
  · exact b0 a
  · exact b1 a
  · exact b2 a
  · exact b3 a
  · exact b4 a
  · exact b5 a
  · exact b6 a
  · exact b7 a
  · exact b8 a
  · exact b9 a
  · exact b10 a
  · exact b11 a
  · exact b12 a
  · exact b13 a
  · exact b14 a
  · exact b15 a
  · exact b16 a
  · exact b17 a
  · exact b18 a
  · exact b19 a
  · exact b20 a
  · exact b21 a
  · exact b22 a
  · exact b23 a
  · exact b24 a
  · exact b25 a
  · exact b26 a
  · exact b27 a
  · exact b28 a

theorem exceptional (t : Fin 418) (a b : Fin 10)
    (hard : 15 < budget t) (lt : a < b) (ind : parentAdj (parentIndex t) a b = false) :
    CutCertificate (pairAdj t a b) (pairCuts t a b) (pairCharge t a b) 10 17 := by
  have flag := run_get (i := b.val) (all_rows (index t) a) b.isLt
  have cell : pairOK (core (index t)) a b = true := by simpa using flag
  rw [find_core t hard] at cell
  simpa [pairOK,lt,ind] using cell

#print axioms exceptional
end Erdos23DegreeTwo
