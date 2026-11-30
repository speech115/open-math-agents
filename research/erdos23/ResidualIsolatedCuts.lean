import ResidualIsolatedData

/-! The finite checks use Lean's kernel. The same uniform budget applies to
all 418 cores and needs no extra condition on the ten neighbors of the root. -/
namespace Erdos23Isolated
open TriangleFreeNeighborhoodCut
private abbrev certificate (k : Fin 418) :=
  CutCertificate (isoAdj k) (cuts k) (charge k) 10 (budget k) ∧ budget k ≤ 16

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b0 (i : Fin 16) : certificate ⟨0+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b1 (i : Fin 16) : certificate ⟨16+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b2 (i : Fin 16) : certificate ⟨32+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b3 (i : Fin 16) : certificate ⟨48+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b4 (i : Fin 16) : certificate ⟨64+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b5 (i : Fin 16) : certificate ⟨80+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b6 (i : Fin 16) : certificate ⟨96+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b7 (i : Fin 16) : certificate ⟨112+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b8 (i : Fin 16) : certificate ⟨128+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b9 (i : Fin 16) : certificate ⟨144+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b10 (i : Fin 16) : certificate ⟨160+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b11 (i : Fin 16) : certificate ⟨176+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b12 (i : Fin 16) : certificate ⟨192+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b13 (i : Fin 16) : certificate ⟨208+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b14 (i : Fin 16) : certificate ⟨224+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b15 (i : Fin 16) : certificate ⟨240+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b16 (i : Fin 16) : certificate ⟨256+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b17 (i : Fin 16) : certificate ⟨272+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b18 (i : Fin 16) : certificate ⟨288+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b19 (i : Fin 16) : certificate ⟨304+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b20 (i : Fin 16) : certificate ⟨320+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b21 (i : Fin 16) : certificate ⟨336+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b22 (i : Fin 16) : certificate ⟨352+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b23 (i : Fin 16) : certificate ⟨368+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b24 (i : Fin 16) : certificate ⟨384+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b25 (i : Fin 16) : certificate ⟨400+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b26 (i : Fin 2) : certificate ⟨416+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

theorem certified (k : Fin 418) :
    CutCertificate (isoAdj k) (cuts k) (charge k) 10 (budget k) ∧ budget k ≤ 16 := by
  have h : k.val / 16 ≤ 26 := by omega
  interval_cases q : k.val / 16
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨0+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b0 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨16+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b1 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨32+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b2 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨48+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b3 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨64+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b4 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨80+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b5 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨96+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b6 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨112+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b7 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨128+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b8 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨144+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b9 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨160+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b10 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨176+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b11 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨192+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b12 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨208+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b13 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨224+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b14 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨240+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b15 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨256+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b16 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨272+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b17 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨288+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b18 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨304+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b19 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨320+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b20 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨336+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b21 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨352+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b22 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨368+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b23 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨384+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b24 i
  · let i : Fin 16 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨400+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b25 i
  · let i : Fin 2 := ⟨k.val%16,by omega⟩
    have eq : k = ⟨416+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b26 i

#print axioms certified
end Erdos23Isolated
