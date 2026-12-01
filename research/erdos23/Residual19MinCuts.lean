import Residual19MinData

namespace Erdos23Min19
open TriangleFreeNeighborhoodCut

private abbrev certificate (k : Fin 429) := CutCertificate (terminalAdj k) (cuts k) (charge k) 10 17
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b0 (i : Fin 32) : certificate ⟨0+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b1 (i : Fin 32) : certificate ⟨32+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b2 (i : Fin 32) : certificate ⟨64+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b3 (i : Fin 32) : certificate ⟨96+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b4 (i : Fin 32) : certificate ⟨128+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b5 (i : Fin 32) : certificate ⟨160+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b6 (i : Fin 32) : certificate ⟨192+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b7 (i : Fin 32) : certificate ⟨224+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b8 (i : Fin 32) : certificate ⟨256+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b9 (i : Fin 32) : certificate ⟨288+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b10 (i : Fin 32) : certificate ⟨320+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b11 (i : Fin 32) : certificate ⟨352+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b12 (i : Fin 32) : certificate ⟨384+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b13 (i : Fin 13) : certificate ⟨416+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
theorem terminal_cuts (k : Fin 429) : CutCertificate (terminalAdj k) (cuts k) (charge k) 10 17 := by
  have lim : k.val/32 ≤ 13 := by omega
  interval_cases q : k.val/32
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨0+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b0 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨32+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b1 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨64+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b2 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨96+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b3 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨128+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b4 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨160+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b5 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨192+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b6 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨224+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b7 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨256+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b8 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨288+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b9 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨320+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b10 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨352+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b11 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨384+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b12 i
  · let i : Fin 13 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨416+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b13 i

#print axioms terminal_cuts
end Erdos23Min19
