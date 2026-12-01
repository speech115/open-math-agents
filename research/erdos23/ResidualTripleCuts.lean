import ResidualTripleModels

namespace Erdos23Triple20
open TriangleFreeNeighborhoodCut

private abbrev certificate (k : Fin 533) := CutCertificate (childAdj k) (cuts k) (charge k) 10 17
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b0 (j : Fin 32) : certificate ⟨0+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b1 (j : Fin 32) : certificate ⟨32+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b2 (j : Fin 32) : certificate ⟨64+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b3 (j : Fin 32) : certificate ⟨96+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b4 (j : Fin 32) : certificate ⟨128+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b5 (j : Fin 32) : certificate ⟨160+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b6 (j : Fin 32) : certificate ⟨192+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b7 (j : Fin 32) : certificate ⟨224+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b8 (j : Fin 32) : certificate ⟨256+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b9 (j : Fin 32) : certificate ⟨288+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b10 (j : Fin 32) : certificate ⟨320+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b11 (j : Fin 32) : certificate ⟨352+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b12 (j : Fin 32) : certificate ⟨384+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b13 (j : Fin 32) : certificate ⟨416+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b14 (j : Fin 32) : certificate ⟨448+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b15 (j : Fin 32) : certificate ⟨480+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b16 (j : Fin 21) : certificate ⟨512+j.val,by omega⟩ := by
  fin_cases j <;> decide +kernel
theorem all_cuts (k : Fin 533) : CutCertificate (childAdj k) (cuts k) (charge k) 10 17 := by
  have lim : k.val/32 ≤ 16 := by omega
  interval_cases q : k.val/32
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨0+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b0 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨32+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b1 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨64+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b2 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨96+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b3 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨128+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b4 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨160+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b5 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨192+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b6 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨224+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b7 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨256+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b8 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨288+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b9 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨320+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b10 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨352+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b11 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨384+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b12 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨416+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b13 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨448+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b14 j
  · let j : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨480+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b15 j
  · let j : Fin 21 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨512+j.val,by dsimp [j]; omega⟩ := by apply Fin.ext; dsimp [j]; omega
    rw [eq]
    exact b16 j

#print axioms all_cuts
end Erdos23Triple20
