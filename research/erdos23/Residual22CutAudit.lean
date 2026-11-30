import Residual22Families

/-! Kernel checks for the cut family of each terminal representative. -/
namespace Erdos23Residual22Census
open TriangleFreeNeighborhoodCut
set_option Elab.async false

abbrev modelCertificate (k : Fin 698) :=
  CutCertificate (childAdj k) (cuts k) (charge k) 10 17

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block0 (i : Fin 32) : modelCertificate ⟨0+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block1 (i : Fin 32) : modelCertificate ⟨32+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block2 (i : Fin 32) : modelCertificate ⟨64+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block3 (i : Fin 32) : modelCertificate ⟨96+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block4 (i : Fin 32) : modelCertificate ⟨128+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block5 (i : Fin 32) : modelCertificate ⟨160+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block6 (i : Fin 32) : modelCertificate ⟨192+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block7 (i : Fin 32) : modelCertificate ⟨224+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block8 (i : Fin 32) : modelCertificate ⟨256+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block9 (i : Fin 32) : modelCertificate ⟨288+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block10 (i : Fin 32) : modelCertificate ⟨320+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block11 (i : Fin 32) : modelCertificate ⟨352+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block12 (i : Fin 32) : modelCertificate ⟨384+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block13 (i : Fin 32) : modelCertificate ⟨416+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block14 (i : Fin 32) : modelCertificate ⟨448+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block15 (i : Fin 32) : modelCertificate ⟨480+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block16 (i : Fin 32) : modelCertificate ⟨512+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block17 (i : Fin 32) : modelCertificate ⟨544+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block18 (i : Fin 32) : modelCertificate ⟨576+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block19 (i : Fin 32) : modelCertificate ⟨608+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block20 (i : Fin 32) : modelCertificate ⟨640+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem block21 (i : Fin 26) : modelCertificate ⟨672+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

theorem all_cuts22 (k : Fin 698) : modelCertificate k := by
  have h : k.val / 32 ≤ 21 := by omega
  interval_cases q : k.val / 32
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨0+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block0 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨32+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block1 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨64+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block2 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨96+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block3 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨128+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block4 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨160+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block5 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨192+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block6 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨224+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block7 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨256+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block8 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨288+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block9 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨320+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block10 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨352+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block11 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨384+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block12 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨416+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block13 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨448+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block14 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨480+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block15 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨512+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block16 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨544+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block17 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨576+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block18 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨608+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block19 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨640+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block20 i
  · let i : Fin 26 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨672+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact block21 i

#print axioms all_cuts22
end Erdos23Residual22Census
