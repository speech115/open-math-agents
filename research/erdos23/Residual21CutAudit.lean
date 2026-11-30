import Residual21Families

/-! Each finite check bounds the largest possible attachment cost for this
cut family and its internal loss. The terminal theorem covers every index. -/
namespace Erdos23Reinsert21
open TriangleFreeNeighborhoodCut

private abbrev certificate (k : Fin 1571) :=
  CutCertificate (childAdj k) (cuts k) (charge k) 10 17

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
private theorem b13 (i : Fin 32) : certificate ⟨416+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b14 (i : Fin 32) : certificate ⟨448+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b15 (i : Fin 32) : certificate ⟨480+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b16 (i : Fin 32) : certificate ⟨512+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b17 (i : Fin 32) : certificate ⟨544+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b18 (i : Fin 32) : certificate ⟨576+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b19 (i : Fin 32) : certificate ⟨608+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b20 (i : Fin 32) : certificate ⟨640+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b21 (i : Fin 32) : certificate ⟨672+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b22 (i : Fin 32) : certificate ⟨704+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b23 (i : Fin 32) : certificate ⟨736+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b24 (i : Fin 32) : certificate ⟨768+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b25 (i : Fin 32) : certificate ⟨800+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b26 (i : Fin 32) : certificate ⟨832+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b27 (i : Fin 32) : certificate ⟨864+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b28 (i : Fin 32) : certificate ⟨896+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b29 (i : Fin 32) : certificate ⟨928+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b30 (i : Fin 32) : certificate ⟨960+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b31 (i : Fin 32) : certificate ⟨992+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b32 (i : Fin 32) : certificate ⟨1024+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b33 (i : Fin 32) : certificate ⟨1056+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b34 (i : Fin 32) : certificate ⟨1088+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b35 (i : Fin 32) : certificate ⟨1120+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b36 (i : Fin 32) : certificate ⟨1152+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b37 (i : Fin 32) : certificate ⟨1184+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b38 (i : Fin 32) : certificate ⟨1216+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b39 (i : Fin 32) : certificate ⟨1248+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b40 (i : Fin 32) : certificate ⟨1280+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b41 (i : Fin 32) : certificate ⟨1312+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b42 (i : Fin 32) : certificate ⟨1344+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b43 (i : Fin 32) : certificate ⟨1376+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b44 (i : Fin 32) : certificate ⟨1408+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b45 (i : Fin 32) : certificate ⟨1440+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b46 (i : Fin 32) : certificate ⟨1472+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b47 (i : Fin 32) : certificate ⟨1504+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b48 (i : Fin 32) : certificate ⟨1536+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem b49 (i : Fin 3) : certificate ⟨1568+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem all_cuts (k : Fin 1571) : CutCertificate (childAdj k) (cuts k) (charge k) 10 17 := by
  have h : k.val / 32 ≤ 49 := by omega
  interval_cases q : k.val / 32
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
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨416+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b13 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨448+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b14 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨480+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b15 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨512+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b16 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨544+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b17 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨576+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b18 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨608+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b19 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨640+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b20 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨672+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b21 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨704+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b22 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨736+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b23 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨768+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b24 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨800+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b25 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨832+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b26 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨864+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b27 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨896+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b28 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨928+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b29 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨960+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b30 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨992+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b31 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1024+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b32 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1056+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b33 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1088+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b34 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1120+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b35 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1152+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b36 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1184+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b37 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1216+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b38 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1248+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b39 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1280+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b40 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1312+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b41 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1344+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b42 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1376+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b43 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1408+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b44 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1440+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b45 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1472+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b46 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1504+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b47 i
  · let i : Fin 32 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1536+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b48 i
  · let i : Fin 3 := ⟨k.val%32,by omega⟩
    have eq : k = ⟨1568+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b49 i

#print axioms all_cuts
end Erdos23Reinsert21
