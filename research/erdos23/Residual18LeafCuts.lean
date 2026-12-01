import Residual18LeafCutData
namespace Erdos23Leaf18
open TriangleFreeNeighborhoodCut
private abbrev certificate (t : Fin 517) := CutCertificate (isoAdj t) (cuts t) (charge t) 10 16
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
private theorem b16 (i : Fin 5) : certificate ⟨512+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
theorem isolate_cuts (t : Fin 517) : CutCertificate (isoAdj t) (cuts t) (charge t) 10 16 := by
  have lim : t.val/32 ≤ 16 := by omega
  interval_cases q : t.val/32
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨0+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b0 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨32+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b1 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨64+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b2 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨96+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b3 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨128+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b4 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨160+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b5 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨192+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b6 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨224+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b7 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨256+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b8 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨288+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b9 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨320+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b10 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨352+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b11 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨384+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b12 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨416+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b13 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨448+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b14 i
  · let i : Fin 32 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨480+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b15 i
  · let i : Fin 5 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨512+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b16 i

#print axioms isolate_cuts
end Erdos23Leaf18
