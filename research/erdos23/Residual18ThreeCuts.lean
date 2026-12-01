import Residual18ThreeData
namespace Erdos23Restore18
open TriangleFreeNeighborhoodCut
private abbrev certificate (t : Fin 176) := CutCertificate (threeAdj t) (cuts t) (charge t) 10 17
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem b0 (i : Fin 32) : certificate ⟨0+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem b1 (i : Fin 32) : certificate ⟨32+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem b2 (i : Fin 32) : certificate ⟨64+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem b3 (i : Fin 32) : certificate ⟨96+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem b4 (i : Fin 32) : certificate ⟨128+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem b5 (i : Fin 16) : certificate ⟨160+i.val,by omega⟩ := by
  fin_cases i <;> decide +kernel
theorem three_cuts (t : Fin 176) : CutCertificate (threeAdj t) (cuts t) (charge t) 10 17 := by
  have lim : t.val/32 ≤ 5 := by omega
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
  · let i : Fin 16 := ⟨t.val%32,by omega⟩
    have eq : t = ⟨160+i.val,by dsimp [i]; omega⟩ := by apply Fin.ext; dsimp [i]; omega
    rw [eq]
    exact b5 i

#print axioms three_cuts
end Erdos23Restore18
