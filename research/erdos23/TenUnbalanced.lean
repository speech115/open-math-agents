import TenFlip
import ElevenUnbalanced
/-! Ten-edge residuals with a three-by-five bipartition. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.TenUnbalanced
open ElevenUnbalanced (raw)
open private SquareCut.Count SquareCut.bits from SquareCut

/-- Column masks for the four surviving shapes, followed by the shapes
excluded by the four-vertex path bounds. Bits index the three-vertex part. -/
def columns : Fin 18 → Fin 5 → Fin 8 := ![![0,1,7,7,7],![0,3,3,7,7],![0,3,5,7,7],![3,3,3,3,3],![1,1,3,7,7],![1,1,6,7,7],![1,2,3,7,7],![1,2,5,7,7],![1,3,3,3,7],![1,3,3,5,7],![1,3,3,6,7],![1,3,5,6,7],![1,3,6,6,7],![1,6,6,6,7],![3,3,3,3,5],![3,3,3,5,5],![3,3,3,5,6],![3,3,5,5,6]]
private def model (m : Fin 14) := raw (columns ⟨m.val+4,by omega⟩)
private def pin : Fin 14 → Fin 4 → Fin 8 := ![![1,0,3,6],![0,1,5,6],![0,1,4,6],![0,1,4,6],![1,0,3,4],![1,0,3,4],![1,0,3,4],![0,1,6,4],![1,0,3,7],![0,1,4,7],![1,0,7,3],![1,0,6,3],![0,1,7,3],![0,1,7,3]]
private def room : Fin 14 → Fin 4 → ℕ := ![![5,3,7,5],![4,5,6,5],![4,4,7,5],![4,5,7,5],![4,3,7,6],![5,3,7,6],![4,4,7,6],![4,5,6,6],![4,5,7,5],![6,4,6,5],![4,3,6,6],![5,3,6,6],![4,4,6,6],![4,5,6,6]]
private def width : Fin 14 → SquareCut.Count := ![![3,3,2,3,4,4,4,5],![3,2,4,3,4,2,4,5],![3,2,3,3,4,3,4,5],![3,2,3,3,4,3,4,5],![3,2,2,3,4,3,4,5],![3,2,2,3,4,3,4,5],![3,2,2,3,4,3,4,5],![3,2,3,3,4,2,4,5],![3,2,3,3,4,3,4,5],![3,3,3,3,4,4,4,5],![4,2,2,3,4,2,5,5],![3,2,2,3,4,3,4,5],![3,2,2,3,4,2,4,5],![3,2,3,3,4,2,4,5]]
private theorem gap : ∀ m,model m (pin m 0) (pin m 2)=false ∧
    ∀ j,¬(model m (pin m 0) j=true ∧ model m (pin m 2) j=true) := by decide
private abbrev Row := Finset (Fin 8)
private theorem markerEdges : ∀ m,model m (pin m 0) (pin m 3)=true ∧
    model m (pin m 1) (pin m 2)=true ∧ model m (pin m 1) (pin m 3)=true := by decide
private theorem pinInj : ∀ m,Function.Injective (pin m) := by decide
private theorem room_eq : ∀ m i,(univ.filter (fun j => model m (pin m i) j)).card+room m i=8 := by decide
set_option maxHeartbeats 8000000 in
private theorem row_bound : ∀ (m : Fin 14) (S : Row) (k : Fin 8),
    (∀ i∈S,∀ j∈S,model m i j=false) →
    (∀ i,SquareCut.bits k i=true ↔ pin m i∈S) → S.card≤width m k := by
  intro m S k
  fin_cases m <;> fin_cases k <;> revert S <;> decide +kernel
private def entry (m : Fin 14) : ElevenPathBounds.Template := ⟨model m,pin m,room m,width m⟩
-- The path audit reads only the four available degrees and the eight row
-- widths. Reuse an earlier census whenever those two vectors agree.
private theorem same_audit (m n : ElevenPathBounds.Template) (r : m.room=n.room)
    (w : m.width=n.width) (i j : ℕ) :
    ElevenPathBounds.auditWith true m i j = ElevenPathBounds.auditWith true n i j := by
  cases m
  cases n
  cases r
  cases w
  rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan1 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 1) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 4) (k : Fin 5) (l : Fin 4),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan7 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 7) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 4) (k : Fin 5) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan9 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 9) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 5) (j : Fin 3) (k : Fin 5) (l : Fin 4),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan10 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 10) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 2) (k : Fin 5) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan13 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 13) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 4) (k : Fin 5) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel

end Erdos23AdjacentNine.TenUnbalanced
