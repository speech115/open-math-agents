import ElevenPathBounds
/-! Eleven-edge residuals admitting independent parts of three and five. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenUnbalanced
open private SquareCut.Count SquareCut.bits from SquareCut

/-- The five columns list the neighborhoods in the three-vertex part, by bit mask. -/
def raw (r : Fin 5 → Fin 8) (i j : Fin 8) : Bool :=
  let cross (i j : Fin 8) := if hj : 3≤j.val then
    decide (i.val<3) && (r ⟨j.val-3,by omega⟩).val.testBit i.val else false
  cross i j || cross j i
def columns : Fin 11 → Fin 5 → Fin 8 := ![![0,3,7,7,7],![1,1,7,7,7],![1,2,7,7,7],![1,3,3,7,7],![1,3,5,7,7],![1,3,6,7,7],![1,6,6,7,7],![3,3,3,3,7],![3,3,3,5,7],![3,3,5,5,7],![3,3,5,6,7]]
def model (m : Fin 10) := raw (columns ⟨m.val+1,by omega⟩)
private def pin : Fin 10 → Fin 4 → Fin 8 := ![![1,0,3,5],![1,0,3,5],![1,0,3,4],![1,0,3,4],![1,0,3,4],![1,0,3,6],![2,0,3,7],![1,0,6,3],![1,0,5,3],![1,0,5,3]]
private def room : Fin 10 → Fin 4 → ℕ := ![![5,3,7,5],![4,4,7,5],![4,3,7,6],![5,3,7,6],![4,4,7,6],![4,5,7,5],![7,3,6,5],![4,3,6,6],![5,3,6,6],![4,4,6,6]]
private def width : Fin 10 → SquareCut.Count := ![![3,3,2,3,4,4,4,5],![3,2,3,3,4,3,4,5],![3,2,2,3,4,3,4,5],![3,2,2,3,4,3,4,5],![3,2,2,3,4,3,4,5],![3,2,3,3,4,3,4,5],![3,4,2,3,4,5,4,5],![3,2,2,3,4,2,4,5],![3,2,2,3,4,3,4,5],![3,2,2,3,4,2,4,5]]
private theorem gap : ∀ m,model m (pin m 0) (pin m 2)=false ∧
    ∀ j,¬(model m (pin m 0) j=true ∧ model m (pin m 2) j=true) := by decide
private abbrev Row := Finset (Fin 8)
private theorem markerEdges : ∀ m,model m (pin m 0) (pin m 3)=true ∧
    model m (pin m 1) (pin m 2)=true ∧ model m (pin m 1) (pin m 3)=true := by decide
private theorem pinInj : ∀ m,Function.Injective (pin m) := by decide
private theorem room_eq : ∀ m i,(univ.filter (fun j => model m (pin m i) j)).card+room m i=8 := by decide
set_option maxHeartbeats 4500000 in
private theorem row_bound : ∀ (m : Fin 10) (S : Row) (k : Fin 8),
    (∀ i∈S,∀ j∈S,model m i j=false) →
    (∀ i,SquareCut.bits k i=true ↔ pin m i∈S) → S.card≤width m k := by
  intro m S k
  fin_cases m <;> fin_cases k <;> revert S <;> decide +kernel
private def entry (m : Fin 10) : ElevenPathBounds.Template := ⟨model m,pin m,room m,width m⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan0 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 0) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 4) (j : Fin 2) (k : Fin 6) (l : Fin 4),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan1 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 1) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 3) (k : Fin 6) (l : Fin 4),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan2 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 2) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 2) (k : Fin 6) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan3 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 3) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 4) (j : Fin 2) (k : Fin 6) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan4 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 4) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 3) (k : Fin 6) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan5 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 5) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 4) (k : Fin 6) (l : Fin 4),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan6 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 6) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 6) (j : Fin 2) (k : Fin 5) (l : Fin 4),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan7 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 7) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 2) (k : Fin 5) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan8 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 8) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 4) (j : Fin 2) (k : Fin 5) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan9 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 9) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 3) (k : Fin 5) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
private theorem scan : ∀ m : Fin 10,∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry m) (i.val+1) (j.val+1)=true := by
  intro m
  fin_cases m
  · exact scan0
  · exact scan1
  · exact scan2
  · exact scan3
  · exact scan4
  · exact scan5
  · exact scan6
  · exact scan7
  · exact scan8
  · exact scan9

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In each of the ten dense 3-by-5 templates the endpoints of a marked path need a common external neighbor. Its incidence and the degree deficits rule out the template. -/
theorem adjacent_sevens_no_ten_unbalanced_models_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ m : Fin 10,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ model m i j=true := by
  intro F size m
  exact ElevenPathBounds.excludeWith G true (entry m) (fun _ => gap m) (markerEdges m) (pinInj m) (room_eq m)
    (by change ∀ i,room m i≤7; fin_cases m <;> decide) (row_bound m) (scan m)
    sat order mass cap uv du dv size

#print axioms adjacent_sevens_no_ten_unbalanced_models_86
end ElevenUnbalanced
end Erdos23AdjacentNine
