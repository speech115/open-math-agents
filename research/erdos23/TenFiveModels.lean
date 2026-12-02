import ElevenPathBounds
/-! Marked path certificates for the five nonbipartite ten-edge models with an independent five-set. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace TenFive
open private SquareCut.Count SquareCut.bits from SquareCut

/-- The core has just the edge from 1 to 2. The other five vertices
are independent, and each column encodes its neighbors among vertices 0, 1, 2. -/
def raw (r : Fin 5 → Fin 8) (i j : Fin 8) : Bool :=
  let cross (i j : Fin 8) := if hj : 3≤j.val then
    decide (i.val<3) && (r ⟨j.val-3,by omega⟩).val.testBit i.val else false
  decide ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) || (cross i j || cross j i)
def modelColumns : Fin 5 → Fin 5 → Fin 8 := ![![1,3,3,3,5],![1,3,3,5,5],![2,3,3,3,5],![2,3,3,5,5],![2,3,5,5,5]]
def model (m : Fin 5) := raw (modelColumns m)
private def pin : Fin 5 → Fin 4 → Fin 8 := ![![0,2,1,7],![0,1,2,4],![0,1,3,4],![0,1,3,4],![0,1,2,4]]
private def room : Fin 5 → Fin 4 → ℕ := ![![3,6,4,6],![3,5,5,6],![4,3,7,6],![4,4,7,6],![4,5,4,6]]
private def width : Fin 5 → SquareCut.Count := ![![4,1,5,2,2,2,5,3],![4,1,4,2,3,2,5,4],![3,2,2,2,4,3,4,5],![3,2,3,2,4,3,4,5],![4,2,4,2,2,3,5,3]]
private def needCommon : Fin 5 → Bool := ![false,false,true,true,false]
private theorem gap : ∀ m,needCommon m=true → model m (pin m 0) (pin m 2)=false ∧
    ∀ j,¬(model m (pin m 0) j=true ∧ model m (pin m 2) j=true) := by decide
private abbrev Row := Finset (Fin 8)
private theorem markerEdges : ∀ m,model m (pin m 0) (pin m 3)=true ∧
    model m (pin m 1) (pin m 2)=true ∧ model m (pin m 1) (pin m 3)=true := by decide
private theorem pinInj : ∀ m,Function.Injective (pin m) := by decide
private theorem room_eq : ∀ m i,(univ.filter (fun j => model m (pin m i) j)).card+room m i=8 := by decide
set_option maxHeartbeats 4500000 in
private theorem row_bound : ∀ (m : Fin 5) (S : Row) (k : Fin 8),
    (∀ i∈S,∀ j∈S,model m i j=false) →
    (∀ i,SquareCut.bits k i=true ↔ pin m i∈S) → S.card≤width m k := by
  intro m S k
  fin_cases m <;> fin_cases k <;> revert S <;> decide +kernel
private def entry (m : Fin 5) : ElevenPathBounds.Template := ⟨model m,pin m,room m,width m⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan0 : ∀ i j : Fin 6,ElevenPathBounds.auditWith (needCommon 0) (entry 0) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 2) (j : Fin 5) (k : Fin 3) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan1 : ∀ i j : Fin 6,ElevenPathBounds.auditWith (needCommon 1) (entry 1) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 2) (j : Fin 4) (k : Fin 4) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan2 : ∀ i j : Fin 6,ElevenPathBounds.auditWith (needCommon 2) (entry 2) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 2) (k : Fin 6) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan3 : ∀ i j : Fin 6,ElevenPathBounds.auditWith (needCommon 3) (entry 3) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 3) (k : Fin 6) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan4 : ∀ i j : Fin 6,ElevenPathBounds.auditWith (needCommon 4) (entry 4) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 3) (j : Fin 4) (k : Fin 3) (l : Fin 5),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
private theorem scan : ∀ m,∀ i j : Fin 6,ElevenPathBounds.auditWith (needCommon m) (entry m) (i.val+1) (j.val+1)=true := by
  intro m; fin_cases m
  · exact scan0
  · exact scan1
  · exact scan2
  · exact scan3
  · exact scan4

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- None of the five nonbipartite templates survives the two-unit degree deficit. -/
theorem adjacent_sevens_ten_no_five_set_models_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    ∀ m : Fin 5,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ model m i j=true := by
  intro F size m
  exact ElevenPathBounds.excludeAtMostEleven G (needCommon m) (entry m) (gap m) (markerEdges m) (pinInj m) (room_eq m)
    (by change ∀ i,room m i≤7; fin_cases m <;> decide) (row_bound m) (scan m)
    sat order mass cap uv du dv (by change (G.induce (F:Set V)).edgeFinset.card≤11; omega)

#print axioms adjacent_sevens_ten_no_five_set_models_86
end TenFive
end Erdos23AdjacentNine
