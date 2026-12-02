import ElevenUnbalanced
/-! Thirteen balanced residuals with eleven edges, encoded by their five missing cross pairs. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenBalanced
open private SquareCut.Count SquareCut.bits from SquareCut
/-- Vertices 0 through 3 and 4 through 7 are independent. Each column mask
records the missing edges from one vertex of the second part to the first part. -/
def raw (r : Fin 4 → Fin 16) (i j : Fin 8) : Bool :=
  let cross (i j : Fin 8) := if hj : 4≤j.val then
    decide (i.val<4) && !(r ⟨j.val-4,by omega⟩).val.testBit i.val else false
  cross i j || cross j i
def columns : Fin 13 → Fin 4 → Fin 16 := ![![0,0,1,15],![0,0,3,7],![0,1,1,7],![0,0,3,13],![0,1,1,14],![0,1,2,7],![0,1,2,13],![0,1,3,6],![0,1,3,12],![0,1,6,6],![0,1,6,10],![1,1,2,12],![1,2,4,9]]
def shape (m : Fin 13) := raw (columns m)
private def pathIndex (m : Fin 2) : Fin 13 := ⟨1+m.val,by omega⟩
private def model (m : Fin 2) := shape (pathIndex m)
private def pin : Fin 2 → Fin 4 → Fin 8 := ![![0,3,7,4],![0,3,7,4]]
private def room : Fin 2 → Fin 4 → ℕ := ![![6,4,7,4],![7,4,7,4]]
private def width : Fin 2 → SquareCut.Count := ![![2,3,3,4,3,4,3,4],![2,3,3,4,3,4,3,4]]
private abbrev Row := Finset (Fin 8)
private theorem markerEdges : ∀ m,model m (pin m 0) (pin m 3)=true ∧
    model m (pin m 1) (pin m 2)=true ∧ model m (pin m 1) (pin m 3)=true := by decide
private theorem pinInj : ∀ m,Function.Injective (pin m) := by decide
private theorem room_eq : ∀ m i,(univ.filter (fun j => model m (pin m i) j)).card+room m i=8 := by decide
set_option maxHeartbeats 4500000 in
private theorem row_bound : ∀ (m : Fin 2) (S : Row) (k : Fin 8),
    (∀ i∈S,∀ j∈S,model m i j=false) →
    (∀ i,SquareCut.bits k i=true ↔ pin m i∈S) → S.card≤width m k := by
  intro m S k
  fin_cases m <;> fin_cases k <;> revert S <;> decide +kernel
private def entry (m : Fin 2) : ElevenPathBounds.Template := ⟨model m,pin m,room m,width m⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan0 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 0) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 5) (j : Fin 3) (k : Fin 6) (l : Fin 3),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem scan1 : ∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry 1) (i.val+1) (j.val+1)=true := by
  apply ElevenPathBounds.audit_of_cells
  change ∀ (i : Fin 6) (j : Fin 3) (k : Fin 6) (l : Fin 3),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
private theorem gap : ∀ m,model m (pin m 0) (pin m 2)=false ∧
    ∀ j,¬(model m (pin m 0) j=true ∧ model m (pin m 2) j=true) := by decide
private theorem scan : ∀ m : Fin 2,∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry m) (i.val+1) (j.val+1)=true := by
  intro m
  fin_cases m
  · exact scan0
  · exact scan1
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private theorem exclude_path (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ m : Fin 2,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ shape (pathIndex m) i j=true := by
  intro F size m
  exact ElevenPathBounds.excludeWith G true (entry m) (fun _ => gap m) (markerEdges m) (pinInj m) (room_eq m)
    (by change ∀ i,room m i≤7; fin_cases m <;> decide) (row_bound m) (scan m) sat order mass cap uv du dv size

end ElevenBalanced
end Erdos23AdjacentNine
