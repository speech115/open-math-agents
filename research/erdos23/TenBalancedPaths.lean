import TenBalancedOnly
/-! Balanced ten-edge residual graphs at two adjacent degree-seven vertices.
The masks list the missing neighbours in each column of a 4-by-4 bipartition. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.TenFinish
open ElevenBalanced (raw)
open private SquareCut.Count SquareCut.bits from SquareCut
open private TenUnbalanced.same_audit from TenUnbalanced
open private ElevenBalanced.entry ElevenBalanced.scan from BalancedPaths
def columns : Fin 23 → Fin 4 → Fin 16 := ![![0,0,3,15],![0,1,1,15],![0,1,2,15],![1,1,1,14],![0,0,7,7],![0,0,7,11],![0,1,3,7],![0,1,3,13],![0,1,3,14],![0,1,6,7],![0,1,6,11],![0,1,6,14],![0,3,3,12],![0,3,5,6],![0,3,5,9],![0,3,5,10],![1,1,2,13],![1,1,2,14],![1,1,6,10],![1,2,4,11],![1,2,5,10],![1,2,5,12],![1,2,12,12]]
def shape (m : Fin 23) := raw (columns m)
private def pathIndex (m : Fin 3) : Fin 23 := ⟨4+m.val,by omega⟩
private def model (m : Fin 3) := shape (pathIndex m)
private def pin : Fin 3 → Fin 4 → Fin 8 := ![![0,3,6,4],![0,2,7,4],![0,3,7,4]]
private def room : Fin 3 → Fin 4 → ℕ := ![![6,4,7,4],![6,5,7,4],![7,4,7,4]]
private def width : Fin 3 → SquareCut.Count := ![![3,4,3,4,4,5,3,4],![2,3,3,4,3,4,3,4],![2,3,3,4,3,4,3,4]]
private abbrev Row := Finset (Fin 8)
private theorem markerEdges : ∀ m,model m (pin m 0) (pin m 3)=true ∧
    model m (pin m 1) (pin m 2)=true ∧ model m (pin m 1) (pin m 3)=true := by decide
private theorem pinInj : ∀ m,Function.Injective (pin m) := by decide
private theorem room_eq : ∀ m i,(univ.filter (fun j => model m (pin m i) j)).card+room m i=8 := by decide
set_option maxHeartbeats 4500000 in
private theorem row_bound : ∀ (m : Fin 3) (S : Row) (k : Fin 8),
    (∀ i∈S,∀ j∈S,model m i j=false) →
    (∀ i,SquareCut.bits k i=true ↔ pin m i∈S) → S.card≤width m k := by
  intro m S k
  fin_cases m <;> fin_cases k <;> revert S <;> decide +kernel
private def entry (m : Fin 3) : ElevenPathBounds.Template := ⟨model m,pin m,room m,width m⟩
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
  change ∀ (i : Fin 5) (j : Fin 4) (k : Fin 6) (l : Fin 3),_
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
private theorem gap : ∀ m,model m (pin m 0) (pin m 2)=false ∧
    ∀ j,¬(model m (pin m 0) j=true ∧ model m (pin m 2) j=true) := by decide
private theorem scan : ∀ m : Fin 3,∀ i j : Fin 6,ElevenPathBounds.auditWith true (entry m) (i.val+1) (j.val+1)=true := by
  intro m
  fin_cases m
  · exact scan0
  · exact scan1
  · intro i j
    exact (TenUnbalanced.same_audit (entry 2) (ElevenBalanced.entry 1) rfl rfl _ _).trans
      (ElevenBalanced.scan 1 i j)
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private theorem exclude_path (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    ∀ m : Fin 3,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ shape (pathIndex m) i j=true := by
  intro F size m
  exact ElevenPathBounds.excludeAtMostEleven G true (entry m) (fun _ => gap m) (markerEdges m) (pinInj m) (room_eq m)
    (by change ∀ i,room m i≤7; fin_cases m <;> decide) (row_bound m) (scan m) sat order mass cap uv du dv (by change (G.induce (F:Set V)).edgeFinset.card≤11; omega)

end Erdos23AdjacentNine.TenFinish
