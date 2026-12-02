import ElevenFiveSet
/-! Eleven-edge residuals of maximum internal degree four. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenBipartite
open private SquareCut.Count SquareCut.bits from SquareCut

-- Vertex 0 sees the four leaves, numbered 4 through 7. The three
-- bits of h encode edges 12, 13 and 23. Each leaf has three cross bits.
def raw (h : Fin 8) (row : Fin 4 → Fin 8) (i j : Fin 8) : Bool :=
  let cross (i j : Fin 8) := if hj : 4≤j.val then
    decide (i=0) || (decide (i.val ≠ 0 ∧ i.val < 4) && (row ⟨j.val-4,by omega⟩).val.testBit (i.val-1))
    else false
  let edge (i j : Fin 8) := (decide (i=1 ∧ j=2) && h.val.testBit 0) ||
    (decide (i=1 ∧ j=3) && h.val.testBit 1) || (decide (i=2 ∧ j=3) && h.val.testBit 2)
  edge i j || edge j i || cross i j || cross j i
/-- The eleven numbered nonbipartite candidates with maximum internal
degree four and independence number four. -/
def model (m : Fin 11) := raw (![1,1,1,1,1,1,1,1,3,3,3] m)
  (![![0,5,5,6],![1,1,5,6],![1,1,6,6],![1,2,5,5],![1,2,5,6],![1,4,5,6],![1,4,6,6],![4,4,5,6],![0,1,6,6],![1,1,2,6],![1,2,4,6]] m)
private def pin : Fin 11 → Fin 4 → Fin 8 := ![![0,2,1,7],![0,2,1,7],![0,2,1,6],![0,2,1,5],![0,1,2,4],![0,2,1,7],![0,1,2,4],![0,1,2,6],![0,1,2,5],![0,2,1,6],![0,1,2,4]]
private def room : Fin 11 → Fin 4 → ℕ := ![![4,6,5,5],![4,6,4,5],![4,5,5,5],![4,6,4,6],![4,5,5,6],![4,6,5,5],![4,6,5,6],![4,6,6,5],![4,5,5,6],![4,5,4,6],![4,5,5,6]]
private def width : Fin 11 → SquareCut.Count := ![![3,2,4,3,3,3,4,3],![3,2,4,3,2,3,4,2],![3,2,4,3,2,3,4,3],![3,2,4,3,2,3,4,3],![3,2,3,3,2,3,4,3],![3,2,4,3,2,3,4,3],![3,2,4,3,2,3,4,3],![3,2,4,3,3,3,4,4],![3,2,4,2,3,3,4,4],![3,2,4,3,2,2,4,3],![3,2,4,2,2,3,4,3]]
private abbrev Row := Finset (Fin 8)
private theorem markerEdges : ∀ m,model m (pin m 0) (pin m 3)=true ∧
    model m (pin m 1) (pin m 2)=true ∧ model m (pin m 1) (pin m 3)=true := by decide
private theorem pinInj : ∀ m,Function.Injective (pin m) := by decide
private theorem room_eq : ∀ m i,(univ.filter (fun j => model m (pin m i) j)).card+room m i=8 := by decide
set_option maxHeartbeats 4500000 in
private theorem row_bound : ∀ (m : Fin 11) (S : Row) (k : Fin 8),
    (∀ i∈S,∀ j∈S,model m i j=false) →
    (∀ i,SquareCut.bits k i=true ↔ pin m i∈S) → S.card≤width m k := by
  intro m S k
  fin_cases m <;> fin_cases k <;> revert S <;> decide +kernel
private def entry (m : Fin 11) : ElevenPathBounds.Template := ⟨model m,pin m,room m,width m⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan0 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 0) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan1 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 1) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan2 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 2) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan3 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 3) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan4 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 4) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan5 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 5) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan6 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 6) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan7 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 7) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan8 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 8) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan9 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 9) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan10 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 10) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private theorem scan : ∀ m : Fin 11,∀ i j : Fin 6,ElevenPathBounds.audit (entry m) (i.val+1) (j.val+1)=true := by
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
  · exact scan10

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- All eleven candidate residuals violate the two root-side incidence bounds. -/
theorem adjacent_sevens_no_eleven_four_models_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ m : Fin 11,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ model m i j=true := by
  intro F size m
  exact ElevenPathBounds.exclude G (entry m) (markerEdges m) (pinInj m) (room_eq m)
    (by change ∀ i,room m i≤7; fin_cases m <;> decide) (row_bound m) (scan m)
    sat order mass cap uv du dv size

#print axioms adjacent_sevens_no_eleven_four_models_86
end ElevenBipartite
end Erdos23AdjacentNine
