import ElevenPathBounds
/-! The two nonbipartite eleven-edge residuals containing an independent five-set. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenFiveSet
open private SquareCut.Count SquareCut.bits from SquareCut

/-- Vertex 0 sees all five independent vertices. Vertices 1 and 2 are
adjacent, and each sees a complementary subset of the five. -/
def model (m : Fin 2) (i j : Fin 8) : Bool :=
  let cross (i j : Fin 8) := decide (3≤j.val ∧ (i=0 ∨
    (i=1 ∧ j.val<4+m.val) ∨ (i=2 ∧ 4+m.val≤j.val)))
  decide ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) || cross i j || cross j i
private def pin : Fin 2 → Fin 4 → Fin 8 := ![![0,1,2,3],![0,1,2,3]]
private def room : Fin 2 → Fin 4 → ℕ := ![![3,6,3,6],![3,5,4,6]]
private def width : Fin 2 → SquareCut.Count := ![![4,1,5,2,1,2,5,2],![4,1,4,2,2,2,5,3]]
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
set_option maxHeartbeats 8000000 in
private theorem scan0 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 0) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan1 : ∀ i j : Fin 6,ElevenPathBounds.audit (entry 1) (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private theorem scan : ∀ m : Fin 2,∀ i j : Fin 6,ElevenPathBounds.audit (entry m) (i.val+1) (j.val+1)=true := by
  intro m
  fin_cases m
  · exact scan0
  · exact scan1

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The two pentagon blow-ups fail the degree and attachment bounds. -/
theorem adjacent_sevens_no_five_set_pentagons_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ m : Fin 2,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ model m i j=true := by
  intro F size m
  exact ElevenPathBounds.exclude G (entry m) (markerEdges m) (pinInj m) (room_eq m)
    (by change ∀ i,room m i≤7; fin_cases m <;> decide) (row_bound m) (scan m)
    sat order mass cap uv du dv size

#print axioms adjacent_sevens_no_five_set_pentagons_86
end ElevenFiveSet
end Erdos23AdjacentNine
