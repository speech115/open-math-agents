import SixTripleBound16

/-! Finite multiplicity test for seven labelled six-edge cores.
Empty slots pad the list of independent triples and carry zero rows. -/
open Finset
namespace Erdos23AdjacentNine.SixCoreShapes16
abbrev Label := Fin 6
abbrev Trace := Finset Label

def neighbours : Fin 7 → Label → Trace :=
  ![
    ![{1,2,3,4},{0,5},{0,5},{0},{0},{1,2}],
    ![{1,2,3},{0,4,5},{0,4},{0},{1,2},{1}],
    ![{1,2,3},{0,4},{0,4},{0,4},{1,2,3},∅],
    ![{1,2,3},{0,4},{0,4},{0,5},{1,2},{3}],
    ![{1,2,3},{0,4},{0,4},{0},{1,2,5},{4}],
    ![{1,2,3},{0,4},{0,5},{0},{1,5},{2,4}],
    ![{1,2},{0,3},{0,4},{1,5},{2,5},{3,4}]]

def slot : Fin 7 → Fin 5 → Trace :=
  ![
    ![{1,2,3},{1,2,4},{1,3,4},{2,3,4},{3,4,5}],
    ![{1,2,3},{2,3,5},{0,4,5},{3,4,5},∅],
    ![{1,2,3},{1,2,5},{1,3,5},{2,3,5},{0,4,5}],
    ![{1,2,3},{1,2,5},{0,4,5},∅,∅],
    ![{1,2,3},{1,2,5},{1,3,5},{2,3,5},∅],
    ![{1,2,3},{2,3,4},{1,3,5},∅,∅],
    ![{0,3,4},{1,2,5},∅,∅,∅]]


theorem lists_exact (k : Fin 7) : ∀ t : Trace,t.card=3 →
    ((∀ i∈t,Disjoint t (neighbours k i)) ↔ ∃ a,t=slot k a) := by
  fin_cases k <;> decide +kernel

def feasible (k : Fin 7) (m : Fin 5 → ℕ) : Bool :=
  let all : List (Fin 5) := [0,1,2,3,4]
  let labels : List Label := [0,1,2,3,4,5]
  decide ((all.map m).sum=6) &&
    all.all (fun a => decide (slot k a≠∅ ∨ m a=0)) &&
    labels.all fun j =>
      let hits := (all.map fun a => if j∈slot k a then m a else 0).sum
      let used := 2*(neighbours k j).card+hits
      decide (used≤8 ∧ 8≤used+3) &&
        all.all fun a => decide (j∉slot k a ∨ 8+m a≤used+3)

private def recognized (k : Fin 7) (m : Fin 5 → ℕ) : Bool :=
  decide ((k=1 ∧ m 0=1 ∧ m 1=2 ∧ m 2=1 ∧ m 3=2 ∧ m 4=0) ∨
          (k=4 ∧ m 0=1 ∧ m 1=1 ∧ m 2=2 ∧ m 3=2 ∧ m 4=0))

private def check (k : Fin 7) (a b c d e : Fin 3) : Bool :=
  let m : Fin 5 → ℕ := ![a.val,b.val,c.val,d.val,e.val]
  !feasible k m || recognized k m

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem checked (k : Fin 7) (a : Fin 3) : ∀ b c d e,check k a b c d e=true := by
  fin_cases k <;> fin_cases a <;> as_aux_lemma => decide +kernel

/-- Under the representative degree and low-room inequalities only two
multiplicity vectors survive in these seven labelled cores. -/
theorem two_patterns (k : Fin 7) (m : Fin 5 → ℕ) (bound : ∀ i,m i≤2) (ok : feasible k m=true) :
    (k=1 ∧ m 0=1 ∧ m 1=2 ∧ m 2=1 ∧ m 3=2 ∧ m 4=0) ∨
    (k=4 ∧ m 0=1 ∧ m 1=1 ∧ m 2=2 ∧ m 3=2 ∧ m 4=0) := by
  let w (i : Fin 5) : Fin 3 := ⟨m i,by have h := bound i; omega⟩
  have h := checked k (w 0) (w 1) (w 2) (w 3) (w 4)
  have eq : (![m 0,m 1,m 2,m 3,m 4] : Fin 5 → ℕ)=m := by funext i; fin_cases i <;> rfl
  change (!feasible k _ || recognized k _)=true at h
  unfold w at h
  rw [eq,ok] at h
  simpa [recognized] using h

#print axioms lists_exact
#print axioms two_patterns
end Erdos23AdjacentNine.SixCoreShapes16
