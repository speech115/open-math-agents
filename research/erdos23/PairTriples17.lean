import FourFinish17

open Finset
namespace Erdos23AdjacentNine.PairTriples17
abbrev Trace := Finset (Fin 5)
def opposite (s : Trace) (a b : Fin 5) := decide (a∈s) != decide (b∈s)
def partners (s t u : Trace) (a : Fin 5) :=
  univ.filter fun b => opposite s a b && opposite t a b && opposite u a b
private def triples : List Trace :=
  [{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4}]
private theorem list_eq : triples.toFinset=univ.powersetCard 3 := by decide +kernel
private def valid (s t u : Trace) := s≠t → s≠u → t≠u → (∑ a,(partners s t u a).card)≤4
private instance (s t u : Trace) : Decidable (valid s t u) := by unfold valid; infer_instance
private def check (s : Trace) := triples.all fun t => triples.all fun u => decide (valid s t u)
private theorem checked : triples.all check=true := by
  unfold triples
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  repeat' constructor

/-- Three distinct triples on five points separate at most two unordered pairs
of points in all three triples at once. -/
theorem three_triples (s t u : Trace) (sc : s.card=3) (tc : t.card=3) (uc : u.card=3)
    (st : s≠t) (su : s≠u) (tu : t≠u) : (∑ a,(partners s t u a).card)≤4 := by
  have mem (v : Trace) (vc : v.card=3) : v∈triples := by
    apply List.mem_toFinset.mp; rw [list_eq]; exact mem_powersetCard.mpr ⟨subset_univ _,vc⟩
  have h := checked
  simp only [List.all_eq_true,check,decide_eq_true_eq] at h
  exact h s (mem _ sc) t (mem _ tc) u (mem _ uc) st su tu

#print axioms three_triples
end Erdos23AdjacentNine.PairTriples17
