import CommonLeavesShape15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.CommonLeavesRows15
open SixClasses15 SixTraceLabels15 SixTraceBound15 CommonLeavesShape15
open PentagonTraceCodes15 (swap code digit decode inverse)
open private S from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G) {p : V} (K : Case G p)
include K

theorem admissible (b : Label) (rows : ∀ i,trace G M (M.rep i)=row b i) :
    (b=0 ∨ b=2) ∧ ∀ x∈S G,code b (trace G M x)∈alphabet := by
  have lim := FullCoreTrace15.row_bound G M K.cap (centre b)
  rw [rows] at lim
  have ok := positions b lim
  refine ⟨ok,?_⟩; intro x xs
  have full : weight size (trace G M (M.rep (centre b)))=8 := by rw [rows]; exact eight b ok
  have h := FullCoreTrace15.proper_hit G M K.sat K.cap (centre b) full xs
  rw [rows] at h
  exact valid b _ (FullCoreTrace15.quiet_trace G M K.sat.prop _ rows x) h.1 h.2

theorem ordinary (b : Label) (validRows : ∀ x∈S G,code b (trace G M x)∈alphabet)
    (L : List ℕ) (eq : (L : Multiset ℕ)=ActualTraceBag15.bag G M b) : rare L=false := by
  classical
  let : Nonempty V := ⟨p⟩
  let t := decode b special
  have one (x : V) : code b (trace G M x)=special ↔ trace G M x=t := by
    constructor
    · intro h; simpa only [inverse,t] using congrArg (decode b) h
    · intro h; rw [h]; exact (restored b).1
  have two (x) (xm : x∈S G) : special &&& code b (trace G M x)=0 ↔ Disjoint t (trace G M x) := by
    simpa only [t,inverse] using (disj b _ present _ (validRows x xm)).symm
  have count : multiplicity L=((S G).filter fun x => trace G M x=t).card := by
    unfold multiplicity; rw [ActualTraceBag15.tally_eq G M b L eq,card_filter]
    exact sum_congr rfl (fun x _ => by simp only [one x])
  have fits : candidates L=((S G).filter fun u => Disjoint t (trace G M u)).card := by
    unfold candidates; rw [ActualTraceBag15.tally_eq G M b L eq,card_filter]
    exact sum_congr rfl (fun x xm => by simp only [two x xm])
  apply decide_eq_false
  rintro ⟨many,few⟩; rw [fits] at few; rw [count] at many
  have := TraceMultiplicity15.at_most_two G M K.sat t (restored b).2 few
  omega

#print axioms admissible
#print axioms ordinary
end Erdos23AdjacentNine.CommonLeavesRows15
