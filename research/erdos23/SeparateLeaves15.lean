import SquarePathCut15
open Finset
namespace Erdos23AdjacentNine.SeparateLeaves15
open SixTraceLabels15 SixTraceBound15
open PentagonTraceCodes15 (swap code digit decode Palette)

/-- Leaf 4 meets 0. Leaf 5 meets 1 in the adjacent case and 2 in the opposite case. -/
def edge (opposite : Bool) (i j : Label) : Bool := decide
  ((i.val<4 ∧ j.val<4 ∧ ((i.val+1)%4=j.val ∨ (j.val+1)%4=i.val)) ∨
   (i=0 ∧ j=4) ∨ (i=4 ∧ j=0) ∨ (i=(if opposite then 2 else 1) ∧ j=5) ∨
   (i=5 ∧ j=(if opposite then 2 else 1)))

def row (opposite : Bool) (b i : Label) : Trace :=
  univ.filter fun j => edge opposite (swap b i) (swap b j)

/-- Numerals encode independent sets of the physical labels with one hexadecimal digit per label. -/
def alphabet : Bool → List ℕ
  | false => [1118208,1114368,1114112,1052672,1048833,1048832,1048577,1048576,69648,69632,65792,65552,65536,4112,4096,257,256,16,1,0]
  | true => [1118224,1118208,1114128,1114112,1052688,1052672,1048592,1048577,1048576,69648,69632,65792,65552,65536,4112,4096,257,256,16,1,0]

def limit (opposite : Bool) := if opposite then 28 else 33
theorem sorted : ∀ o,(alphabet o).Pairwise (·≥·) := by decide +kernel
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
theorem valid : ∀ o b t,quiet (row o b) t → code b t∈alphabet o := by decide +kernel
theorem disj : ∀ o (b : Label),∀ n∈alphabet o,∀ m∈alphabet o,
    Disjoint (decode b n) (decode b m) → n &&& m=0 := by decide +kernel

/-- Each completion of the fixed prefix must have a palette within the cut budget. -/
def Group (o : Bool) (b : Label) (pre : List ℕ) (n : ℕ) (A : List ℕ) (s : ℕ) : Prop :=
  ∀ L∈TraceBags15.bags n A s,∃ C,TraceTableLift15.tableCost (row o b) b (pre++L) C≤limit o

def verify (o : Bool) (b : Label) (pre : List ℕ) : List (List ℕ) → List Palette → Bool
  | [],cs => cs.isEmpty
  | _::_,[] => false
  | l::ls,c::cs =>
      decide (TraceTableLift15.tableCost (row o b) b (pre++l) c≤limit o) && verify o b pre ls cs

private theorem verified {o b pre ls cs} (h : verify o b pre ls cs=true) :
    ∀ l∈ls,∃ C,TraceTableLift15.tableCost (row o b) b (pre++l) C≤limit o := by
  induction ls generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp [verify] at h
    | cons c cs =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
      intro l m; rcases List.mem_cons.mp m with rfl|m
      · exact ⟨c,h.1⟩
      · exact ih h.2 l m

theorem closeGroup {o b pre n A s} (cs : List Palette)
    (h : verify o b pre (TraceBags15.bags n A s) cs=true) : Group o b pre n A s := verified h

theorem fork {o b pre n a tail s} (skip : Group o b pre (n+1) tail s)
    (take : Group o b (pre++[a]) n (a::tail) (s-a)) : Group o b pre (n+1) (a::tail) s := by
  intro L m; rw [TraceBags15.bags_cons] at m
  split at m
  · simp at m
  · rcases List.mem_append.mp m with z|z
    · exact skip L z
    · split at z
      · obtain ⟨l,lm,rfl⟩ := List.mem_map.mp z
        simpa only [List.append_assoc,List.singleton_append] using take l lm
      · simp at z

#print axioms valid
end Erdos23AdjacentNine.SeparateLeaves15
