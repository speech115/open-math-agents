import ActualTraceBag15
import FullCoreTrace15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.CommonLeavesShape15
open SixTraceLabels15 SixTraceBound15
open PentagonTraceCodes15 (swap code digit decode tally Palette)
def edge (i j : Label) : Bool := decide
  ((i.val < 4 ∧ j.val < 4 ∧ ((i.val+1)%4=j.val ∨ (j.val+1)%4=i.val)) ∨
    (i=0 ∧ 4 ≤ j.val) ∨ (j=0 ∧ 4 ≤ i.val))
def row (b i : Label) : Trace := univ.filter fun j => edge (swap b i) (swap b j)
def centre (b : Label) := swap b 0
def alphabet : List ℕ := [1118208,1114368,1114128,1114112,1052688,1052672,1048832,1048592,1048576,69648,69632,65792,65552,65536,4112,4096,16]
def special : ℕ := 1114368

theorem sorted : alphabet.Pairwise (·≥·) := by decide +kernel
theorem positions : ∀ b,weight size (row b (centre b))≤8 → b=0 ∨ b=2 := by decide +kernel
theorem eight : ∀ b,b=0 ∨ b=2 → weight size (row b (centre b))=8 := by decide +kernel
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
theorem valid : ∀ b t,quiet (row b) t → ¬Disjoint t (row b (centre b)) →
    ¬(row b (centre b)⊆t) → code b t∈alphabet := by decide +kernel
theorem disj : ∀ (b : Label),∀ n∈alphabet,∀ m∈alphabet,
    Disjoint (decode b n) (decode b m) ↔ n &&& m=0 := by decide +kernel
theorem present : special∈alphabet := by decide +kernel
theorem restored : ∀ (b : Label),code b (decode b special)=special ∧ (decode b special).Nonempty := by decide +kernel

def multiplicity (L : List ℕ) := tally L fun n => if n=special then 1 else 0
def candidates (L : List ℕ) := tally L fun n => if special &&& n=0 then 1 else 0
def rare (L : List ℕ) := decide (3≤multiplicity L ∧ candidates L≤3)
def Good (b : Label) (L : List ℕ) : Prop :=
  rare L=true ∨ ∃ C,TraceTableLift15.tableCost (row b) b L C≤34

def Group (b : Label) (pre : List ℕ) (n : ℕ) (A : List ℕ) (s : ℕ) : Prop :=
  ∀ L∈TraceBags15.bags n A s,Good b (pre++L)

/-- Check one supplied palette per completion of the prefix. -/
def verify (b : Label) (pre : List ℕ) : List (List ℕ) → List Palette → Bool
  | [],cs => cs.isEmpty
  | _::_,[] => false
  | l::ls,c::cs =>
      (rare (pre++l) || decide (TraceTableLift15.tableCost (row b) b (pre++l) c≤34)) &&
        verify b pre ls cs

theorem verified {b pre ls cs} (h : verify b pre ls cs=true) : ∀ l∈ls,Good b (pre++l) := by
  induction ls generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp [verify] at h
    | cons c cs =>
      simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      intro l m; rcases List.mem_cons.mp m with rfl|m
      · exact h.1.imp_right fun hb => ⟨c,hb⟩
      · exact ih h.2 l m

theorem closeGroup {b pre n A s} (cs : List Palette)
    (h : verify b pre (TraceBags15.bags n A s) cs=true) : Group b pre n A s := verified h

theorem fork {b pre n a tail s} (skip : Group b pre (n+1) tail s)
    (take : Group b (pre++[a]) n (a::tail) (s-a)) : Group b pre (n+1) (a::tail) s := by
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
end Erdos23AdjacentNine.CommonLeavesShape15
