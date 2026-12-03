import TraceTableLift15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.SquarePathTable15
open SixTraceLabels15 SixTraceBound15
open PentagonTraceCodes15 (Palette swap digit code decode)

def edge (i j : Label) : Bool := decide
  ((i.val<4 ∧ j.val<4 ∧ ((i.val+1)%4=j.val ∨ (j.val+1)%4=i.val)) ∨
    (i=0 ∧ j=4) ∨ (i=4 ∧ j=0) ∨ (i=4 ∧ j=5) ∨ (i=5 ∧ j=4))

def rows (b i : Label) : Trace := univ.filter fun j => edge (swap b i) (swap b j)

-- Each hexadecimal digit marks membership of one physical class.
def alphabet : List ℕ := [1052688, 1052672, 1048833, 1048832, 1048592, 1048577, 1048576, 69648, 69632, 65792, 65552, 65536, 4112, 4096, 257, 256, 16, 1, 0]
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem sorted : alphabet.Pairwise (·≥·) := by decide +kernel
theorem valid : ∀ b t,quiet (rows b) t → code b t∈alphabet := by decide +kernel
theorem split : ∀ (b : Label),∀ n∈alphabet,∀ m∈alphabet,
    Disjoint (decode b n) (decode b m) → n &&& m=0 := by decide +kernel

/-- Each palette gives a class colour mask and the singleton trace codes assigned true. -/
def palettes : Label → List Palette := ![
  [(26,[65792, 1048577, 1048832, 1048833]), (21,[1048576, 1048577, 1052688]), (21,[1048577, 1048592, 1052672, 1052688])],
  [],
  [],
  [],
  [(26,[65792, 1048832, 1048833]), (21,[69648, 1048592, 1052672, 1052688]), (20,[1048577, 1048832, 1052688]), (21,[69648, 1048576, 1052688]), (26,[1048577, 1048832])],
  [(26,[65792, 1048576, 1048832, 1048833]), (21,[69648, 1048592, 1052672, 1052688]), (21,[69648, 1048577, 1052688])]]

def profiles (b : Label) := TraceBags15.bags 9 alphabet (columns (rows b) (digit b))
def check (b : Label) := (profiles b).all fun L =>
  (palettes b).any fun C => decide (TraceTableLift15.tableCost (rows b) b L C≤31)

private theorem verify0 : check 0=true ∧ (profiles 0).length=61 := by decide +kernel
private theorem verify1 : check 1=true ∧ (profiles 1).length=0 := by decide +kernel
private theorem verify2 : check 2=true ∧ (profiles 2).length=0 := by decide +kernel
private theorem verify3 : check 3=true ∧ (profiles 3).length=0 := by decide +kernel
private theorem verify4 : check 4=true ∧ (profiles 4).length=27 := by decide +kernel
private theorem verify5 : check 5=true ∧ (profiles 5).length=21 := by decide +kernel

theorem verification (b : Label) : check b=true ∧ (profiles b).length=![61,0,0,0,27,21] b := by
  fin_cases b
  · exact verify0
  · exact verify1
  · exact verify2
  · exact verify3
  · exact verify4
  · exact verify5

theorem palette_exists (b : Label) (L : List ℕ) (m : L∈profiles b) :
    ∃ C,TraceTableLift15.tableCost (rows b) b L C≤31 := by
  have h := List.all_eq_true.mp (verification b).1 L m
  obtain ⟨C,_,good⟩ := List.any_eq_true.mp h
  exact ⟨C,of_decide_eq_true good⟩

#print axioms verification
#print axioms palette_exists
end Erdos23AdjacentNine.SquarePathTable15
