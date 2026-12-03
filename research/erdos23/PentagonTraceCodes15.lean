import HexagonCut15
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
open Finset SimpleGraph
namespace Erdos23AdjacentNine.PentagonTraceCodes15
open SixTraceLabels15 SixTraceColour15 SixTraceBound15
abbrev Palette := ℕ × List ℕ
def swap (b i : Label) := if i=0 then b else if i=b then 0 else i
def baseEdge (i j : Label) : Bool :=
  decide ((i.val<5 ∧ j.val<5 ∧ ((i.val+1)%5=j.val ∨ (j.val+1)%5=i.val)) ∨
    (i=0 ∧ j=5) ∨ (i=5 ∧ j=0))
def row (b i : Label) : Trace := univ.filter fun j => baseEdge (swap b i) (swap b j)
def digit (b i : Label) : ℕ := 16^(swap b i).val
def code (b : Label) (t : Trace) := weight (digit b) t
def decode (b : Label) (n : ℕ) : Trace := univ.filter fun i => n.testBit (4*(swap b i).val)
def alphabet : List ℕ := [1114368,1114128,1114112,1052688,1052672,1048832,1048592,1048576,
  65792,65552,65536,4112,4097,4096,257,256,16,1,0]
theorem decreasing : alphabet.Pairwise (·≥·) := by decide +kernel
theorem valid_codes : ∀ b t,quiet (row b) t → code b t∈alphabet := by decide +kernel
theorem inverse : ∀ b t,decode b (code b t)=t := by decide +kernel
theorem distinct_rows : ∀ i j : Label,(∀ k,baseEdge i k=baseEdge j k) → i=j := by decide +kernel
theorem involution : ∀ b i,swap b (swap b i)=i := by decide +kernel

def side (b : Label) (h : ℕ) (i : Label) := h.testBit (swap b i).val
def pick (C : Palette) (n : ℕ) := C.2.contains n
def spoke (b : Label) (C : Palette) (n : ℕ) := pay (side b C.1) (pick C n) (decode b n)
def overlapCost (C : Palette) (v u : ℕ) : ℕ :=
  if v &&& u = 0 ∧ pick C v=pick C u then 1 else 0
theorem disjoint_code : ∀ (b : Label), ∀ n ∈ alphabet, ∀ m ∈ alphabet,
    Disjoint (decode b n) (decode b m) ↔ n &&& m=0 := by
  decide +kernel
def tally {α : Type*} (L : List α) (f : α → ℕ) := (L.map f).sum
def cost (b : Label) (L : List ℕ) (C : Palette) :=
  coreLoss (row b) (side b C.1)+2*tally L (spoke b C)+tally L (fun v => tally L (overlapCost C v))

#print axioms valid_codes
#print axioms inverse
end Erdos23AdjacentNine.PentagonTraceCodes15
