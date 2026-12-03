import TwelveOrbitData14

/-! Kernel verification of the vertex-extension table. A successful entry
must give an actual permutation realizing the next adjacency matrix. -/
open Finset
namespace Erdos23AdjacentNine.TwelveOrbitCheck14
open TwelveOrbitData14 (Label)
open TwelveOrbitData14 (Ticket rename tickets wordBook)
abbrev Matrix := Label → Label → Bool

def width (n : Nat) := (wordBook[n]?.getD #[]).size
def word (n k : Nat) := ((wordBook[n]?.getD #[])[k]?).getD 0
def entry (n k r : Nat) := TwelveOrbitData14.unpack (((((tickets[n]?.getD #[])[k]?).getD #[])[r]?).getD 0)

def adjacent (w : Nat) (i j : Label) : Bool :=
  let hi := max i.val j.val
  decide (i≠j) && w.testBit (hi*(hi-1)/2+min i.val j.val)

def grow (n w r : Nat) (i j : Label) : Bool :=
  if i=j then false else if i.val=n then r.testBit j.val
  else if j.val=n then r.testBit i.val else adjacent w i j

def volume (b : Matrix) := ∑ i : Label,(univ.filter fun j : Label => b i j).card

def check (n k r : Nat) : Bool :=
  let b := grow n (word n k) r
  match entry n k r with
  | .good next p =>
      decide ((∀ i j : Label,rename p i=rename p j → i=j) ∧ next<width (n+1) ∧
        (∀ i : Label,i.val<n+1 → (rename p i).val<n+1) ∧
        (∀ i j : Label,i.val<n+1 → j.val<n+1 →
          b (rename p i) (rename p j)=adjacent (word (n+1) next) i j))
  | .tri i j l => decide (i.val<n+1 ∧ j.val<n+1 ∧ l.val<n+1) && b i j && b j l && b l i
  | .count => decide (n=7 ∧ volume b≠24)

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

private theorem layer0 (k : Fin 1) : ∀ r : Fin 1,check 0 k r=true := by
  fin_cases k; as_aux_lemma => decide +kernel

private theorem layer1 (k : Fin 1) : ∀ r : Fin 2,check 1 k r=true := by
  fin_cases k; as_aux_lemma => decide +kernel

private theorem layer2 (k : Fin 2) : ∀ r : Fin 4,check 2 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

private theorem layer3 (k : Fin 3) : ∀ r : Fin 8,check 3 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

private theorem layer4 (k : Fin 7) : ∀ r : Fin 16,check 4 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

private theorem layer5 (k : Fin 14) : ∀ r : Fin 32,check 5 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

private theorem layer6 (k : Fin 38) : ∀ r : Fin 64,check 6 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

private theorem layer7 (k : Fin 107) : ∀ r : Fin 128,check 7 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

/-- Every table entry reachable in the eight insertion steps is certified. -/
theorem checked (n : Fin 8) (k : Fin (width n)) (r : Fin (2^n.val)) : check n k r=true := by
  fin_cases n
  · exact layer0 k r
  · exact layer1 k r
  · exact layer2 k r
  · exact layer3 k r
  · exact layer4 k r
  · exact layer5 k r
  · exact layer6 k r
  · exact layer7 k r

#print axioms checked
end Erdos23AdjacentNine.TwelveOrbitCheck14
