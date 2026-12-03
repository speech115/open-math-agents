import TwoClasses17

namespace Erdos23AdjacentNine.TracePeel17
open Finset
abbrev Trace := Finset (Fin 3)
def initial (weight : Trace → ℕ) : Finset Trace := univ.filter fun s => weight s < 6
def next (weight : Trace → ℕ) (K : Finset Trace) : Finset Trace :=
  K.filter fun s => 6-weight s ≤ (K.filter (fun t => Disjoint s t)).card
def pool (weight : Trace → ℕ) : ℕ → Finset Trace
  | 0 => initial weight
  | n+1 => next weight (pool weight n)
def wt (a b c : Fin 5) (s : Trace) : ℕ :=
  (if 0∈s then (a : ℕ) else 0)+(if 1∈s then (b : ℕ) else 0)+(if 2∈s then (c : ℕ) else 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem exhausted : ∀ a b c : Fin 5, 2≤a.val → 2≤b.val → 2≤c.val →
    a.val+b.val+c.val=8 → pool (wt a b c) 4=∅ := by decide +kernel

theorem survive (weight : Trace → ℕ) (K : Finset Trace)
    (live : ∀ s∈K,weight s<6)
    (fits : ∀ s∈K,6-weight s≤(K.filter fun t => Disjoint s t).card) (n : ℕ) :
    K⊆pool weight n := by
  induction n with
  | zero => exact fun s sm => mem_filter.mpr ⟨mem_univ _,live s sm⟩
  | succ n ih =>
    intro s sm
    exact mem_filter.mpr ⟨ih sm,(fits s sm).trans (card_le_card (filter_subset_filter _ ih))⟩

#print axioms exhausted
#print axioms survive
end Erdos23AdjacentNine.TracePeel17
