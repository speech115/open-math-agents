import PairCut17

open Finset
namespace Erdos23AdjacentNine.PairSides17
abbrev Trace := Finset (Fin 5)
abbrev Side := Finset Trace
def weight (A t : Trace) := 2*t.card+(t∩A).card
def six (A : Trace) : Side := univ.filter fun t => weight A t=6
def options (A : Trace) (j : Fin 5) := (six A).filter fun s => j∈s
private def seed (A : Trace) : Side := univ.filter fun t => Disjoint t A ∧ weight A t<6 ∧ t.Nonempty
private def pairs (A : Trace) : Side := (seed A).filter fun t => 2≤t.card
private def peel (A : Trace) (T : Side) := T.filter fun t => 6≤weight A t+(T.filter fun s => Disjoint t s).card

set_option maxRecDepth 32768 in
private theorem stages : ∀ A : Trace,2≤A.card →
    peel A (seed A)⊆pairs A ∧ peel A (pairs A)=∅ := by decide +kernel

/-- On at most six vertices no complementary sides have positive internal degree
when at least two of the five labels already carry an extra original. -/
theorem no_active (A : Trace) (pos : 2≤A.card) (X Y : Side) (sz : X.card+Y.card≤6)
    (ax : ∀ s∈X,Disjoint s A ∧ weight A s<6 ∧ 6≤weight A s+(Y.filter fun t => Disjoint s t).card)
    (ay : ∀ s∈Y,Disjoint s A ∧ weight A s<6 ∧ 6≤weight A s+(X.filter fun t => Disjoint s t).card) : X=∅ := by
  let K := X∪Y
  have data (s) (sm : s∈K) : s∈seed A ∧ 6≤weight A s+(K.filter fun t => Disjoint s t).card := by
    have step (T : Side) (sub : T⊆K) (le : T.card<6) (ok : Disjoint s A ∧ weight A s<6 ∧
        6≤weight A s+(T.filter fun t => Disjoint s t).card) : s∈seed A ∧
        6≤weight A s+(K.filter fun t => Disjoint s t).card := by
      have nz : s.Nonempty := by
        by_contra off
        have b := card_le_card (filter_subset (fun t => Disjoint s t) T)
        rw [not_nonempty_iff_eq_empty.mp off] at ok b
        simp [weight] at ok
        omega
      exact ⟨mem_filter.mpr ⟨mem_univ _,ok.1,ok.2.1,nz⟩,
        ok.2.2.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _)⟩
    rcases mem_union.mp sm with xm|ym
    · have h := card_pos.mpr ⟨_,xm⟩
      exact step Y subset_union_right (by omega) (ax _ xm)
    · have h := card_pos.mpr ⟨_,ym⟩
      exact step X subset_union_left (by omega) (ay _ ym)
  have init : K⊆seed A := fun s sm => (data s sm).1
  have pass (T : Side) (sub : K⊆T) : K⊆peel A T := fun s sm => mem_filter.mpr
    ⟨sub sm,(data s sm).2.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _)⟩
  obtain ⟨h,last⟩ := stages A pos
  have z := pass _ ((pass _ init).trans h)
  rw [last] at z
  exact subset_empty.mp (subset_trans (subset_union_left : X⊆K) z)

set_option maxRecDepth 32768 in
theorem options_bound : ∀ (A : Trace) (j : Fin 5),j∈A →
    (A.card=2 → (options A j).card≤1) ∧ (A.card=4 → (options A j).card≤3) := by decide +kernel

#print axioms no_active
#print axioms options_bound
end Erdos23AdjacentNine.PairSides17
