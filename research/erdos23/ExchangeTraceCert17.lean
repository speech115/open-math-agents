import ThreeExchange17

/-! Four classes, with one extra original in each assigned class. -/
open Finset
namespace Erdos23AdjacentNine.ExchangeTraceCert17
abbrev Trace := Finset (Fin 4)
abbrev Side := Finset Trace
def weight (A t : Trace) := 2*t.card+(if 0∈t then 1 else 0)+(t∩A).card
def six (A : Trace) : Side := univ.filter fun t => weight A t=6
def options (A : Trace) (j : Fin 4) := (six A).filter fun s => j∈s
def short (A : Trace) : Side := univ.filter fun t => Disjoint t A ∧ weight A t<6 ∧ 4≤weight A t
def seed (A : Trace) : Side := univ.filter fun t => Disjoint t A ∧ weight A t<6 ∧ t.Nonempty
def peel (A : Trace) (T : Side) := T.filter fun t => 6≤weight A t+(T.filter fun s => Disjoint t s).card

private def mid (A : Trace) : Side := (seed A).filter fun t => 3≤weight A t
private def pairs (A : Trace) : Side := (seed A).filter fun t => 2≤t.card

set_option maxRecDepth 16384 in
private theorem small : ∀ A : Trace,A.Nonempty → (short A).card≤3 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem stages : ∀ A : Trace,A.Nonempty →
    peel A (seed A)⊆mid A ∧ peel A (mid A)⊆pairs A ∧ peel A (pairs A)=∅ := by
  decide +kernel

/-- In at most eight vertices split across two complementary sides, every
active trace avoiding the assigned classes would be eliminated. -/
theorem no_active (A : Trace) (pos : A.Nonempty) (X Y : Side) (sz : X.card+Y.card≤8)
    (ax : ∀ s∈X,Disjoint s A ∧ weight A s<6 ∧ 6≤weight A s+(Y.filter fun t => Disjoint s t).card)
    (ay : ∀ s∈Y,Disjoint s A ∧ weight A s<6 ∧ 6≤weight A s+(X.filter fun t => Disjoint s t).card) : X=∅ := by
  have limit (S T : Side) (sz : S.card+T.card≤8)
      (ok : ∀ s∈S,Disjoint s A ∧ weight A s<6 ∧ 6≤weight A s+(T.filter fun t => Disjoint s t).card) : S.card≤5 := by
    by_contra! many
    have sub : S⊆short A := by
      intro s sm
      obtain ⟨sep,wt,need⟩ := ok s sm
      have hi := card_le_card (filter_subset (fun t => Disjoint s t) T)
      exact mem_filter.mpr ⟨mem_univ _,sep,wt,by omega⟩
    have hi := (card_le_card sub).trans (small A pos); omega
  have bx := limit X Y sz ax
  have by' := limit Y X (by omega) ay
  let K := X∪Y
  have data (s) (sm : s∈K) : Disjoint s A ∧ weight A s<6 ∧ s.Nonempty ∧
      6≤weight A s+(K.filter fun t => Disjoint s t).card := by
    have step (S : Side) (sub : S⊆K) (le : S.card≤5) (ok : Disjoint s A ∧ weight A s<6 ∧
        6≤weight A s+(S.filter fun t => Disjoint s t).card) : Disjoint s A ∧ weight A s<6 ∧ s.Nonempty ∧
        6≤weight A s+(K.filter fun t => Disjoint s t).card := by
      have h := card_le_card (filter_subset (fun t => Disjoint s t) S)
      have nz : s.Nonempty := by
        by_contra off
        rw [not_nonempty_iff_eq_empty.mp off] at ok
        simp [weight] at ok
        omega
      exact And.intro ok.1 ⟨ok.2.1,nz,ok.2.2.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _)⟩
    rcases mem_union.mp sm with xm|ym
    · exact step Y subset_union_right by' (ax s xm)
    · exact step X subset_union_left bx (ay s ym)
  have init : K⊆seed A := fun s sm => mem_filter.mpr ⟨mem_univ _,(data s sm).1,(data s sm).2.1,(data s sm).2.2.1⟩
  have pass (T : Side) (sub : K⊆T) : K⊆peel A T := fun s sm => mem_filter.mpr
    ⟨sub sm,(data s sm).2.2.2.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ sub)) _)⟩
  obtain ⟨h,k,last⟩ := stages A pos
  have z := pass _ ((pass _ ((pass _ init).trans h)).trans k)
  rw [last] at z
  exact subset_empty.mp (subset_trans (subset_union_left : X⊆K) z)

private def OnSet {α : Type*} (T : Finset α) (f : α → Prop) := ∀ t∈T,f t
private instance {α : Type*} (T : Finset α) (f : α → Prop) [DecidablePred f] : Decidable (OnSet T f) := Finset.decidableDforallFinset

def alternative (A : Trace) : Prop :=
  ((∀ t∈six A,(t∩A).Nonempty) ∧ (∑ j∈A,(options A j).card)<9-A.card) ∨
  (0∈A ∧ OnSet (options A 0).powerset fun T => T.card+weight A ((insert 0 (T.biUnion id))ᶜ)<7)
private instance (A : Trace) : Decidable (alternative A) := by unfold alternative; infer_instance

set_option maxRecDepth 16384 in
theorem final_options : ∀ A : Trace,1≤A.card → A.card≤2 → alternative A := by decide +kernel

#print axioms no_active
#print axioms final_options
end Erdos23AdjacentNine.ExchangeTraceCert17
