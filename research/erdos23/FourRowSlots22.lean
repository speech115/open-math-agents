import FourCommonEdge22

open Finset SimpleGraph
namespace Erdos23AdjacentNine.FourRowSlots22
open ThreeCommonCore22 (V)
open FourCommonEdge22 (six)
open FourCommonBudget22 (outside)
open TwoFivesEdgeCode22 (Pair ordered fixed free)

def cross : Finset Pair := six ×ˢ outside
def extra (b : Bool) : Finset Pair := if b then {(4,5)} else ∅
def base (b : Bool) : Finset Pair := fixed 4∪extra b
def joined (P : Finset Pair) (i j : V) : Prop := (i,j)∈P ∨ (j,i)∈P
instance (P : Finset Pair) (i j : V) : Decidable (joined P i j) := inferInstanceAs (Decidable (_ ∨ _))
def hood (P : Finset Pair) (i : V) : Finset V := univ.filter (joined P i)

private theorem geometry :
    (∀ z∈free 4,z∈cross ∨ z=(4,5) ∨ (z.1∈outside ∧ z.2∈outside)) ∧
    Disjoint (fixed 4) (free 4) ∧
    (∀ b : Bool,Disjoint (base b) cross) ∧
    (∀ z∈cross,z.1<z.2) ∧ (∀ z∈fixed 4,z.1<z.2) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> (set_option maxRecDepth 10000 in decide +kernel)

theorem split (K : SimpleGraph V) [DecidableRel K.Adj] {R : Finset Pair}
    (sub : R⊆free 4) (size : R.card=12) (code : ordered K=fixed 4∪R)
    (ind : ∀ i∈outside,∀ j∈outside,¬K.Adj i j) :
    ∃ b : Bool,∃ T⊆cross,ordered K=base b∪T ∧ T.card+b.toNat=12 := by
  classical
  let b := decide ((4,5)∈R)
  let T := R∩cross
  have flag : ∀ z : Pair,z∈extra b ↔ z=(4,5) ∧ z∈R := by
    intro z
    by_cases eq : z=(4,5)
    · subst z; by_cases h : ((4,5):Pair)∈R <;> simp [extra,b,h]
    · by_cases h : ((4,5):Pair)∈R <;> simp [extra,b,h,eq]
  have all : R=extra b∪T := by
    ext z
    constructor
    · intro h
      rcases geometry.1 z (sub h) with c|one|out
      · exact mem_union_right _ (mem_inter.mpr ⟨h,c⟩)
      · exact mem_union_left _ ((flag z).mpr ⟨one,h⟩)
      · have edge := (mem_filter.mp (code.symm ▸ mem_union_right _ h : z∈ordered K)).2.2
        exact False.elim (ind z.1 out.1 z.2 out.2 edge)
    · rintro h
      exact (mem_union.mp h).elim (fun k => ((flag z).mp k).2) (fun k => (mem_inter.mp k).1)
  have dis : Disjoint (extra b) T := (geometry.2.2.1 b).mono (show extra b⊆base b from subset_union_right) inter_subset_right
  have ec : (extra b).card=b.toNat := by cases b <;> decide
  rw [all,card_union_of_disjoint dis,ec] at size
  exact ⟨b,T,inter_subset_right,by rw [code,all,base,union_assoc],by omega⟩

theorem adjacency (K : SimpleGraph V) [DecidableRel K.Adj] (i j : V) :
    K.Adj i j ↔ joined (ordered K) i j := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,lt,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,gt,h.symm⟩)
  · rintro (h|h)
    · exact (mem_filter.mp h).2.2
    · exact (mem_filter.mp h).2.2.symm

#print axioms split
end Erdos23AdjacentNine.FourRowSlots22
