import FourRowConditions22

open Finset SimpleGraph
namespace Erdos23AdjacentNine.FourRowCapacity22
open ThreeCommonCore22 (V)
open FourCommonEdge22 (six)
open FourCommonBudget22 (outside)
open FourRowSlots22 (base cross joined hood)
open FourRowConditions22 (side limit mandatory enough family avoids covers)
open TwoFivesEdgeCode22 (Pair ordered)

private def key (rev : Bool) (z : Pair) := if rev then z.2 else z.1
private def dest (rev : Bool) (z : Pair) := if rev then z.1 else z.2

set_option maxRecDepth 10000 in
private theorem layout :
    (∀ rev : Bool,∀ z∈cross,key rev z∈side rev ∧ dest rev z∈side (!rev)) ∧
    (∀ b rev : Bool,∀ i∈side rev,(hood (base b) i).card=mandatory b rev i) ∧
    (∀ b rev : Bool,∀ i∈side rev,Disjoint (hood (base b) i) (side (!rev))) ∧
    (∀ i∈six,∀ j∈six,¬joined cross i j) ∧
    (∀ rev : Bool,∀ i∈side rev,i.val<9) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- Soundness of both capacity tests; every selected cross edge consumes
one slot on each side, disjoint from those occupied by the mandatory edges. -/
theorem admissible (K : SimpleGraph V) [DecidableRel K.Adj] {b : Bool} {T : Finset Pair}
    (sub : T⊆cross) (code : ordered K=base b∪T) (size : T.card+b.toNat=12)
    (degrees : ∀ i : V,i.val<9 → K.degree i≤4) (S : Finset V)
    (ind : ∀ i∈S,∀ j∈S,¬K.Adj i j)
    (dom : ∀ i : V,i∉S → ∃ j∈S,K.Adj i j) : avoids b S ∧ covers b S ∧ enough b false S ∧ enough b true S := by
  classical
  have edges (i j : V) : K.Adj i j ↔ joined (base b) i j ∨ joined T i j := by
    rw [FourRowSlots22.adjacency,code]
    simp only [joined,mem_union]; tauto
  have test (rev : Bool) : enough b rev S := by
    let F := fun i : V => T.filter fun z => key rev z=i
    have total : T.card=∑ i∈side rev,(F i).card :=
      card_eq_sum_card_fiberwise (f:=key rev) (fun z h => (layout.1 rev z (sub h)).1)
    have loc (i : V) (hi : i∈side rev) : (F i).card≤limit b rev S i := by
      let C := (F i).image (dest rev)
      have eq : C.card=(F i).card := by
        apply card_image_of_injOn
        intro z hz y hy same
        have keys := (mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm
        cases rev <;> simp only [key,dest,Bool.false_eq_true,if_false,if_true] at same keys
        · exact Prod.ext keys same
        · exact Prod.ext same keys
      have info {j} (h : j∈C) : j∈side (!rev) ∧ K.Adj i j := by
        obtain ⟨z,zm,rfl⟩ := mem_image.mp h
        obtain ⟨zt,zi⟩ := mem_filter.mp zm
        refine ⟨(layout.1 rev _ (sub zt)).2,(edges _ _).mpr (Or.inr ?_)⟩
        rw [←zi]
        cases rev
        · exact Or.inl zt
        · exact Or.inr zt
      have other : C⊆side (!rev) := fun _ h => (info h).1
      have dis := (layout.2.2.1 b rev i hi).mono_right other
      have included : hood (base b) i∪C⊆K.neighborFinset i := by
        intro j h
        apply (K.mem_neighborFinset _ _).mpr
        exact (mem_union.mp h).elim (fun q => (edges _ _).mpr (Or.inl (mem_filter.mp q).2)) (fun q => (info q).2)
      have room := (card_le_card included).trans ((K.card_neighborFinset_eq_degree _).le.trans (degrees i (layout.2.2.2.2 rev i hi)))
      rw [card_union_of_disjoint dis,layout.2.1 b rev i hi] at room
      rw [←eq]
      apply le_min (by omega)
      by_cases h : i∈S
      · simp only [h,if_true]
        exact card_le_card fun j hj => mem_sdiff.mpr ⟨other hj,fun k => ind i h j k (info hj).2⟩
      · simpa only [h,if_false] using card_le_card other
    have le := sum_le_sum loc
    change 12≤(∑ i∈side rev,limit b rev S i)+b.toNat
    omega
  refine ⟨?_,?_,test false,test true⟩
  · intro z hz hi hj
    exact ind _ hi _ hj ((edges _ _).mpr (Or.inl (Or.inl hz)))
  · intro ss i hm
    obtain ⟨j,jm,edge⟩ := dom i (mem_sdiff.mp hm).2
    refine ⟨j,jm,((edges _ _).mp edge).resolve_right ?_⟩
    intro h
    apply layout.2.2.2.1 i (mem_sdiff.mp hm).1 j (ss jm)
    exact h.elim (fun x => Or.inl (sub x)) (fun x => Or.inr (sub x))

#print axioms admissible
end Erdos23AdjacentNine.FourRowCapacity22
