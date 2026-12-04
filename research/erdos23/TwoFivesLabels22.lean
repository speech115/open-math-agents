import TwoFivesFrontier22

open Finset
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesLabels22

/-- Block numbers for the labelled exterior, seven full rows, one short row, and the triple. -/
def tag (c : ℕ) (k : Fin 22) : Fin 9 :=
  if k.val<c then 0 else if k.val<5 then 1 else if k.val<10-c then 2
  else if k.val<9 then 3 else if k.val=9 then 4 else if k.val=10 then 5
  else if k.val<18 then 6 else if k.val=18 then 7 else 8

def sizes (c : ℕ) : Fin 9 → ℕ := ![c,5-c,5-c,c-1,1,1,7,1,3]

private theorem tag_sizes (c : ℕ) (lo : 3≤c) (hi : c≤5) (i : Fin 9) :
    Fintype.card {k : Fin 22 // tag c k=i}=sizes c i := by
  rcases (show c=3 ∨ c=4 ∨ c=5 by omega) with rfl|rfl|rfl <;> fin_cases i <;> decide

/-- Select labels in each block. The nine disjoint images already exhaust the vertex set. -/
theorem enumerate {V : Type*} [Fintype V] (order : Fintype.card V=22)
    {c : ℕ} (lo : 3≤c) (hi : c≤5) (P : Fin 9 → Finset V) (group : V → Fin 9)
    (owns : ∀ i,∀ x∈P i,group x=i) (count : ∀ i,(P i).card=sizes c i) :
    ∃ e : Fin 22 ≃ V,∀ k,e k∈P (tag c k) := by
  classical
  let matchBlock (i : Fin 9) : {k : Fin 22 // tag c k=i} ≃ ↥(P i) :=
    Fintype.equivOfCardEq (by rw [tag_sizes c lo hi,Fintype.card_coe,count])
  let packed := (Equiv.sigmaFiberEquiv (tag c)).symm.trans (Equiv.sigmaCongrRight matchBlock)
  let unpack (v : (i : Fin 9) × ↥(P i)) : V := v.2.val
  have inj : Function.Injective unpack := by
    rintro ⟨i,x⟩ ⟨j,y⟩ (h : x.val=y.val)
    have same : i=j := (owns i x x.property).symm.trans ((congrArg group h).trans (owns j y y.property))
    subst j
    obtain rfl := Subtype.ext h
    rfl
  let f := unpack ∘ packed
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj.comp packed.injective,(Fintype.card_fin 22).trans order.symm⟩
  exact ⟨Equiv.ofBijective f bij,fun k => (matchBlock (tag c k) ⟨k,rfl⟩).property⟩

#print axioms enumerate
end Erdos23AdjacentNine.TwoFivesLabels22
