import FourRowConditions22

open Finset
namespace Erdos23AdjacentNine.FourRowTable22
open ThreeCommonCore22 (V)
open FourCommonEdge22 (six)
open FourCommonBudget22 (outside)
open FourRowSlots22 (base cross joined)
open FourRowConditions22
private def skeleton : Finset TwoFivesEdgeCode22.Pair :=
  {(0,9),(1,9),(2,9),(3,9),(4,9),(0,10),(1,10),(2,10),(3,10),(5,10)}
private theorem simplifyBase (b : Bool) : base b=skeleton∪FourRowSlots22.extra b := by
  cases b <;> decide +kernel

private abbrev decode := ThreeCommonTable22.subset

/-- Every subset has an eleven-bit representation. -/
private theorem encode (S : Finset V) : ∃ m<2048,decode m=S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by decide,by decide⟩
  | insert i S _ ih =>
    obtain ⟨m,hm,rfl⟩ := ih
    have small : 2^i.val < 2^11 := Nat.pow_lt_pow_right (by decide) i.isLt
    refine ⟨2^i.val ||| m,Nat.or_lt_two_pow small hm,?_⟩
    ext j
    simp only [decode,ThreeCommonTable22.subset,mem_filter,mem_univ,true_and,mem_insert,
      Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,Fin.ext_iff]
    tauto

private def clearEdges (F : Finset TwoFivesEdgeCode22.Pair) (S : Finset V) : Prop :=
  ∀ z∈F,z.1∈S → z.2∉S
private instance (F) (S) : Decidable (clearEdges F S) := by unfold clearEdges; infer_instance
private def hit (b : Bool) (S : Finset V) : Prop :=
  S⊆six → ∀ i∈six\S,∃ j∈S,joined (skeleton∪FourRowSlots22.extra b) i j
private instance (b) (S) : Decidable (hit b S) := by unfold hit; infer_instance
private def rowTest (b : Bool) (m : ℕ) : Prop :=
  let S := decode m
  S.card=5 → clearEdges skeleton S → clearEdges (FourRowSlots22.extra b) S →
    hit b S → enough b false S → enough b true S → S∈family
private instance (b : Bool) (m : ℕ) : Decidable (rowTest b m) := by unfold rowTest; dsimp only; infer_instance

private def batch (b : Bool) (q : Fin 64) : Prop := ∀ r : Fin 32,rowTest b (32*q.val+r.val)
private instance (b : Bool) (q : Fin 64) : Decidable (batch b q) := by unfold batch; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem checked (b : Bool) (q : Fin 64) : batch b q := by
  cases b <;> fin_cases q <;> decide +kernel

/-- Count cross-edge slots separately from each side of the bipartition. -/
theorem table (b : Bool) (S : Finset V) (five : S∈(univ : Finset V).powersetCard 5)
    (ind : avoids b S) (dom : covers b S) (left : enough b false S) (right : enough b true S) : S∈family := by
  obtain ⟨m,hm,rfl⟩ := encode S
  let q : Fin 64 := ⟨m/32,by omega⟩
  let r : Fin 32 := ⟨m%32,Nat.mod_lt _ (by decide)⟩
  have eq : 32*q.val+r.val=m := Nat.div_add_mod _ _
  have test := checked b q r
  rw [eq] at test
  have inc : skeleton⊆base b := simplifyBase b ▸ subset_union_left
  exact test (mem_powersetCard.mp five).2 (fun z h => ind z (inc h))
    (fun z h => ind z (mem_union_right _ h)) (by simpa only [hit,covers,simplifyBase b] using dom) left right

theorem three : family.card=3 := by decide

#print axioms table
end Erdos23AdjacentNine.FourRowTable22
