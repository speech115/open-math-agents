import SixCoreOrbit16

/-! Five distinct maximal independent sets of sizes at most three in a
triangle-free graph on six vertices impose a joint edge and size bound. -/
open Finset
namespace Erdos23AdjacentNine.SixIndependentBudget15
open SixCoreShapes16 (Label)
open SixOrbitCheck16 (Matrix volume grow word)

def rows (b : Matrix) : Finset (Finset Label) := univ.filter fun s =>
  s.card≤3 ∧ (∀ i∈s,∀ j∈s,b i j=false) ∧ (∀ i : Label,i∉s → ∃ j∈s,b i j=true)

private def test (w r : Nat) : Bool :=
  let b := grow 5 w r
  let A := rows b
  decide ((∀ i j k : Label,b i j=true → b j k=true → b i k=false) →
    5≤A.card → volume b+2*(10+min 5 (A.filter fun s => s.card=3).card)≤40)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem entry (k : Fin 14) : ∀ r : Fin 32,test (word 5 k) r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem budget (k : Fin 14) (r : Fin 32) (F : Finset (Finset Label)) (fc : F.card=5)
    (valid : F⊆rows (grow 5 (word 5 k) r))
    (tri : ∀ i j h : Label,grow 5 (word 5 k) r i j=true → grow 5 (word 5 k) r j h=true →
      grow 5 (word 5 k) r i h=false) :
    volume (grow 5 (word 5 k) r)+2*(∑ s∈F,s.card)≤40 := by
  classical
  let A := rows (grow 5 (word 5 k) r)
  have h := of_decide_eq_true (entry k r)
  change (_ → 5≤A.card → _) at h
  have lim := h tri (fc ▸ card_le_card valid)
  have small (s) (sm : s∈F) : s.card≤2+(if s.card=3 then 1 else 0) := by
    have ht := (mem_filter.mp (valid sm)).2.1
    split_ifs <;> omega
  have sum := sum_le_sum small
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,fc,sum_boole,Nat.cast_id] at sum
  have bound := card_le_card (filter_subset_filter (fun s : Finset Label => s.card=3) valid)
  have cap := card_le_card (filter_subset (fun s : Finset Label => s.card=3) F)
  change volume _+2*(10+min 5 (A.filter (fun s => s.card=3)).card)≤40 at lim
  change _≤(A.filter (fun s => s.card=3)).card at bound
  omega

#print axioms budget
end Erdos23AdjacentNine.SixIndependentBudget15
