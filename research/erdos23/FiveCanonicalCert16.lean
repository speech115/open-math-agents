import FiveCanonical16

/-! Split the smaller-side enumeration by its first trace. The remaining
side size is at most two. Each family checks the exact opposite-side width
and the required number of disjoint neighbours for each trace. -/
open Finset (mem_univ)
namespace Erdos23AdjacentNine.FiveCanonicalCert16
open FiveBlock16 (Trace Side)
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open private alphabet choose from FiveBlock16
open private check from FiveCanonical16

private def headCase (k j : ℕ) := choose k (alphabet.drop (j+1)) (fun X =>
  check (k+1) (insert (alphabet[j]?.getD ∅) X))

private theorem joinHead (k : ℕ) (t : Trace) (ts : List Trace) (f : Side → Bool)
    (left : choose k ts (fun X => f (insert t X))=true) (right : choose (k+1) ts f=true) :
    choose (k+1) (t::ts) f=true := by rw [choose,right,left]; rfl

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
local macro "checkHeads" : tactic => `(tactic|
  (intro k; fin_cases k <;>
    simp only [headCase,alphabet,List.drop_succ_cons,List.drop_zero,List.drop_nil,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,choose,
      Bool.and_true,Bool.true_and,Bool.and_eq_true]
   all_goals repeat' apply And.intro
   all_goals as_aux_lemma => decide +kernel))

private theorem head0 : ∀ k : Fin 3,headCase k.val 0=true := by checkHeads
private theorem head1 : ∀ k : Fin 3,headCase k.val 1=true := by checkHeads
private theorem head2 : ∀ k : Fin 3,headCase k.val 2=true := by checkHeads
private theorem head3 : ∀ k : Fin 3,headCase k.val 3=true := by checkHeads
private theorem head4 : ∀ k : Fin 3,headCase k.val 4=true := by checkHeads
private theorem head5 : ∀ k : Fin 3,headCase k.val 5=true := by checkHeads
private theorem head6 : ∀ k : Fin 3,headCase k.val 6=true := by checkHeads
private theorem head7 : ∀ k : Fin 3,headCase k.val 7=true := by checkHeads
private theorem head8 : ∀ k : Fin 3,headCase k.val 8=true := by checkHeads
private theorem head9 : ∀ k : Fin 3,headCase k.val 9=true := by checkHeads
private theorem head10 : ∀ k : Fin 3,headCase k.val 10=true := by checkHeads
private theorem head11 : ∀ k : Fin 3,headCase k.val 11=true := by checkHeads
private theorem head12 : ∀ k : Fin 3,headCase k.val 12=true := by checkHeads
private theorem head13 : ∀ k : Fin 3,headCase k.val 13=true := by checkHeads
private theorem head14 : ∀ k : Fin 3,headCase k.val 14=true := by checkHeads
private theorem head15 : ∀ k : Fin 3,headCase k.val 15=true := by checkHeads

private theorem zeroCase : choose 0 alphabet (check 0)=true := by
  rw [choose]
  decide +kernel

attribute [local irreducible] check
private theorem positive (k : Fin 3) : choose (k.val+1) alphabet (check (k.val+1))=true := by
  apply joinHead
  · exact head0 k
  apply joinHead
  · exact head1 k
  apply joinHead
  · exact head2 k
  apply joinHead
  · exact head3 k
  apply joinHead
  · exact head4 k
  apply joinHead
  · exact head5 k
  apply joinHead
  · exact head6 k
  apply joinHead
  · exact head7 k
  apply joinHead
  · exact head8 k
  apply joinHead
  · exact head9 k
  apply joinHead
  · exact head10 k
  apply joinHead
  · exact head11 k
  apply joinHead
  · exact head12 k
  apply joinHead
  · exact head13 k
  apply joinHead
  · exact head14 k
  apply joinHead
  · exact head15 k
  rw [choose]

/-- The smaller-side search checks every block against its twelve normal forms. -/
theorem checked_blocks : FiveCanonical16.normalizeBlocks=true := by
  apply allOn_iff.mpr; intro k _
  fin_cases k
  · exact zeroCase
  · exact positive 0
  · exact positive 1
  · exact positive 2

#print axioms checked_blocks
end Erdos23AdjacentNine.FiveCanonicalCert16
