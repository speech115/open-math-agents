import FiveReduced16

/-! Check the normalized block against every legal completion by a second
block and isolated weight-six traces. Each family is checked separately. -/
open Finset
namespace Erdos23AdjacentNine.FiveReducedCert16
open FiveBlock16 (Trace weight)
open FiveCatalogue16 (Bag)
open FiveCanonical16 (bag decode forms three)
open FiveCatalogueOrbit16 (test)
open FiveReduced16 (reduced)
open FiveAssignedCert16 (visit)
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open private iso_members from FiveReduced16
open private of_visit from FiveAssignedCert16

private def alphabet : List Trace := [decode 14,decode 22,decode 26,decode 28]
private theorem cover : ∀ t : Trace,weight t=6 → t∈alphabet := by decide +kernel

private theorem filled (a b : Bag) (n : ℕ) (size : 7-(a.card+b.card)=n)
    (ok : visit n alphabet (fun q => test (a+b+q))=true) : reduced a b=true := by
  unfold reduced; by_cases room : a.card+b.card≤7
  · simp only [room,decide_true,Bool.not_true,Bool.false_or,size]
    apply allOn_iff.mpr; intro q qm
    obtain ⟨qc,wt⟩ := iso_members _ q qm
    exact of_visit n alphabet _ ok q qc (fun t tm => cover t (wt t tm))
  · simp [room]

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

local macro "emptyTail" : tactic => `(tactic|
  (apply filled _ _ 0 (by decide +kernel)
   simp only [visit]
   decide +kernel))
local macro "fillTail" n:num : tactic => `(tactic|
  (apply filled _ _ $n (by decide +kernel)
   simp only [alphabet,visit,Bool.true_and,Bool.and_eq_true]
   repeat' apply And.intro
   all_goals as_aux_lemma => decide +kernel))
local macro "overSize" : tactic => `(tactic|
  (unfold reduced; apply Bool.or_eq_true_iff.mpr; left; decide +kernel))

private theorem family0 : allOn (insert 0 three) (reduced (bag [3,5,24]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · fillTail 4
  · fillTail 1
  · fillTail 1
  · fillTail 1
  · fillTail 1
  · fillTail 1
  · fillTail 1

private theorem family1 : allOn (insert 0 three) (reduced (bag [3,5,10,20]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · fillTail 3
  · emptyTail
  · emptyTail
  · emptyTail
  · emptyTail
  · emptyTail
  · emptyTail

private theorem family2 : allOn (insert 0 three) (reduced (bag [1,2,5,12,20,24]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · fillTail 1
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

private theorem family3 : allOn (insert 0 three) (reduced (bag [2,3,5,9,12,17]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · fillTail 1
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

private theorem family4 : allOn (insert 0 three) (reduced (bag [2,5,5,9,17,24]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · fillTail 1
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

private theorem family5 : allOn (insert 0 three) (reduced (bag [3,3,5,5,24,24]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · fillTail 1
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

private theorem family6 : allOn (insert 0 three) (reduced (bag [3,3,5,9,20,24]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · fillTail 1
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

private theorem family7 : allOn (insert 0 three) (reduced (bag [3,5,6,9,17,24]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · fillTail 1
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

private theorem family8 : allOn (insert 0 three) (reduced (bag [1,3,5,6,9,10,12]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · emptyTail
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

private theorem family9 : allOn (insert 0 three) (reduced (bag [2,5,5,9,9,20,24]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · emptyTail
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

private theorem family10 : allOn (insert 0 three) (reduced (bag [2,5,5,9,12,17,24]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · emptyTail
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

private theorem family11 : allOn (insert 0 three) (reduced (bag [3,3,5,6,9,24,24]))=true := by
  apply allOn_iff.mpr; intro b bm
  simp only [three,mem_insert,mem_singleton] at bm
  rcases bm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · emptyTail
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize
  · overSize

/-- Every completion of the twelve normalized blocks passes the trace test. -/
theorem checked_completions : FiveReduced16.table=true := by
  apply allOn_iff.mpr; intro a am
  simp only [forms,mem_insert,mem_singleton] at am
  rcases am with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact family0
  · exact family1
  · exact family2
  · exact family3
  · exact family4
  · exact family5
  · exact family6
  · exact family7
  · exact family8
  · exact family9
  · exact family10
  · exact family11

#print axioms checked_completions
end Erdos23AdjacentNine.FiveReducedCert16
