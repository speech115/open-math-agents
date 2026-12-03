import AssignedRows16

/-! Compatibility of representative neighbourhoods with the six singleton rows
in the five-label profile with one assigned label. -/
open Finset
namespace Erdos23AdjacentNine.FiveAssignedCert16
open SixteenExchange
open FourCatalog16 (allOn)

abbrev Row := Trace 5
abbrev Bag := Multiset Row
def hits (s : Bag) (j : Fin 5) := s.filter fun t => j∈t
/-- A potential representative row. Two low neighbours force the traces
of its incident double-contact singletons to be distinct. -/
def options (a b j : Fin 5) (s : Bag) : Finset Row := Id.run do
  let h := hits s j
  return univ.filter fun q =>
    let z := weight {b} {a} q + h.card
    j∉q ∧ z≤8 ∧ 8≤z+4 ∧ (j=a → z=7) ∧
      (h.card>0 → 8≤z+2) ∧ (z≤6 → h.toFinset.card=h.card) ∧
      allOn h.toFinset (fun t => decide (Disjoint q t))=true

/-- Rows at two labels must agree on the edge between their representatives. -/
def viable (a b : Fin 5) (s : Bag) : Bool :=
  allOn (univ : Finset (Fin 5)) fun j =>
    decide (((options a b j s).filter fun q =>
      allOn (univ : Finset (Fin 5)) fun i =>
        decide (((options a b i s).filter fun r => decide (i∈q) == decide (j∈r)).Nonempty)).Nonempty)

def pool (a b : Fin 5) (hit : Bool) : Finset Row :=
  univ.filter fun q => weight {b} {a} q=6 ∧ decide (a∈q)=hit


/-- Enumerate bags of a given size from a finite alphabet. Keeping or
dropping its head visits each histogram once for a duplicate-free alphabet. -/
def visit : ℕ → List Row → (Bag → Bool) → Bool
  | 0, _, f => f 0
  | _+1, [], _ => true
  | k+1, t::ts, f => visit (k+1) ts f && visit k (t::ts) (fun u => f (t ::ₘ u))
termination_by k ts _ => (k,ts.length)

private theorem of_visit (n : ℕ) (P : List Row) (f : Bag → Bool) (ok : visit n P f=true)
    (s : Bag) (size : s.card=n) (inside : ∀ t∈s,t∈P) : f s=true := by
  induction n generalizing P f s with
  | zero =>
    rw [Multiset.card_eq_zero.mp size]; simpa only [visit] using ok
  | succ k ih =>
    induction P with
    | nil =>
      obtain ⟨t,tm⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0<s.card by omega)
      exact (List.not_mem_nil (inside t tm)).elim
    | cons t ts rest =>
      rw [visit,Bool.and_eq_true] at ok
      by_cases h : t∈s
      · have decomp := Multiset.cons_erase h
        have result := ih (t::ts) (fun u => f (t ::ₘ u)) ok.2 (s.erase t)
          (by have eq := congrArg Multiset.card decomp; simp only [Multiset.card_cons] at eq; omega)
          (fun u um => inside u (Multiset.mem_of_le (Multiset.erase_le t s) um))
        simpa only [decomp] using result
      · apply rest ok.1
        intro u um
        exact (List.mem_cons.mp (inside u um)).resolve_left (fun eq => h (eq ▸ um))

def checks (a b : Fin 5) (P E : List Row) : Bool :=
  visit 6 P (fun s => !viable a b s) &&
  E.all (fun t => visit 5 P (fun s => !viable a b (t ::ₘ s)))

def covers (a b : Fin 5) (P E : List Row) := decide (P.toFinset=pool a b false ∧ E.toFinset=pool a b true)

theorem exclude_covered (a b : Fin 5) (P E : List Row) (cov : covers a b P E=true)
    (ok : checks a b P E=true) (s : Bag) (size : s.card=6) (rows : ∀ t∈s,weight {b} {a} t=6)
    (bound : (hits s a).card≤1) : viable a b s=false := by
  obtain ⟨pEq,eEq⟩ := of_decide_eq_true cov
  unfold checks at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨noHit,oneHit⟩ := ok
  have ordinary (t) (tm : t∈s) (off : a∉t) : t∈P := List.mem_toFinset.mp (pEq ▸
    mem_filter.mpr ⟨mem_univ _,rows t tm,by simp [off]⟩)
  by_cases empty : hits s a=0
  · have r := of_visit 6 P _ noHit s size (fun t tm => ordinary t tm (by
        intro h; exact Multiset.notMem_zero t (empty ▸ (show t∈hits s a from Multiset.mem_filter.mpr ⟨tm,h⟩))))
    simpa using r
  · have c : (hits s a).card=1 := by have h := Multiset.card_pos.mpr empty; omega
    obtain ⟨t,eq⟩ := Multiset.card_eq_one.mp c
    have tm : t∈hits s a := eq ▸ Multiset.mem_singleton_self _
    obtain ⟨ts,at'⟩ := Multiset.mem_filter.mp tm
    have te : t∈E := List.mem_toFinset.mp (eEq ▸ mem_filter.mpr ⟨mem_univ _,rows t ts,by simp [at']⟩)
    let u := s.filter (fun z => a∉z)
    have dec : t ::ₘ u=s := by
      have e := Multiset.filter_add_not (fun z : Row => a∈z) s
      change hits s a + u=s at e
      simpa [eq] using e
    have uc : u.card=5 := by have e := congrArg Multiset.card dec; simp only [Multiset.card_cons] at e; omega
    have r := of_visit 5 P _ (List.all_eq_true.mp oneHit t te) u uc
      (fun z zm => ordinary z (Multiset.mem_filter.mp zm).1 (Multiset.mem_filter.mp zm).2)
    simpa [dec] using r

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000



local macro "check_bags" : tactic => `(tactic|
  (simp only [checks,visit,List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,Bool.and_eq_true]
   repeat' apply And.intro
   all_goals as_aux_lemma => decide +kernel))

private theorem separate (a b : Fin 5) (ab : a≠b) (s : Bag) (size : s.card=6)
    (rows : ∀ t∈s,weight {b} {a} t=6) (bound : (hits s a).card≤1) : viable a b s=false := by
  apply exclude_covered a b [univ \ {a,b}] [{a,b}] _ _ s size rows bound
  · fin_cases a <;> fin_cases b <;> first | exact (ab rfl).elim | decide +kernel
  · simp only [checks,visit,List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,Bool.and_eq_true]
    fin_cases a <;> fin_cases b <;> first | exact (ab rfl).elim | as_aux_lemma => decide +kernel

/-- The representative constraints exclude every bag of six weight-six rows.
The two alphabets below are the ordinary and exceptional rows. -/
theorem no_five_assigned_rows (a b : Fin 5) (s : Bag) (size : s.card=6)
    (rows : ∀ t∈s,weight {b} {a} t=6) (bound : (hits s a).card≤1) : viable a b s=false := by
  by_cases ab : a=b
  · subst b; fin_cases a
    · exact exclude_covered 0 0 [{1,2,3},{1,2,4},{1,3,4},{2,3,4}] [{0,1},{0,2},{0,3},{0,4}]
        (by decide +kernel) (by check_bags) s size rows bound
    · exact exclude_covered 1 1 [{0,2,3},{0,2,4},{0,3,4},{2,3,4}] [{1,0},{1,2},{1,3},{1,4}]
        (by decide +kernel) (by check_bags) s size rows bound
    · exact exclude_covered 2 2 [{0,1,3},{0,1,4},{0,3,4},{1,3,4}] [{2,0},{2,1},{2,3},{2,4}]
        (by decide +kernel) (by check_bags) s size rows bound
    · exact exclude_covered 3 3 [{0,1,2},{0,1,4},{0,2,4},{1,2,4}] [{3,0},{3,1},{3,2},{3,4}]
        (by decide +kernel) (by check_bags) s size rows bound
    · exact exclude_covered 4 4 [{0,1,2},{0,1,3},{0,2,3},{1,2,3}] [{4,0},{4,1},{4,2},{4,3}]
        (by decide +kernel) (by check_bags) s size rows bound
  · exact separate a b ab s size rows bound

#print axioms no_five_assigned_rows
end Erdos23AdjacentNine.FiveAssignedCert16
