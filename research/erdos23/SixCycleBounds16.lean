import SixOriginalCut16

/-! Test one labelled incidence pattern for a four-cycle and two isolated
full singleton vertices. The statement here assumes this pattern explicitly. -/
open Finset
namespace Erdos23AdjacentNine.SixCycleBounds16
abbrev Label := Fin 6
abbrev Trace := Finset Label

/-- Neighbours among the six pair representatives of four cycle
vertices (rows zero through three) and two isolated vertices. -/
def rows (u v : Trace) : Fin 6 → Trace := ![{0,1},{0,2},{3,4},{3,5},u,v]
/-- The unique edge among the lows joins zero and one. -/
def lows : Fin 6 → Finset (Fin 4) := ![{0,2},{0,2},{1,3},{1,3},{0,2},{0,3}]

def hits (u v : Trace) (i : Label) := (univ.filter fun r => i∈rows u v r).card
def freeLows (u v : Trace) (i : Label) := univ.filter fun j => ∀ r,i∈rows u v r → j∉lows r
def allowed (u v : Trace) (i : Label) := univ.filter fun j => i≠j ∧ ∀ r,i∈rows u v r → j∉rows u v r
private def least (u v : Trace) (i : Label) := (8-(hits u v i+(freeLows u v i).card)+1)/2

private def canFill (u v : Trace) :=
  decide (∀ i : Label,∃ d∈range 6,d≤(allowed u v i).card ∧
    hits u v i+2*d≤8 ∧ 8≤hits u v i+2*d+(freeLows u v i).card)
private def passes (u v : Trace) := decide (Disjoint u {3,4} ∨ Disjoint u {3,5}) ||
  !canFill u v || decide (7<∑ i∈v,least u v i)

private def triples : List Trace :=
  [{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},
   {1,2,3},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5}]
private theorem covers : ∀ u : Trace,u.card=3 → u∈triples := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem checked : triples.all (fun u => triples.all (passes u))=true := by
  unfold triples
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- No pair of isolated three-label rows can meet the degree budgets of
this pattern. The final degree sum is over the independent neighbours
of the last isolated vertex in the seven-edge representative graph. -/
theorem impossible_layout (u v : Trace) (uc : u.card=3) (vc : v.card=3)
    (first : ¬Disjoint u {3,4}) (second : ¬Disjoint u {3,5})
    (degree : Label → ℕ) (low : Label → ℕ)
    (bounds : ∀ i,degree i≤(allowed u v i).card ∧ low i≤(freeLows u v i).card)
    (balance : ∀ i,hits u v i+2*degree i+low i=8)
    (edgeBudget : (∑ i∈v,degree i)≤7) : False := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked u (covers u uc)) v (covers v vc)
  have possible : canFill u v=true := by
    apply decide_eq_true; intro i
    have sub : allowed u v i⊆univ.erase i := fun j m => mem_erase.mpr ⟨(mem_filter.mp m).2.1.symm,mem_univ _⟩
    have size := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at size
    have b := bounds i; have d := balance i
    exact ⟨degree i,mem_range.mpr (by omega),b.1,by omega,by omega⟩
  simp only [passes,first,second,or_self,decide_false,possible,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] at ok
  have le := sum_le_sum (s:=v) (f:=least u v) (g:=degree) (by
    intro i _; unfold least; have b := (bounds i).2; have d := balance i; omega)
  omega

#print axioms impossible_layout
end Erdos23AdjacentNine.SixCycleBounds16
