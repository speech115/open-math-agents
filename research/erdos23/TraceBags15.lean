import HexagonCut15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.TraceBags15

/-- Enumerate lists of n elements of a decreasing alphabet with a given sum.
A value can be chosen several times. -/
def loop : ℕ → ℕ → List ℕ → ℕ → List (List ℕ)
  | 0,_,_,_ => []
  | _+1,0,_,s => if s=0 then [[]] else []
  | _+1,_+1,[],_ => []
  | fuel+1,n+1,a::tail,s =>
    if (n+1)*a<s then [] else
      loop fuel (n+1) tail s ++ (if a≤s then (loop fuel n (a::tail) (s-a)).map (a::·) else [])

def bags (n : ℕ) (l : List ℕ) (s : ℕ) := loop (n+l.length+1) n l s

theorem bags_cons (n a : ℕ) (tail : List ℕ) (s : ℕ) :
    bags (n+1) (a::tail) s = if (n+1)*a<s then [] else
      bags (n+1) tail s ++ (if a≤s then (bags n (a::tail) (s-a)).map (a::·) else []) := by
  simp only [bags,List.length_cons,Nat.succ_add,Nat.add_succ,loop]

theorem complete (n : ℕ) (l : List ℕ) (s : ℕ) (B : Multiset ℕ)
    (sorted : l.Pairwise (·≥·)) (size : B.card=n) (total : B.sum=s) (sub : ∀ x∈B,x∈l) :
    ∃ L∈bags n l s,(L : Multiset ℕ)=B := by
  cases n with
  | zero =>
    have empty : B=0 := Multiset.card_eq_zero.mp size
    subst B; simp at total; subst s; exact ⟨[],by simp [bags,loop],rfl⟩
  | succ n =>
    cases l with
    | nil =>
      have empty : B=0 := Multiset.eq_zero_of_forall_notMem (fun x xm => List.not_mem_nil (sub x xm))
      rw [empty,Multiset.card_zero] at size; omega
    | cons a tail =>
      have bound (x) (xm : x∈B) : x≤a := by
        rcases List.mem_cons.mp (sub x xm) with rfl|m
        · rfl
        · exact (List.pairwise_cons.mp sorted).1 _ m
      have le := Multiset.sum_le_card_nsmul B a bound
      rw [size,total,Nat.nsmul_eq_mul] at le
      rw [bags_cons,if_neg (by omega)]
      by_cases has : a∈B
      · have restore := Multiset.cons_erase has
        have ec : (B.erase a).card=n := by have h := congrArg Multiset.card restore; simp [size] at h; omega
        have es : a+(B.erase a).sum=s := by simpa only [Multiset.sum_cons,total] using congrArg Multiset.sum restore
        obtain ⟨L,lm,hL⟩ := complete n (a::tail) (s-a) (B.erase a) sorted ec (by omega)
          (fun x xm => sub x (Multiset.mem_of_mem_erase xm))
        rw [if_pos (show a≤s by omega)]
        exact ⟨a::L,List.mem_append_right _ (List.mem_map.mpr ⟨L,lm,rfl⟩),by
          change a::ₘ(L : Multiset ℕ)=B; rw [hL,restore]⟩
      · obtain ⟨L,lm,hL⟩ := complete (n+1) tail s B (List.pairwise_cons.mp sorted).2 size total
          (fun x xm => (List.mem_cons.mp (sub x xm)).resolve_left (fun e => has (e ▸ xm)))
        exact ⟨L,List.mem_append_left _ lm,hL⟩
termination_by (l.length,n)
decreasing_by all_goals subst_vars; simp_wf; first | apply Prod.Lex.right; omega | apply Prod.Lex.left; simp

#print axioms complete
end Erdos23AdjacentNine.TraceBags15
