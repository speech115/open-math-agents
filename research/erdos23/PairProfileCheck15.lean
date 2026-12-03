import PairWords15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.PairProfileCheck15
open PairWords15
abbrev Ticket := ℕ × ℕ × ℕ
def Group (X : List (List ℕ)) (pre : List ℕ) (n : ℕ) (A : List ℕ) (s : ℕ) :=
  ∀ L∈TraceBags15.bags n A s,(pre++L)∈X ∨ Good (pre++L)
def verify (X : List (List ℕ)) (pre : List ℕ) : List (List ℕ) → List Ticket → Bool
  | [],cs => cs.isEmpty
  | _::_,[] => false
  | l::ls,(g,h,s)::cs => (decide (pre++l∈X) ||
      (decide (Starts (pre++l) g) && decide (cost (pre++l) h s g≤34))) && verify X pre ls cs
private theorem verified {X pre ls cs} (ok : verify X pre ls cs=true) :
    ∀ l∈ls,(pre++l)∈X ∨ Good (pre++l) := by
  induction ls generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp [verify] at ok
    | cons c cs =>
      obtain ⟨g,h,s⟩ := c
      simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
      intro l m; rcases List.mem_cons.mp m with rfl|m
      · exact ok.1.imp_right fun ⟨st,lo⟩ => ⟨g,st,leaf h s lo⟩
      · exact ih ok.2 l m
theorem closeGroup {X pre n A s} (cs : List Ticket)
    (h : verify X pre (TraceBags15.bags n A s) cs=true) : Group X pre n A s := verified h

theorem fork {X pre n a tail s} (skip : Group X pre (n+1) tail s)
    (take : Group X (pre++[a]) n (a::tail) (s-a)) : Group X pre (n+1) (a::tail) s := by
  intro L m; rw [TraceBags15.bags_cons] at m
  split at m
  · simp at m
  · rcases List.mem_append.mp m with z|z
    · exact skip L z
    · split at z
      · obtain ⟨l,lm,rfl⟩ := List.mem_map.mp z
        simpa [List.append_assoc] using take l lm
      · simp at z

#print axioms closeGroup
end Erdos23AdjacentNine.PairProfileCheck15
