import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Field.Rat

/-!
# A144686. Maximum size of a connected acyclic domain of maximum diameter

Source: https://oeis.org/A144686 (OEIS Foundation, CC BY-SA 4.0).
Credit: @speech115

We use Monjardet, *Acyclic domains of linear orders: a survey*, §1, for
acyclicity by value restriction and for distance within the domain.
A144685 counts the orders satisfying Fishburn's alternating scheme (§5).
The comparison from 34 onward follows the quantifier in the OEIS comment.
Theorem 9 of Karpov and Slinko (doi:10.1007/s11238-022-09878-9) states
the comparison at 34.
-/

namespace OMA.S_oeis_a144686

/-- A permutation sends each alternative to its rank, with 0 ranked first. -/
abbrev Ranking (n : ℕ) := Equiv.Perm (Fin n)

/-- On every triple, some alternative omits some rank in every order in D. -/
def acyclic {n : ℕ} (D : Finset (Ranking n)) : Prop :=
  ∀ T : Finset (Fin n), T.card = 3 → ∃ x ∈ T, ∃ k : Fin 3,
    ∀ p ∈ D, (T.filter (fun y => p y < p x)).card ≠ k.val

/-- Edges exchange the alternatives in two consecutive positions. -/
def domainGraph {n : ℕ} (D : Finset (Ranking n)) : SimpleGraph ↥D :=
  SimpleGraph.fromRel fun p q => ∃ i j : Fin n, i.val + 1 = j.val ∧
    ∀ x, q.val x = Equiv.swap i j (p.val x)

/-- The maximum over connected acyclic domains of the prescribed diameter. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun D : Finset (Ranking n) =>
    acyclic D ∧ (domainGraph D).Connected ∧
      (domainGraph D).diam = n * (n - 1) / 2)).sup Finset.card

/-- In one-based labels an even middle alternative is never last, and
an odd middle alternative is never first. Reversing all ranks gives the dual scheme. -/
noncomputable def fishburn (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Ranking n =>
    ∀ i j k : Fin n, i < j → j < k →
      if (j.val + 1) % 2 = 0 then ¬ (p i < p j ∧ p k < p j)
      else ¬ (p j < p i ∧ p j < p k))).card

theorem main :
    (∃ N, ∀ n ≥ N, (2076 / 1000 : ℚ) ^ n ≤ (a n : ℚ) ∧
      (a n : ℚ) ≤ (2487 / 1000 : ℚ) ^ n) ∧
    (∀ C : ℕ, ∃ N, ∀ n ≥ N, C * fishburn n < a n) ∧
    (∀ n ≥ 34, fishburn n < a n) := by
  sorry

end OMA.S_oeis_a144686
