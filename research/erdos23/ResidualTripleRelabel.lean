import ResidualTripleModels

namespace Erdos23Triple20
open Erdos23Puncture21

def permVertex (r i : Nat) := (r >>> (4*i)) % 16

/-- Test the lower triangle and certify that each target vertex is distinct. -/
def relabelOK (n : Nat) (A B : Nat → Nat → Bool) (r : Nat) : Bool :=
  run (fun i => decide (permVertex r i < n) && run (fun j =>
    decide (permVertex r i ≠ permVertex r j ∧ A i j = B (permVertex r i) (permVertex r j))) i) n

theorem relabel_sound (n : Nat) (A B : Nat → Nat → Bool) (r : Nat)
    (asymm : ∀ i j, A i j = A j i) (bsymm : ∀ i j, B i j = B j i)
    (aloop : ∀ i : Fin n, A i i = false) (bloop : ∀ i : Fin n, B i i = false)
    (checked : relabelOK n A B r = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i j : Fin n, A i j = B (e i) (e j) := by
  have row (i : Fin n) := Bool.and_eq_true_iff.mp (run_get checked i.isLt)
  let v (i : Fin n) : Fin n := ⟨permVertex r i,of_decide_eq_true (row i).1⟩
  have less (i j : Fin n) (lt : j.val < i.val) :
      permVertex r i ≠ permVertex r j ∧ A i j = B (v i) (v j) :=
    of_decide_eq_true (run_get (row i).2 lt)
  have both (i j : Fin n) : (v i = v j → i = j) ∧ A i j = B (v i) (v j) := by
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · obtain ⟨different,rel⟩ := less j i lt
      exact ⟨fun h => (different (congrArg Fin.val h.symm)).elim,
        (asymm _ _).trans (rel.trans (bsymm _ _))⟩
    · obtain rfl := Fin.ext eq
      exact ⟨fun _ => rfl,(aloop i).trans (bloop (v i)).symm⟩
    · obtain ⟨different,rel⟩ := less i j gt
      exact ⟨fun h => (different (congrArg Fin.val h)).elim,rel⟩
  have inj : Function.Injective v := fun i j h => (both i j).1 h
  exact ⟨Equiv.ofBijective v ⟨inj,Finite.surjective_of_injective inj⟩,fun i j => (both i j).2⟩

open Finset
open scoped Classical

/-- A boolean adjacency model counts the degree of the corresponding graph vertex. -/
theorem model_degree {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    (e : Fin n ≃ V) (A : Fin n → Fin n → Bool)
    (model : ∀ i j, A i j = true ↔ G.Adj (e i) (e j)) (i : Fin n) :
    (∑ j : Fin n, (A i j).toNat) = G.degree (e i) := by
  classical
  have pt (j : Fin n) : (A i j).toNat = if G.Adj (e i) (e j) then 1 else 0 := by
    cases h : A i j
    · simp [show ¬ G.Adj (e i) (e j) by simpa [h] using model i j]
    · simp [(model i j).mp h]
  simp_rw [pt]
  rw [e.sum_comp (fun y => if G.Adj (e i) y then (1:Nat) else 0),sum_boole]
  have ns : (univ.filter fun y => G.Adj (e i) y) = G.neighborFinset (e i) := by ext; simp
  simp only [ns,G.card_neighborFinset_eq_degree,Nat.cast_id]

#print axioms relabel_sound
#print axioms model_degree
end Erdos23Triple20
