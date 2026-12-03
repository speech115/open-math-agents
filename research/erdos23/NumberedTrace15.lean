import ActualTraceBag15
import Mathlib.Algebra.BigOperators.Fin
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.NumberedTrace15
open SixTraceLabels15
open PentagonTraceCodes15 (code decode inverse tally)
open private S from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)

/-- Enumerate the singleton vertices in the order of a supplied list of
trace codes. An occurrence keeps its own position even when codes coincide. -/
theorem realize {n : ℕ} (b : Label) (t : Fin n → ℕ)
    (bag : (List.ofFn t : Multiset ℕ)=ActualTraceBag15.bag G M b) :
    ∃ e : Fin n ≃ ↥(S G),∀ i,code b (trace G M (e i).val)=t i := by
  classical
  let f (x : ↥(S G)) := code b (trace G M x.val)
  have counts (z : ℕ) : Fintype.card {i // t i=z}=Fintype.card {x // f x=z} := by
    let one (a : ℕ) := if a=z then 1 else 0
    have h := ActualTraceBag15.tally_eq G M b (List.ofFn t) bag one
    rw [tally,List.map_ofFn,List.sum_ofFn] at h
    rw [← Finset.sum_coe_sort (S G)] at h
    simpa only [Function.comp_apply,one,Finset.sum_boole,Nat.cast_id,Fintype.card_subtype,f] using h
  let fibres (z : ℕ) := Fintype.equivOfCardEq (counts z)
  refine ⟨Equiv.ofFiberEquiv fibres,fun i => ?_⟩
  exact (fibres (t i) ⟨i,rfl⟩).property

def entry (L : List ℕ) (i : Fin 9) : ℕ := L[i.val]?.getD 0

theorem realize_nine (b : Label) (L : List ℕ) (nine : (S G).card=9)
    (bag : (L : Multiset ℕ)=ActualTraceBag15.bag G M b) :
    ∃ e : Fin 9 ≃ ↥(S G),∀ i,trace G M (e i).val=decode b (entry L i) := by
  have len : L.length=9 := by
    have h := congrArg Multiset.card bag
    simpa only [Multiset.coe_card,ActualTraceBag15.bag,Multiset.card_map,←Finset.card_def,nine] using h
  have same (n : ℕ) (length : L.length=n) :
      (List.ofFn fun i : Fin n => L[i.val]?.getD 0)=L := by
    subst n
    calc
      _ = List.ofFn L.get := congrArg List.ofFn (funext fun i => by simp)
      _ = L := List.ofFn_get L
  have listed : List.ofFn (entry L)=L := same 9 len
  obtain ⟨e,h⟩ := realize G M b (entry L) (by rw [listed]; exact bag)
  exact ⟨e,fun i => (inverse b _).symm.trans (congrArg (decode b) (h i))⟩

#print axioms realize_nine
end Erdos23AdjacentNine.NumberedTrace15
