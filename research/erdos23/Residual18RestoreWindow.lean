import Residual19MinRestore

namespace Erdos23Restore18
open Finset SimpleGraph Erdos23Min19 Erdos23Triple20 Erdos23Residual22
open scoped Classical

/-- Only source graphs with an admissible degree sum can arise by deleting
a vertex whose degree belongs to the specified closed interval. -/
def checkWindow (C : Step) (lo hi t : Nat) : Bool :=
  let total := ∑ i : Fin C.n, degreeAt C.n (C.parent t) i
  if total + 2*lo ≤ 2*C.target ∧ 2*C.target ≤ total + 2*hi then stepOK C t else true

theorem restore_in_window (C : Step) (lo hi : Nat) {W : Type*} [Fintype W] (K : SimpleGraph W)
    (order : Fintype.card W = C.n+1) (tri : K.CliqueFree 3) (mass : K.edgeFinset.card = C.target)
    (z : W) (least : ∀ x, K.degree z ≤ K.degree x) (lower : lo ≤ K.degree z) (upper : K.degree z ≤ hi)
    (t : Fin C.parentCount) (f : Fin C.n ≃ ↥(({z} : Set W)ᶜ : Set W))
    (model : ∀ i j : Fin C.n, bitAdj (C.parent t) i j = true ↔ K.Adj (f i).val (f j).val)
    (checked : checkWindow C lo hi t = true) :
    ∃ (k : Fin C.childCount) (e : Fin (C.n+1) ≃ W), ∀ i j : Fin (C.n+1),
      bitAdj (C.child k) i j = true ↔ K.Adj (e i) (e j) := by
  classical
  let H := K.induce ({z} : Set W)ᶜ
  have rows (i : Fin C.n) : degreeAt C.n (C.parent t) i = H.degree (f i) := model_degree H f _ model i
  have total : (∑ i : Fin C.n, degreeAt C.n (C.parent t) i) = 2*H.edgeFinset.card := by
    simp_rw [rows]
    rw [f.sum_comp (fun x => H.degree x),H.sum_degrees_eq_twice_card_edges]
  have smaller : H.edgeFinset.card = K.edgeFinset.card - K.degree z :=
    (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
  have enough := K.degree_le_card_edgeFinset (v := z)
  have guard : (∑ i : Fin C.n, degreeAt C.n (C.parent t) i) + 2*lo ≤ 2*C.target ∧
      2*C.target ≤ (∑ i : Fin C.n, degreeAt C.n (C.parent t) i) + 2*hi := by omega
  have ok : stepOK C t = true := by simpa only [checkWindow,if_pos guard] using checked
  exact restore_minimum C K order tri mass z least t f model ok

#print axioms restore_in_window
end Erdos23Restore18
