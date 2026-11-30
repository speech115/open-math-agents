import ResidualIsolatedBound
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! Delete the single residual edge incident to a leaf. The isolated-vertex
bound applies after deletion. Restoring one edge costs at most two ordered pairs. -/
namespace Erdos23Isolated
open Finset SimpleGraph TriangleFreeNeighborhoodCut
open scoped Classical

noncomputable local instance (priority := 2000) {W : Type*} (K : SimpleGraph W) :
    DecidableRel K.Adj := fun _ _ => Classical.propDecidable _

private theorem restore_loss {V : Type*} [Fintype V] (G : SimpleGraph V)
    (a b : V) (c : V → Bool) : loss G c ≤ loss (G \ edge a b) c + 2 := by
  classical
  let removed (a b i j : V) : ℕ := if i = a then (if j = b then 1 else 0) else 0
  have extra (a b : V) : (∑ i, ∑ j, removed a b i j) = 1 := by
    simp [removed,Finset.sum_ite_irrel]
  have point (i j : V) : (if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤
      (if (G \ edge a b).Adj i j ∧ c i = c j then 1 else 0) + removed a b i j + removed b a i j := by
    by_cases h : G.Adj i j ∧ c i = c j
    · by_cases e : (edge a b).Adj i j
      · obtain ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩ := (edge_adj a b i j).mp e <;> simp [removed,h]
        omega
      · simp [sdiff_adj,h.1,h.2,e]
        omega
    · simp [h]
  have total := sum_le_sum (s := (univ : Finset V))
    (fun i _ => sum_le_sum (s := (univ : Finset V)) (fun j _ => point i j))
  simpa only [sum_add_distrib,extra,loss,Nat.add_assoc] using total

theorem degree_ten_leaf {V : Type*} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    19 ≤ H.edgeFinset.card → H.edgeFinset.card ≤ 23 → (∃ z, H.degree z = 1) →
      ∃ c : V → Bool, loss G c ≤ 34 := by
  classical
  intro R H lo hi leaf
  obtain ⟨z,dz⟩ := leaf
  obtain ⟨w,neighbors⟩ := Finset.card_eq_one.mp (show (H.neighborFinset z).card = 1 by simpa using dz)
  have unique (x : R) : H.Adj z x ↔ x = w := by
    rw [← H.mem_neighborFinset,neighbors,mem_singleton]
  let K := G \ edge z.val w.val
  have smaller : K ≤ G := fun _ _ h => h.1
  have zv : z.val ≠ v := (mem_erase.mp z.property).1
  have wv : w.val ≠ v := (mem_erase.mp w.property).1
  have near : K.neighborFinset v = G.neighborFinset v := by
    ext x
    simp [K,edge_adj,zv.symm,wv.symm]
  have degK : K.degree v = 10 := (show K.degree v = G.degree v by
    simpa only [card_neighborFinset_eq_degree] using congrArg Finset.card near).trans degree
  have residual : K.comap (Subtype.val : R → V) = H.deleteIncidenceSet z := by
    ext i j
    change (G \ edge z.val w.val).Adj i.val j.val ↔ _
    rw [sdiff_adj,edge_adj,deleteIncidenceSet_adj]
    constructor
    · rintro ⟨ij,miss⟩
      have inside : H.Adj i j := ij
      refine ⟨inside,?_,?_⟩
      · rintro rfl
        exact miss ⟨Or.inl ⟨rfl,congrArg Subtype.val ((unique j).mp inside)⟩,ij.ne⟩
      · rintro rfl
        exact miss ⟨Or.inr ⟨congrArg Subtype.val ((unique i).mp inside.symm),rfl⟩,ij.ne⟩
    · rintro ⟨ij,iz,jz⟩
      exact ⟨ij,fun h => h.1.elim (fun e => iz (Subtype.ext e.1)) (fun e => jz (Subtype.ext e.2))⟩
  have m : (H.deleteIncidenceSet z).edgeFinset.card = H.edgeFinset.card - H.degree z := by
    convert! H.card_edgeFinset_deleteIncidenceSet z using 1
    congr 2
    exact Subsingleton.elim _ _
  have zero : (H.deleteIncidenceSet z).degree z = 0 := by
    have empty : (H.deleteIncidenceSet z).neighborFinset z = ∅ := by
      ext j
      simp [deleteIncidenceSet_adj]
    simpa only [card_neighborFinset_eq_degree,card_empty] using congrArg Finset.card empty
  have good := degree_ten_isolated K (CliqueFree.anti smaller tri) order v degK
  dsimp only at good
  rw [near] at good
  let admissible (L : SimpleGraph R) : Prop :=
    18 ≤ L.edgeFinset.card ∧ L.edgeFinset.card ≤ 22 ∧ ∃ x, L.degree x = 0
  have ready : admissible (H.deleteIncidenceSet z) := ⟨by omega,by omega,z,zero⟩
  rw [← residual] at ready
  obtain ⟨lower,upper,iso⟩ := ready
  obtain ⟨c,cost⟩ := good (by convert! lower using 1)
    (by convert! upper using 1) iso
  have step := restore_loss G z.val w.val c
  change loss K c ≤ 32 at cost
  exact ⟨c,step.trans (Nat.add_le_add_right cost 2)⟩

/-- At 19 or 20 residual edges, a failure of the 17-edge bound would
force every residual vertex to have at least two neighbors in the residual. -/
theorem counterexample_min_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    19 ≤ H.edgeFinset.card → H.edgeFinset.card ≤ 20 →
      (¬ ∃ c, loss G c ≤ 34) → ∀ z, 2 ≤ H.degree z := by
  classical
  intro R H lo hi bad z
  by_contra! small
  rcases (show H.degree z = 0 ∨ H.degree z = 1 by omega) with dz | dz
  · obtain ⟨c,cost⟩ := degree_ten_isolated G tri order v degree (by exact le_trans (by decide : 18 ≤ 19) lo)
      (by exact le_trans hi (by decide : 20 ≤ 22)) ⟨z,dz⟩
    exact bad ⟨c,cost.trans (by decide)⟩
  · exact bad (degree_ten_leaf G tri order v degree lo (le_trans hi (by decide : 20 ≤ 23)) ⟨z,dz⟩)

#print axioms degree_ten_leaf
#print axioms counterexample_min_degree
end Erdos23Isolated
