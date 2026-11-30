import Mathlib

/-!
# Ordered rectangles in finite families of vertices

In the finite-condition coloring argument for Erdős 597, two incompatible
conditions have an edge between two specified coordinates of their disjoint
petals. The coordinate pair is a finite color. A monochromatic rectangle of
order type omega followed by omega gives an injective blue biclique, even
when the witnessing coordinates happen to be the same coordinate.

The rectangle principle used below is an explicit hypothesis. The statement
does not assume a forcing axiom or decide the ordinal graph partition target.
-/

namespace Erdos597OrderedConflicts
open SimpleGraph

/-- The indices in the first block all precede those in the second block. -/
def OrderedRectangles (I C : Type*) [LT I] : Prop :=
  ∀ color : I → I → C, ∃ a b : ℕ → I,
    Function.Injective a ∧ Function.Injective b ∧
      ∀ i j, a i < b j ∧ color (a i) (b j) = color (a 0) (b 0)

/-- For the conclusion the two sequences need only be injective and ordered
across the cut. Coordinates across all tuples are indexed by disjoint rows. -/
theorem biclique_of_conflicts {I V : Type*} [Preorder I] (G : SimpleGraph V) {k : ℕ}
    (blocks : OrderedRectangles I (Fin k × Fin k)) (hk : 0 < k)
    (v : I → Fin k → V) (rows : ∀ {a b i j}, v a i = v b j → a = b)
    (conflict : ∀ a b : I, a < b → ∃ i j, G.Adj (v a i) (v b j)) :
    ∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → G.Adj (f a) (f b) := by
  classical
  let d : Fin k := ⟨0,hk⟩
  let color (a b : I) : Fin k × Fin k :=
    if h : a < b then ((conflict a b h).choose,(conflict a b h).choose_spec.choose) else (d,d)
  have hit (a b : I) (h : a < b) :
      G.Adj (v a (color a b).1) (v b (color a b).2) := by
    simpa only [color,dif_pos h] using (conflict a b h).choose_spec.choose_spec
  obtain ⟨a,b,ha,hb,hab⟩ := blocks color
  let ij := color (a 0) (b 0)
  let left (i : ℕ) := v (a i) ij.1
  let right (j : ℕ) := v (b j) ij.2
  have adj (i j : ℕ) : G.Adj (left i) (right j) := by
    have h := hit (a i) (b j) (hab i j).1
    rw [(hab i j).2] at h
    exact h
  refine ⟨Sum.elim left right,?_,?_⟩
  · intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (ha (rows h))
      | inr j => exact ((adj i j).ne h).elim
    | inr i =>
      cases y with
      | inl j => exact ((adj j i).ne h.symm).elim
      | inr j => exact congrArg Sum.inr (hb (rows h))
  · rintro (i|i) (j|j) h
    · simp [completeBipartiteGraph] at h
    · exact adj i j
    · exact (adj j i).symm
    · simp [completeBipartiteGraph] at h

/-- A collection of vertex/color assignments is a partial proper coloring
when it is single-valued and adjacent vertices receive distinct colors. -/
def Valid {V : Type*} (G : SimpleGraph V) (A : Set (V × ℕ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, (p.1 = q.1 → p.2 = q.2) ∧ (G.Adj p.1 q.1 → p.2 ≠ q.2)

private theorem union_valid {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (R : Set (V × ℕ)) (u v : Fin k → V × ℕ)
    (hu : Valid G (R ∪ Set.range u)) (hv : Valid G (R ∪ Set.range v))
    (rows : ∀ i j, (u i).1 ≠ (v j).1) (cross : ∀ i j, ¬G.Adj (u i).1 (v j).1) :
    Valid G ((R ∪ Set.range u) ∪ (R ∪ Set.range v)) := by
  have pair (i j : Fin k) :
      ((u i).1 = (v j).1 → (u i).2 = (v j).2) ∧
      (G.Adj (u i).1 (v j).1 → (u i).2 ≠ (v j).2) :=
    ⟨fun h => (rows i j h).elim,fun h => (cross i j h).elim⟩
  intro p hp q hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hu p hp q hq
  · rcases hp with hp | ⟨i,rfl⟩
    · exact hv p (.inl hp) q hq
    rcases hq with hq | ⟨j,rfl⟩
    · exact hu _ (.inr ⟨i,rfl⟩) q (.inl hq)
    exact pair i j
  · rcases hp with hp | ⟨j,rfl⟩
    · exact hu p (.inl hp) q hq
    rcases hq with hq | ⟨i,rfl⟩
    · exact hv _ (.inr ⟨j,rfl⟩) q (.inl hq)
    exact ⟨fun h => ((pair i j).1 h.symm).symm,fun h => ((pair i j).2 h.symm).symm⟩
  · exact hv p hp q hq

/-- After passing to a delta-system with a common root of assignments and
disjoint petals of fixed positive size, the absence of a blue countable
biclique gives two conditions whose union is already a proper coloring. -/
theorem compatible_petals {I V : Type*} [Preorder I] (G : SimpleGraph V) {k : ℕ}
    (blocks : OrderedRectangles I (Fin k × Fin k)) (hk : 0 < k)
    (R : Set (V × ℕ)) (p : I → Fin k → V × ℕ)
    (rows : ∀ {a b i j}, (p a i).1 = (p b j).1 → a = b)
    (proper : ∀ a, Valid G (R ∪ Set.range (p a)))
    (free : ¬∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → G.Adj (f a) (f b)) :
    ∃ a b : I, a < b ∧ Valid G ((R ∪ Set.range (p a)) ∪ (R ∪ Set.range (p b))) := by
  by_contra! bad
  apply free
  apply biclique_of_conflicts G blocks hk (fun a i => (p a i).1) rows
  intro a b hab
  by_contra! cross
  exact bad a b hab (union_valid G R (p a) (p b) (proper a) (proper b)
    (fun _ _ h => hab.ne (rows h)) cross)

#print axioms biclique_of_conflicts
#print axioms compatible_petals
end Erdos597OrderedConflicts
