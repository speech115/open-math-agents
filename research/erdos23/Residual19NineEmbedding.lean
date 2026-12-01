import Residual19NineIndependent
import Residual19LeafParents
import ResidualTripleParents

namespace Erdos23Leaf19
open Finset SimpleGraph
open scoped Classical

abbrev Parent17 := Sum (Fin 392) (Fin 116)
def parent17Adj (t : Parent17) : Fin 10 → Fin 10 → Bool :=
  t.elim Erdos23Triple20.parentAdj coreAdj

private theorem classify_positive {V : Type*} [Fintype V] (G : SimpleGraph V)
    (order : Fintype.card V = 10) (tri : G.CliqueFree 3) (mass : G.edgeFinset.card = 17)
    (positive : ∀ x, 1 ≤ G.degree x) :
    ∃ (t : Parent17) (e : Fin 10 ≃ V), ∀ i j, parent17Adj t i j = true ↔ G.Adj (e i) (e j) := by
  classical
  by_cases leaf : ∃ v, G.degree v = 1
  · obtain ⟨t,e,h⟩ := classify_leaf_core G order tri mass positive leaf
    exact ⟨Sum.inr t,e,h⟩
  · have low (v : V) : 2 ≤ G.degree v := by
      have ne : G.degree v ≠ 1 := fun eq => leaf ⟨v,eq⟩
      have := positive v
      omega
    obtain ⟨t,e,h⟩ := Erdos23Triple20.classify_core G order tri mass low
    exact ⟨Sum.inl t,e,h⟩

variable {V : Type*} [Fintype V]
private def adjoin (G : SimpleGraph V) (A : Finset V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => y ∈ A
    | some x, none => x ∈ A
    | some x, some y => G.Adj x y
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact h | exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by intro x; cases x with | none => exact id | some x => exact fun h => h.ne rfl⟩


/-- Every nine-vertex triangle-free core with 13 or 14 edges and no isolates
embeds as an induced subgraph of a classified ten-vertex 17-edge core. -/
theorem embed_nine (G : SimpleGraph V) (order : Fintype.card V = 9) (tri : G.CliqueFree 3)
    (lo : 13 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 14) (positive : ∀ x, 1 ≤ G.degree x) :
    ∃ (t : Parent17) (f : V ↪ Fin 10), ∀ i j, parent17Adj t (f i) (f j) = true ↔ G.Adj i j := by
  classical
  obtain ⟨B,four,indB⟩ := independent_four G tri order
  obtain ⟨A,sub,nA⟩ := exists_subset_card_eq (show 17-G.edgeFinset.card ≤ B.card by omega)
  have ind {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ G.Adj x y := indB x (sub hx) y (sub hy)
  let K := adjoin G A
  have ht : K.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    cases a <;> cases b <;> cases c <;> simp_all only [K,adjoin]
    all_goals first
      | exact ind ab ac bc
      | exact ind ab bc ac
      | exact ind ac bc ab
      | exact tri _ (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  have neighbors : K.neighborFinset none = A.map Function.Embedding.some := by
    ext x
    rw [K.mem_neighborFinset]
    cases x <;> simp [K,adjoin]
  have degree : K.degree none = A.card := by simpa using congrArg Finset.card neighbors
  let S : Set (Option V) := {none}ᶜ
  let embed (x : V) : S := ⟨some x,by simp [S]⟩
  have onto : Function.Surjective embed := by
    rintro ⟨_ | x,h⟩
    · exact (h rfl).elim
    · exact ⟨x,rfl⟩
  let e := Equiv.ofBijective embed ⟨fun _ _ h => Option.some.inj (congrArg Subtype.val h),onto⟩
  let iso : G ≃g K.induce S := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have m := iso.card_edgeFinset_eq.trans
    ((K.card_edgeFinset_induce_compl_singleton none).trans (K.card_edgeFinset_deleteIncidenceSet none))
  have enough := K.degree_le_card_edgeFinset (v := none)
  have count : K.edgeFinset.card = 17 := by omega
  have nonzero : ∀ w, 1 ≤ K.degree w := by
    rintro (_ | x)
    · rw [degree,nA]
      omega
    · have p := positive x
      have nonempty : (G.neighborFinset x).Nonempty := card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
      obtain ⟨y,hy⟩ := nonempty
      have e : K.Adj (some x) (some y) := (G.mem_neighborFinset _ _).mp hy
      have pos : 0 < (K.neighborFinset (some x)).card :=
        card_pos.mpr ⟨some y,(K.mem_neighborFinset _ _).mpr e⟩
      rw [K.card_neighborFinset_eq_degree] at pos
      omega
  obtain ⟨t,g,model⟩ := classify_positive K (by simp [order]) ht count nonzero
  refine ⟨t,Function.Embedding.some.trans g.symm.toEmbedding,fun i j => ?_⟩
  simpa using (model (g.symm (some i)) (g.symm (some j))).trans (by simp [K,adjoin])

#print axioms embed_nine
end Erdos23Leaf19
