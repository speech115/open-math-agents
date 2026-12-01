import Residual18LeafParents
import Residual19MinClassification

namespace Erdos23Leaf18
open Finset SimpleGraph Erdos23Residual22
open scoped Classical

abbrev SeedParent := Sum (Fin 517) (Fin 659)
def seedAdj (p : SeedParent) : Fin 10 → Fin 10 → Bool :=
  p.elim coreAdj (fun t i j => bitAdj (Erdos23Min19.tenBits t) i j)

variable {V : Type*} [Fintype V]
private def adjoin (G : SimpleGraph V) (A : Finset V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => y ∈ A
    | some x, none => x ∈ A
    | some x, some y => G.Adj x y
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact h | exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by intro x; cases x with | none => exact id | some x => exact fun h => h.ne rfl⟩


/-- Nine-vertex cores in the 18-edge reduction embed in a 17-edge
classified graph, or at 12 edges in a 16-edge graph of minimum degree two. -/
theorem seed_embedding (G : SimpleGraph V) (order : Fintype.card V = 9) (tri : G.CliqueFree 3)
    (cases : (G.edgeFinset.card = 12 ∧ ∀ x, 2 ≤ G.degree x) ∨
      (13 ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ 15)) :
    ∃ (t : SeedParent) (f : V ↪ Fin 10), ∀ i j, seedAdj t (f i) (f j) = true ↔ G.Adj i j := by
  classical
  obtain ⟨B,four,indB⟩ := Erdos23Leaf19.independent_four G tri order
  let target := if G.edgeFinset.card = 12 then 16 else 17
  have diff : target-G.edgeFinset.card ≤ B.card := by
    rcases cases with ⟨h,_⟩ | ⟨lo,hi⟩
    · simp [target,h,four]
    · simp only [target,if_neg (show G.edgeFinset.card ≠ 12 by omega)]
      omega
  obtain ⟨A,sub,nA⟩ := exists_subset_card_eq diff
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
  have base : G.edgeFinset.card ≤ target := by
    rcases cases with ⟨h,_⟩ | ⟨lo,hi⟩
    · simp [target,h]
    · simp only [target,if_neg (show G.edgeFinset.card ≠ 12 by omega)]
      omega
  have count : K.edgeFinset.card = target := by omega
  have lex : ∃ t : SeedParent, ∃ g : Fin 10 ≃ Option V, ∀ i j, seedAdj t i j = true ↔ K.Adj (g i) (g j) := by
    rcases cases with ⟨h,minimum⟩ | ⟨lo,hi⟩
    · have lower : ∀ w, 2 ≤ K.degree w := by
        rintro (_ | x)
        · rw [degree,nA]
          simp [target,h]
        · have sub : (G.neighborFinset x).map Function.Embedding.some ⊆ K.neighborFinset (some x) := by
            intro w hw
            obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
            exact (K.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy)
          have le := Finset.card_le_card sub
          rw [card_map,G.card_neighborFinset_eq_degree,K.card_neighborFinset_eq_degree] at le
          exact (minimum x).trans le
      have m16 : K.edgeFinset.card = 16 := count.trans (by simp [target,h])
      obtain ⟨t,g,ok⟩ := Erdos23Min19.classify_ten K (by simp [order]) ht m16 lower
      exact ⟨Sum.inr t,g,ok⟩
    · have m17 : K.edgeFinset.card = 17 := count.trans (by simp [target,show G.edgeFinset.card ≠ 12 by omega])
      obtain ⟨t,g,ok⟩ := classify_core K (by simp [order]) ht m17
      exact ⟨Sum.inl t,g,ok⟩
  obtain ⟨t,g,model⟩ := lex
  refine ⟨t,Function.Embedding.some.trans g.symm.toEmbedding,fun i j => ?_⟩
  simpa using (model (g.symm (some i)) (g.symm (some j))).trans (by simp [K,adjoin])

#print axioms seed_embedding
end Erdos23Leaf18
