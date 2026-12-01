import ResidualTripleParents

namespace Erdos23Triple20
open Finset SimpleGraph
open scoped Classical

/-- At 19 edges, a degree-two vertex with both neighbors of degree at least
three exposes one of the same 392 cores, provided the residual has minimum
degree at least two. The labels of its independent pair are retained. -/
theorem nineteen_pair_parent {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (tri : K.CliqueFree 3) (edges : K.edgeFinset.card = 19)
    (low : ∀ w, 2 ≤ K.degree w) (z : W) (dz : K.degree z = 2)
    (neighbors : ∀ w, K.Adj z w → 3 ≤ K.degree w) :
    ∃ (t : Fin 392) (f : Fin 10 ≃ ↥(({z} : Set W)ᶜ : Set W)) (a b : Fin 10),
      a < b ∧ parentAdj t a b = false ∧
      (∀ i j, parentAdj t i j = true ↔ K.Adj (f i).val (f j).val) ∧
      ∀ i, K.Adj z (f i).val ↔ i = a ∨ i = b := by
  classical
  let S := ({z} : Set W)ᶜ
  let H := K.induce S
  have orderH : Fintype.card S = 10 := by
    dsimp only [S]
    rw [Fintype.card_compl_set,sz,Fintype.card_unique]
  have triH : H.CliqueFree 3 := by
    intro t h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      (show K.Adj a.val b.val ∧ K.Adj a.val c.val ∧ K.Adj b.val c.val from ⟨ab,ac,bc⟩))
  have mass : H.edgeFinset.card = K.edgeFinset.card - K.degree z :=
    (K.card_edgeFinset_induce_compl_singleton z).trans (K.card_edgeFinset_deleteIncidenceSet z)
  have coreMass : H.edgeFinset.card = 17 := by rw [mass,edges,dz]
  have coreLow (x : S) : 2 ≤ H.degree x := by
    have ne : (H.neighborFinset x).map (Function.Embedding.subtype (· ∈ S)) =
        (K.neighborFinset x.val).erase z := by
      rw [K.map_neighborFinset_induce]
      ext y
      simp [S,and_comm]
    have eq := congrArg Finset.card ne
    rw [card_map,H.card_neighborFinset_eq_degree] at eq
    by_cases adj : K.Adj x.val z
    · rw [card_erase_of_mem ((K.mem_neighborFinset _ _).mpr adj),K.card_neighborFinset_eq_degree] at eq
      have deg := neighbors x.val adj.symm
      omega
    · rw [erase_eq_of_notMem (by simpa using adj),K.card_neighborFinset_eq_degree] at eq
      exact eq ▸ low x.val
  obtain ⟨t,f,model⟩ := classify_core H orderH triH coreMass coreLow
  let A := univ.filter fun i : Fin 10 => K.Adj z (f i).val
  let emb := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have cover : A.map emb = K.neighborFinset z := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      exact (K.mem_neighborFinset z _).mpr (mem_filter.mp hi).2
    · intro hw
      have zw := (K.mem_neighborFinset z w).mp hw
      have ws : w ∈ S := by simpa [S] using zw.ne.symm
      obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
      have same := congrArg Subtype.val eq
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,same ▸ zw⟩,same⟩
  have size : A.card = 2 := by simpa [dz] using congrArg Finset.card cover
  have ordered : ∃ a b : Fin 10, a < b ∧ A = {a,b} := by
    obtain ⟨x,y,xy,pair⟩ := Finset.card_eq_two.mp size
    rcases lt_or_gt_of_ne xy with less | greater
    · exact ⟨x,y,less,pair⟩
    · exact ⟨y,x,greater,by rw [pair,Finset.pair_comm]⟩
  obtain ⟨a,b,lt,ab⟩ := ordered
  have near (i : Fin 10) : K.Adj z (f i).val ↔ i=a ∨ i=b := by
    have eq : i ∈ A ↔ i ∈ ({a,b} : Finset _) := ab ▸ Iff.rfl
    simpa [A] using eq
  have ind : parentAdj t a b = false := by
    cases h : parentAdj t a b
    · rfl
    · exact False.elim (tri _ (is3Clique_triple_iff.mpr
        ⟨(near a).mpr (Or.inl rfl),(near b).mpr (Or.inr rfl),(model a b).mp h⟩))
  exact ⟨t,f,a,b,lt,ind,model,near⟩

#print axioms nineteen_pair_parent
end Erdos23Triple20
