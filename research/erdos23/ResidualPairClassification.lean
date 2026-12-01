import ResidualPairData

/-! Label the two neighbors of a degree-two vertex in increasing order.
The remaining ten vertices form a classified core. -/
namespace Erdos23DegreeTwo
open Finset SimpleGraph Erdos23Puncture21 Erdos23Residual22 Erdos23Isolated
open scoped Classical

noncomputable local instance (priority := 2000) {W : Type*} (K : SimpleGraph W) :
    DecidableRel K.Adj := fun _ _ => Classical.propDecidable _

@[local simp] private theorem cast_ne_ten (a : Fin 10) : a.castSucc ≠ (10 : Fin 11) := Fin.castSucc_ne_last a
@[local simp] private theorem ten_ne_cast (a : Fin 10) : (10 : Fin 11) ≠ a.castSucc := (cast_ne_ten a).symm

theorem classify_pair {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (tri : K.CliqueFree 3)
    (lo : 20 ≤ K.edgeFinset.card) (hi : K.edgeFinset.card ≤ 24) (z : W) (dz : K.degree z = 2) :
    ∃ (t : Fin 418) (a b : Fin 10) (e : Fin 11 ≃ W),
      a < b ∧ parentAdj (parentIndex t) a b = false ∧
      ∀ i j, pairAdj t a b i j = true ↔ K.Adj (e i) (e j) := by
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
  have lower : 18 ≤ H.edgeFinset.card := by rw [mass,dz]; omega
  have upper : H.edgeFinset.card ≤ 22 := by rw [mass,dz]; omega
  obtain ⟨t,f,model⟩ := parent_classification H orderH triH lower upper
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
  have ind : parentAdj (parentIndex t) a b = false := by
    cases h : parentAdj (parentIndex t) a b
    · rfl
    · exact False.elim (tri _ (is3Clique_triple_iff.mpr
        ⟨(near a).mpr (Or.inl rfl),(near b).mpr (Or.inr rfl),(model a b).mp h⟩))
  let lab : Fin (10+1) → W := Fin.lastCases z (fun i => (f i).val)
  have onto : Function.Surjective lab := by
    intro w
    by_cases zw : w=z
    · exact ⟨Fin.last 10,by simpa only [lab,Fin.lastCases_last] using zw.symm⟩
    · have ws : w ∈ S := by simpa [S] using zw
      obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
      exact ⟨i.castSucc,by simpa [lab] using congrArg Subtype.val eq⟩
  let e := Equiv.ofBijective lab ((Fintype.bijective_iff_surjective_and_card lab).mpr ⟨onto,by simp [sz]⟩)
  refine ⟨t,a,b,e,lt,ind,fun i j => ?_⟩
  change pairAdj t a b i j = true ↔ K.Adj (lab i) (lab j)
  rcases Fin.eq_castSucc_or_eq_last i with ⟨x,rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨y,rfl⟩ | rfl
  · simpa [pairAdj,isoAdj,newAdj,lab,parentAdj] using
      (show parentAdj (parentIndex t) x y = true ↔ K.Adj (f x).val (f y).val from model x y)
  · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
    simpa [pairAdj,isoAdj,newAdj,K.adj_comm] using (near x).symm
  · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
    simpa [pairAdj,isoAdj,newAdj] using (near y).symm
  · simp [pairAdj,isoAdj,newAdj,lab]

#print axioms classify_pair
end Erdos23DegreeTwo
