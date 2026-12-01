import Residual19LeafParents
import Residual19LeafCuts
import Residual19AdjacentCore

namespace Erdos23Leaf19
open Finset SimpleGraph Erdos23Triple20 Erdos23Residual22
open scoped Classical

@[local simp] private theorem cast_ne_ten (a : Fin 10) : a.castSucc ≠ (10 : Fin 11) := Fin.castSucc_ne_last a
@[local simp] private theorem ten_ne_cast (a : Fin 10) : (10 : Fin 11) ≠ a.castSucc := (cast_ne_ten a).symm

/-- Restoring a punctured degree-two vertex with a degree-two neighbor
gives one of the admissible two-spoke models, with both labels preserved. -/
theorem adjacent_model {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (tri : K.CliqueFree 3) (mass : K.edgeFinset.card = 19)
    (low : ∀ w, 2 ≤ K.degree w) (z : W) (dz : K.degree z = 2)
    (neighbor : ∃ w, K.Adj z w ∧ K.degree w = 2) :
    ∃ (t : Fin 116) (y : Fin 10) (e : Fin 11 ≃ W), allowed t y ∧
      ∀ i j, pair t y i j = true ↔ K.Adj (e i) (e j) := by
  classical
  let S := ({z} : Set W)ᶜ
  let H := K.induce S
  obtain ⟨ten,edges,degrees⟩ := Erdos23Pair19.forced_leaf K sz mass low z dz
  have leaf : ∃ w, H.degree w = 1 := by
    obtain ⟨w,zw,dw⟩ := neighbor
    let x : S := ⟨w,by simpa [S] using zw.ne.symm⟩
    exact ⟨x,(degrees x).2.mpr ⟨dw,zw⟩⟩
  have triangle : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
    exact tri _ (is3Clique_triple_iff.mpr
      (show K.Adj a.val b.val ∧ K.Adj a.val c.val ∧ K.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨t,f,model⟩ := classify_leaf_core H ten triangle edges (fun x => (degrees x).1) leaf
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
  have sums (i : Fin 10) : (∑ j, (coreAdj t i j).toNat) = H.degree (f i) :=
    model_degree H f _ model i
  have markedEdge (i : Fin 10) (one : (∑ j, (coreAdj t i j).toNat) = 1) : i ∈ A := by
    have degreeOne : H.degree (f i) = 1 := (sums i).symm.trans one
    exact mem_filter.mpr ⟨mem_univ _,((degrees (f i)).2.mp degreeOne).2⟩
  have anchor : root t ∈ A := markedEdge _ (leaf_flags t).1
  obtain ⟨a,b,ne,ab⟩ := Finset.card_eq_two.mp size
  have xy : ∃ y, root t ≠ y ∧ A = {root t,y} := by
    rw [ab] at anchor
    rcases (by simpa using anchor : root t = a ∨ root t = b) with h | h
    · exact ⟨b,h ▸ ne,h ▸ ab⟩
    · refine ⟨a,h ▸ ne.symm,?_⟩
      rw [h,ab,Finset.pair_comm]
  obtain ⟨y,ne,seteq⟩ := xy
  have near (i : Fin 10) : K.Adj z (f i).val ↔ i=root t ∨ i=y := by
    have eq : i ∈ A ↔ i ∈ ({root t,y} : Finset _) := seteq ▸ Iff.rfl
    simpa [A] using eq
  have ind : coreAdj t (root t) y = false := by
    cases h : coreAdj t (root t) y
    · rfl
    · exact False.elim (tri _ (is3Clique_triple_iff.mpr
        ⟨(near _).mpr (Or.inl rfl),(near _).mpr (Or.inr rfl),(model _ _).mp h⟩))
  have permitted : allowed t y := by
    refine ⟨ne,ind,fun i markedI => ?_⟩
    have member := markedEdge i ((leaf_flags t).2 i markedI)
    simpa [seteq] using member
  let lab : Fin (10+1) → W := Fin.lastCases z (fun i => (f i).val)
  have onto : Function.Surjective lab := by
    intro w
    by_cases zw : w=z
    · exact ⟨Fin.last 10,by simpa only [lab,Fin.lastCases_last] using zw.symm⟩
    · have ws : w ∈ S := by simpa [S] using zw
      obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
      exact ⟨i.castSucc,by simpa [lab] using congrArg Subtype.val eq⟩
  let e := Equiv.ofBijective lab ((Fintype.bijective_iff_surjective_and_card lab).mpr ⟨onto,by simp [sz]⟩)
  refine ⟨t,y,e,permitted,fun i j => ?_⟩
  change pair t y i j = true ↔ K.Adj (lab i) (lab j)
  rcases Fin.eq_castSucc_or_eq_last i with ⟨x,rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨y,rfl⟩ | rfl
  · simpa [pair,Erdos23Pair19.addSpoke,base,newAdj,lab,coreAdj] using
      (show coreAdj t x y = true ↔ K.Adj (f x).val (f y).val from model x y)
  · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
    simpa [pair,Erdos23Pair19.addSpoke,base,newAdj,K.adj_comm] using (near x).symm
  · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
    simpa [pair,Erdos23Pair19.addSpoke,base,newAdj] using (near y).symm
  · simp [pair,Erdos23Pair19.addSpoke,base,newAdj,lab]

#print axioms adjacent_model
end Erdos23Leaf19
