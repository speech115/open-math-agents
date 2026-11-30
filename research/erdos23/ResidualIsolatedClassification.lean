import ResidualIsolatedData

namespace Erdos23Isolated
open Finset SimpleGraph Erdos23Puncture21 Erdos23Residual22
open scoped Classical

noncomputable local instance (priority := 2000) {W : Type*} (K : SimpleGraph W) :
    DecidableRel K.Adj := fun _ _ => Classical.propDecidable _

/-- Removing an isolated vertex preserves the edge count, so the ten-vertex
core belongs to the classified 18-to-22-edge family. -/
theorem classify_isolated {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (tri : K.CliqueFree 3)
    (lo : 18 ≤ K.edgeFinset.card) (hi : K.edgeFinset.card ≤ 22) (z : W) (dz : K.degree z = 0) :
    ∃ (t : Fin 418) (e : Fin 11 ≃ W), ∀ i j, isoAdj t i j = true ↔ K.Adj (e i) (e j) := by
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
  have lower : 18 ≤ H.edgeFinset.card := by rw [mass,dz,Nat.sub_zero]; exact lo
  have upper : H.edgeFinset.card ≤ 22 := by rw [mass,dz,Nat.sub_zero]; exact hi
  obtain ⟨t,f,model⟩ := parent_classification H orderH triH lower upper
  have empty : K.neighborFinset z = ∅ := Finset.card_eq_zero.mp (by simpa using dz)
  have no (w : W) : ¬ K.Adj z w := by
    intro h
    have mem := (K.mem_neighborFinset z w).mpr h
    simp [empty] at mem
  let lab : Fin (10+1) → W := Fin.lastCases z (fun i => (f i).val)
  have onto : Function.Surjective lab := by
    intro w
    by_cases zw : w=z
    · exact ⟨Fin.last 10,by simpa only [lab,Fin.lastCases_last] using zw.symm⟩
    · have ws : w ∈ S := by simpa [S] using zw
      obtain ⟨i,eq⟩ := f.surjective ⟨w,ws⟩
      exact ⟨i.castSucc,by simpa [lab] using congrArg Subtype.val eq⟩
  let e := Equiv.ofBijective lab ((Fintype.bijective_iff_surjective_and_card lab).mpr ⟨onto,by simp [sz]⟩)
  refine ⟨t,e,fun i j => ?_⟩
  change isoAdj t i j = true ↔ K.Adj (lab i) (lab j)
  rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨b,rfl⟩ | rfl
  · simpa [isoAdj,newAdj,lab,parentAdj] using (show parentAdj (parentIndex t) a b = true ↔ K.Adj (f a).val (f b).val from model a b)
  · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
    simp [isoAdj,newAdj,show ¬ K.Adj (f a).val z from fun h => no _ h.symm]
  · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
    simp [isoAdj,newAdj,no]
  · simp [isoAdj,newAdj,lab]

#print axioms classify_isolated
end Erdos23Isolated
