import ThreeCommonRead22

open Finset SimpleGraph
namespace Erdos23AdjacentNine.ThreeCommonBound22
open TwoFivesEdgeCode22 (Pair ordered fixed free)
open ThreeCommonCore22 (V inner star)
open ThreeCommonTable22 (subset wing basis)

/-- For three common neighbours the exterior contributes at most eleven types. -/
theorem bound (K : SimpleGraph V) [DecidableRel K.Adj] {R : Finset Pair}
    (sub : R⊆free 3) (size : R.card=12) (code : ordered K=fixed 3∪R)
    (degrees : ∀ i : V,i.val<9 → K.degree i≤4)
    (tri : ∀ i j k,K.Adj i j → K.Adj i k → ¬K.Adj j k) :
    (univ.image (fun i => K.neighborFinset i)).card+(TwoFivesTypeCount22.fives K).card≤11 := by
  classical
  obtain ⟨eq,_,_⟩ := ThreeCommonCore22.tight K sub size code degrees
  obtain ⟨S,T,nodouble⟩ := ThreeCommonCore22.wings K sub size code degrees tri
  obtain ⟨s,_,hs⟩ := mem_image.mp (ThreeCommonTable22.all_wings S)
  obtain ⟨t,_,ht⟩ := mem_image.mp (ThreeCommonTable22.all_wings T)
  have rows : ordered K=(basis∪star (subset (wing s)) 7)∪star (subset (wing t)) 8 := by
    rw [hs,ht,code,eq,←ThreeCommonTable22.basis_eq]
    simp only [union_assoc]
  have compat := ThreeCommonTable22.no_double s t (by simpa only [hs,ht] using nodouble)
  exact (ThreeCommonRead22.compare K s t rows).trans (ThreeCommonTable22.eleven s t compat)

/-- The finite bound contradicts the twelve types required of a counterexample. -/
theorem exclude {W : Type*} [Fintype W] (G : SimpleGraph W) (e : Fin 22 ≃ W)
    (model : TwoFivesModel22.Model G e 3) : False := by
  classical
  obtain ⟨R,⟨sub,size,code⟩,_⟩ := model.code
  have upper := bound (TwoFivesPullback22.graph G e) sub size code (fun i hi => (model.degrees i hi).2) model.triangle
  exact (by decide : ¬12≤11) (model.typeFloor.trans upper)

#print axioms bound
#print axioms exclude
end Erdos23AdjacentNine.ThreeCommonBound22
