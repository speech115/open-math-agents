import Residual19PairParents
import Residual19SpokeData

namespace Erdos23Pair19
open Finset SimpleGraph Erdos23Triple20 Erdos23Residual22
open scoped Classical

@[local simp] private theorem cast_ne_ten (a : Fin 10) : a.castSucc ≠ (10 : Fin 11) := Fin.castSucc_ne_last a
@[local simp] private theorem ten_ne_cast (a : Fin 10) : (10 : Fin 11) ≠ a.castSucc := (cast_ne_ten a).symm

theorem pair_model {W : Type*} [Fintype W] (K : SimpleGraph W)
    (sz : Fintype.card W = 11) (tri : K.CliqueFree 3) (edges : K.edgeFinset.card = 19)
    (low : ∀ w, 2 ≤ K.degree w) (z : W) (dz : K.degree z = 2)
    (neighbors : ∀ w, K.Adj z w → 3 ≤ K.degree w) :
    ∃ (t : Fin 392) (a b : Fin 10) (e : Fin 11 ≃ W),
      a < b ∧ parentAdj t a b = false ∧
      ∀ i j, pair t a b i j = true ↔ K.Adj (e i) (e j) := by
  classical
  obtain ⟨t,f,a,b,lt,ind,model,near⟩ := nineteen_pair_parent K sz tri edges low z dz neighbors
  let S := ({z} : Set W)ᶜ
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
  change pair t a b i j = true ↔ K.Adj (lab i) (lab j)
  rcases Fin.eq_castSucc_or_eq_last i with ⟨x,rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨y,rfl⟩ | rfl
  · simpa [pair,addSpoke,isolated,newAdj,lab,parentAdj] using
      (show parentAdj t x y = true ↔ K.Adj (f x).val (f y).val from model x y)
  · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
    simpa [pair,addSpoke,isolated,newAdj,K.adj_comm] using (near x).symm
  · simp only [lab,Fin.lastCases_castSucc,Fin.lastCases_last]
    simpa [pair,addSpoke,isolated,newAdj] using (near y).symm
  · simp [pair,addSpoke,isolated,newAdj,lab]

#print axioms pair_model
end Erdos23Pair19
