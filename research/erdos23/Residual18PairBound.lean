import Residual18PairModel
import Residual18SpokeLoss
import Residual18SpokeRules
import Residual18SpokeMatrices
import Residual18SpokeCoverage
namespace Erdos23Spoke18
open Finset TriangleFreeNeighborhoodCut SimpleGraph
open scoped Classical

private theorem rule_certificate (r : Index) :
    CutCertificate (ruleGraph r) (cuts r) (charge r) 10 (15+(mode r).val) := by
  have matrix : compactGraph r = ruleGraph r := by
    funext i j
    have row := List.all_eq_true.mp (checked_matrices r) i (by simp)
    exact beq_iff_eq.mp (List.all_eq_true.mp row j (by simp))
  rw [← matrix]
  exact of_decide_eq_true (checked_cuts r)

private theorem chosen_certificate (t : Fin 945) (a b : Fin 10) (lt : a < b) (ind : parentAdj t a b = false) :
    let c := chosen t a b
    let r := ruleIndex c
    CutCertificate (stage t (leftEnd c a b) (rightEnd c a b) (mode r)) (cuts r) (charge r) 10 (15+(mode r).val) := by
  intro c r
  have comp := cover_pair t a b lt ind
  change decide (core r = t ∧ (mode r ≠ 0 → first r = leftEnd c a b) ∧
    (mode r = 2 → second r = rightEnd c a b)) = true at comp
  obtain ⟨ct,left,right⟩ := of_decide_eq_true comp
  have eq : ruleGraph r = stage t (leftEnd c a b) (rightEnd c a b) (mode r) := by
    by_cases zero : mode r = 0
    · simp [ruleGraph,stage,zero,ct]
    by_cases one : mode r = 1
    · simp [ruleGraph,stage,one,ct,left zero]
    have two : mode r = 2 := by have h := (mode r).isLt; omega
    simp [ruleGraph,stage,two,ct,left zero,right two]
  exact eq ▸ rule_certificate r

/-- The cut bound at residual minimum degree exactly two. The cut family
for each restored pair may be checked before either, after one, or after both
incident edges have been restored. -/
theorem degree_ten_eighteen_pair {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 18 → (∀ w, 2 ≤ H.degree w) → (∃ z, H.degree z = 2) →
      ∃ c : V → Bool, loss G c ≤ 34 := by
  classical
  intro R H mass low degreeTwo
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have ht : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp hs
    exact tri _ (is3Clique_triple_iff.mpr
      (show G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val from ⟨xy,xz,yz⟩))
  obtain ⟨z,dz⟩ := degreeTwo
  obtain ⟨t,a,b,e,lt,ind,model⟩ := pair_model H sz ht mass low z dz
  let c := chosen t a b
  let r := ruleIndex c
  have reorder : pair t (leftEnd c a b) (rightEnd c a b) = pair t a b := by
    by_cases flipIt : flip c = true
    · simpa [leftEnd,rightEnd,flipIt] using pair_comm t b a
    · simp [leftEnd,rightEnd,show flip c = false by simpa using flipIt]
  apply finish_spokes G tri v degree t (leftEnd c a b) (rightEnd c a b) (mode r)
    (cuts r) (charge r) (chosen_certificate t a b lt ind) e
  intro i j
  rw [reorder]
  exact model i j

#print axioms degree_ten_eighteen_pair
end Erdos23Spoke18
