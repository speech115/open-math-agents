import Residual19SpokeAudit
import Residual19SpokeCoverage
import Residual19SpokeLoss
import Residual19SpokeModel
import ResidualLeafBound

/-! The 392 core graphs each have 28 nonedges. To insert a degree-two vertex,
choose one such pair. A rule certifies the cut after zero, one or both of the
incident edges have been restored. Its budget is respectively 15, 16 or 17.
Each missing edge costs at most one further deletion. The kernel checks all
1,487 rules and checks that each pair selects a rule for the same labeled core
and the required endpoints. -/
namespace Erdos23Pair19
open Finset TriangleFreeNeighborhoodCut Erdos23Triple20 SimpleGraph
open scoped Classical

private theorem chosen_certificate (t : Fin 392) (a b : Fin 10) (lt : a < b) (ind : parentAdj t a b = false) :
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

/-- A residual degree-two vertex whose two neighbors have degree at least three
suffices at 19 edges. Lower residual degrees elsewhere are handled separately. -/
theorem degree_ten_nineteen_pair {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 19 → (∃ z, H.degree z = 2 ∧ ∀ w, H.Adj z w → 3 ≤ H.degree w) →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro R H mass neighborCase
  by_contra bad
  have low : ∀ z : R, 2 ≤ H.degree z := Erdos23Isolated.counterexample_min_degree G tri order v degree mass.ge (mass.le.trans (by decide : 19 ≤ 20)) bad
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have ht : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp hs
    exact tri _ (is3Clique_triple_iff.mpr
      (show G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val from ⟨xy,xz,yz⟩))
  obtain ⟨z,dz,near⟩ := neighborCase
  obtain ⟨t,a,b,e,lt,ind,model⟩ := pair_model H sz ht mass low z dz near
  let c := chosen t a b
  let r := ruleIndex c
  have reorder : pair t (leftEnd c a b) (rightEnd c a b) = pair t a b := by
    by_cases flipIt : flip c = true
    · simpa [leftEnd,rightEnd,flipIt] using pair_comm t b a
    · simp [leftEnd,rightEnd,show flip c = false by simpa using flipIt]
  apply bad
  apply finish_spokes G tri v degree t (leftEnd c a b) (rightEnd c a b) (mode r)
    (cuts r) (charge r) (chosen_certificate t a b lt ind) e
  intro i j
  rw [reorder]
  exact model i j

theorem remaining_nineteen {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 19 → (¬ ∃ c, loss G c ≤ 34) →
      (∀ z, 2 ≤ H.degree z) ∧ (∀ z, H.degree z = 2 → ∃ w, H.Adj z w ∧ H.degree w = 2) := by
  classical
  intro R H mass bad
  have low : ∀ z : R, 2 ≤ H.degree z := Erdos23Isolated.counterexample_min_degree G tri order v degree mass.ge (mass.le.trans (by decide : 19 ≤ 20)) bad
  refine ⟨low,fun z dz => ?_⟩
  by_contra! contrary
  apply bad (degree_ten_nineteen_pair G tri order v degree mass ⟨z,dz,?_⟩)
  intro w adj
  change 3 ≤ H.degree w
  have ne : H.degree w ≠ 2 := contrary w adj
  have lower : 2 ≤ H.degree w := low w
  omega

#print axioms degree_ten_nineteen_pair
#print axioms remaining_nineteen
end Erdos23Pair19
