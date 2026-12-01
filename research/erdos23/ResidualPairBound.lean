import ResidualPairAudit
import ResidualPairClassification
import ResidualPairLoss
import ResidualLeafBound
import Residual20DegreeProfile

/-! When the residual has a vertex of degree two, deleting it exposes a
ten-vertex core. The standard core families absorb both edges when their
budget is at most 15. Every other admissible pair has a separate certificate. -/
namespace Erdos23DegreeTwo
open Finset TriangleFreeNeighborhoodCut Erdos23Puncture21
open scoped Classical

private theorem cost_of_pair (t : Fin 418) (a b : Fin 10) (small : Erdos23Isolated.budget t ≤ 15) :
    (∑ j, modelLoss (pairAdj t a b) (Erdos23Isolated.cuts t j)) + 2*(10*Erdos23Isolated.charge t) <
      Erdos23Isolated.cutCount t * (2*(17+1)) := by
  let cuts := Erdos23Isolated.cuts t
  let n := Erdos23Isolated.cutCount t
  let k := Erdos23Isolated.charge t
  let q := Erdos23Isolated.budget t
  have inc := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => pair_loss t a b (cuts i))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at inc
  have base := (Erdos23Isolated.certified t).1.2
  change (∑ j, modelLoss (Erdos23Isolated.isoAdj t) (cuts j)) + 2*(10*k) < n*(2*(q+1)) at base
  calc
    _ ≤ ((∑ j, modelLoss (Erdos23Isolated.isoAdj t) (cuts j)) + n*4) + 2*(10*k) :=
      Nat.add_le_add_right inc _
    _ = ((∑ j, modelLoss (Erdos23Isolated.isoAdj t) (cuts j)) + 2*(10*k)) + n*4 := by omega
    _ < n*(2*(q+1)) + n*4 := Nat.add_lt_add_right base _
    _ ≤ _ := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left n (by change q ≤ 15 at small; omega)

theorem degree_ten_pair {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    20 ≤ H.edgeFinset.card → H.edgeFinset.card ≤ 24 → (∃ z, H.degree z = 2) →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro R H lo hi pair
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have ht : H.CliqueFree 3 := by
    intro t h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp h
    exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  obtain ⟨z,dz⟩ := pair
  obtain ⟨t,a,b,e,lt,ind,model⟩ := classify_pair H sz ht lo hi z dz
  by_cases small : Erdos23Isolated.budget t ≤ 15
  · have sub (i j : Fin 11) (h : Erdos23Isolated.isoAdj t i j = true) : pairAdj t a b i j = true := by
      simp [pairAdj,h]
    exact cut_of_subcertificate G tri v (Erdos23Isolated.isoAdj t) (pairAdj t a b)
      (Erdos23Isolated.cuts t) (Erdos23Isolated.charge t) 10 (Erdos23Isolated.budget t) 17 degree
      (Erdos23Isolated.certified t).1 sub (cost_of_pair t a b small) e model
  · exact cut_of_certificate G tri v (pairAdj t a b) (pairCuts t a b) (pairCharge t a b)
      10 17 degree (exceptional t a b (by omega) lt ind) e model

/-- A counterexample at 20 edges has all residual degrees between three and six,
with at least four vertices of degree three. -/
theorem twenty_counterexample {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 20 → (¬ ∃ c, loss G c ≤ 34) →
      (∀ z, 3 ≤ H.degree z) ∧ (∀ z, H.degree z ≤ 6) ∧
        4 ≤ (univ.filter fun z => H.degree z = 3).card := by
  classical
  intro R H edges bad
  have two := Erdos23Isolated.counterexample_min_degree G tri order v degree
    (show 19 ≤ H.edgeFinset.card by omega) edges.le bad
  have lower (z : R) : 3 ≤ H.degree z := by
    have d : 2 ≤ H.degree z := two z
    by_contra! h
    exact bad (degree_ten_pair G tri order v degree edges.ge (le_trans edges.le (by decide : 20 ≤ 24))
      ⟨z,show H.degree z = 2 by omega⟩)
  refine ⟨lower,?_⟩
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,order,G.card_neighborFinset_eq_degree,degree]
  have ht : H.CliqueFree 3 := by
    intro t h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp h
    exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  exact degree_profile H ht sz edges lower

#print axioms degree_ten_pair
#print axioms twenty_counterexample
end Erdos23DegreeTwo
