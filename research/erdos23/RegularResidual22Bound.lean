import RegularResidual22
import TriangleFreeNeighborhoodCut

/-!
Cuts for a triangle-free graph of order 22 with a degree-ten root and a
four-regular residual. Repeating a cut implements an integer weight in
the average. The first model uses twelve cuts with total internal loss
48 (undirected) and attachment charge 14. The second uses eleven cuts
with internal loss 44 and charge 12.
-/
namespace Erdos23Regular22
open TriangleFreeNeighborhoodCut Finset
open scoped Classical
set_option Elab.async false

private def masks (k : Fin 2) : Array ℕ :=
  if k.val = 0 then #[113,897,113,897,902,1144,902,1144,902,1144,1038,1038]
  else #[398,569,625,782,810,824,1137,1221,1222,1233,1414]

private def cuts (k : Fin 2) (j : Fin (masks k).size) : Finset (Fin 11) :=
  univ.filter fun i => (masks k)[j.val].testBit i.val

private def charge (k : Fin 2) : ℕ := if k.val = 0 then 14 else 12
def deletionBudget (k : Fin 2) : ℕ := if k.val = 0 then 15 else 14

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem certified (k : Fin 2) :
    CutCertificate (regularAdj k) (cuts k) (charge k) 10 (deletionBudget k) := by
  fin_cases k <;> decide +kernel

/-- The two models give undirected deletion bounds fifteen and fourteen. -/
theorem cut_for_regular_model {V : Type*} [Fintype V] (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (v : V) (dv : G.degree v = 10) (k : Fin 2) :
    let R := (G.neighborFinset v)ᶜ.erase v
    ∀ f : Fin 11 ≃ R, (∀ i j, regularAdj k i j = true ↔ G.Adj (f i).val (f j).val) →
      ∃ c, loss G c ≤ 2 * deletionBudget k :=
  cut_of_certificate G ht v (regularAdj k) (cuts k) (charge k) 10 (deletionBudget k) dv (certified k)

/-- In the four-regular residual case fifteen edge deletions always suffice. -/
theorem degree_ten_regular {V : Type*} [Fintype V] (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hn : Fintype.card V = 22) (v : V) (dv : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    let H := G.comap (Subtype.val : R → V)
    H.edgeFinset.card = 22 → (∀ x, 4 ≤ H.degree x) →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 30 := by
  classical
  intro R H edges lower
  have sz : Fintype.card R = 11 := by
    rw [Fintype.card_coe]
    change ((G.neighborFinset v)ᶜ.erase v).card = 11
    rw [card_erase_of_mem (by simp),card_compl,hn,G.card_neighborFinset_eq_degree,dv]
  have tri : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      (show G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val from ⟨xy,xz,yz⟩))
  have cap (x : R) := (regular_of_lower_bound H sz edges lower x).le
  obtain ⟨k,f,model⟩ := regular_classification H sz tri edges cap
  obtain ⟨c,hc⟩ := cut_for_regular_model G ht v dv k f model
  have budget : deletionBudget k ≤ 15 := by unfold deletionBudget; split <;> decide
  exact ⟨c,hc.trans (by omega)⟩

#print axioms cut_for_regular_model
#print axioms degree_ten_regular
end Erdos23Regular22
