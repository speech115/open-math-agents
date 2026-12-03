import FourWingShape14
import FourWingColour14
import FourWingTickets14

open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FourWingCut14
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask mask_add from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If the triple sees four double classes, its quotient and all seven singleton
traces yield a cut with at most seventeen monochromatic edges. -/
theorem four_neighbour_cut_85 {p : V} (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5)
    {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) (four : (mask G R a).card=4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  let K : OneTriple14.Case G p := ⟨sat,order,mass,cap,many,dp,bad⟩
  obtain ⟨f,⟨M⟩,adj⟩ := FourWingShape14.labelled G K ar ta R sub cover inj four
  exact bad (FourWingColour14.model_cut G f M adj sat.prop (OneTriple14.counts G K).2.1 FourWingTickets14.all_profiles)

/-- Only these four budgets can obstruct the cut. Here d counts neighbours
of the triple among pair representatives, k counts edges among those representatives,
and s counts edges among singleton classes. -/
theorem remaining_four {p : V} (K : OneTriple14.Case G p)
    {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) :
    let d := (mask G R a).card
    let k := edgesOn G R
    let s := edgesOn G (S G)
    (d=2 ∧ k=7 ∧ s=5) ∨ (d=2 ∧ k=8 ∧ s=9) ∨ (d=3 ∧ k=6 ∧ s=7) ∨ (d=3 ∧ k=7 ∧ s=11) := by
  rcases TriplePairRange14.five_budgets G K ar ta R cover inj with h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (K.bad (four_neighbour_cut_85 G K.sat K.order K.mass K.cap K.many K.dp ar ta R sub cover inj h.1)).elim

/-- A triple in a counterexample has two or four singleton neighbours. -/
theorem singleton_neighbours {p : V} (K : OneTriple14.Case G p)
    {a} (ar : a∈repeated G) (ta : (twins G a).card=3) :
    (mask G (S G) a).card=2 ∨ (mask G (S G) a).card=4 := by
  classical
  let B := repeated G\twins G a
  obtain ⟨R,sub,cover,inj⟩ := SixQuotientCycle15.transversal G B
  have twice := (PairTransversal15.doubling G B R cover inj (OneTriple14.remaining_doubles G K ar ta)).2 a
  have allPairs : mask G B a=mask G (repeated G) a := by
    ext x
    simp only [mask,B,mem_inter,mem_sdiff]
    refine ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨xa,xr⟩ => ⟨xa,xr,?_⟩⟩
    intro xt
    have e : G.Adj x a := ((G.mem_neighborFinset _ _).mp xa).symm
    have self : a∈N G a := (mem_filter.mp xt).2 ▸ (G.mem_neighborFinset _ _).mpr e
    exact G.irrefl ((G.mem_neighborFinset _ _).mp self)
  rw [allPairs] at twice
  have part := mask_add G a (S G) (repeated G) disjoint_compl_right
  rw [show S G∪repeated G=univ from union_compl _,show mask G univ a=N G a from inter_univ _,
    G.card_neighborFinset_eq_degree,OneTriple14.repeated_full G K ar] at part
  have h := remaining_four G K ar ta R sub cover inj
  rcases h with h|h|h|h <;> obtain ⟨d,_⟩ := h <;> omega

#print axioms four_neighbour_cut_85
#print axioms remaining_four
#print axioms singleton_neighbours
end Erdos23AdjacentNine.FourWingCut14
