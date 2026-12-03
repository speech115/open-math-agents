import FiveQuotient16
import FiveCross16

/-! The seven traces alone determine the graph on repeated classes,
the two internal edge counts, and the low degrees of its representatives. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FivePentagon16
open FiveBlock16 (Label Trace Side weight demand)
open FiveLowModel16 (Labels trace seen inside full_degree)
open FiveCross16 (Crossing rowTrace)
open FiveQuotient16 (core classRow volume)
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open private neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open SixteenExchange (lows fullRows uniques)
open LowPairs16 (lowPair)

def pentagon : Side := {{0,3},{0,4},{1,2},{1,4},{2,3}}
private def hits (j : Label) := (univ.filter fun a : Fin 7 => j∈rowTrace a).card

private theorem allowed_pair : ∀ i j : Label,i≠j →
    (∀ a : Fin 7,¬(i∈rowTrace a ∧ j∈rowTrace a)) → ({i,j} : Trace)∈pentagon := by decide +kernel
private theorem volume_forces (C : Side) (sub : C⊆pentagon) (large : 44≤volume C) : C=pentagon := by
  have ok : allOn pentagon.powerset (fun S => decide (44≤volume S → S=pentagon))=true := by decide +kernel
  exact of_decide_eq_true (allOn_iff.mp ok C (mem_powerset.mpr sub)) large

private theorem constants : volume pentagon=48 ∧ (∑ a : Fin 7,demand (rowTrace a))=10 ∧
    ∀ j : Label,hits j+weight (classRow pentagon j)+(if j=0 then 0 else 1)=8 := by decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Given the seven listed traces, every obstruction has the pentagon on
representatives, five edges within the seven rows, and two between lows.
Each pair class sees exactly one low vertex and the triple sees none. -/
theorem seven_trace_pentagon_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (M : Labels G) (row : Fin 7 ↪ V) (full : ∀ a,row a∈fullRows G)
    (traces : ∀ a,trace G M (row a)=rowTrace a) :
    core G M=pentagon ∧ (G.induce (fullRows G : Set V)).edgeFinset.card=5 ∧
    (G.induce (lows G : Set V)).edgeFinset.card=2 ∧
    ∀ j : Label,(lowPair G (M.rep j)).card=(if j=0 then 0 else 1) := by
  classical
  obtain ⟨_,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  obtain ⟨_,uc,two⟩ := FiveAssigned16.five_classes_two_contacts_85 G sat order mass cap types p dp jc bad
  have cover : univ.map row=fullRows G := eq_of_subset_of_card_le
    (fun _ m => by obtain ⟨a,_,rfl⟩ := mem_map.mp m; exact full a)
    (by rw [uc,card_map,card_univ,Fintype.card_fin])
  have inner := FiveQuotient16.singleton_volume G M row full uc cap sub two
  simp only [traces] at inner
  rw [constants.2.1] at inner
  have five : (G.induce (fullRows G : Set V)).edgeFinset.card=5 := by omega
  have balance := (FiveTotals16.five_edge_balance_85 G sat order mass cap types p dp jc bad).1
  rw [five] at balance
  have vol := FiveQuotient16.core_volume G M
  have high : 44≤volume (core G M) := by omega
  have restrict := FiveQuotient16.core_restrict G M sat.prop row rowTrace traces pentagon allowed_pair
  have forced := volume_forces _ restrict high
  rw [forced,constants.1] at vol
  refine ⟨forced,five,by omega,?_⟩
  intro j
  have counts : ((fullRows G).filter fun x => j∈trace G M x).card=hits j := by
    rw [←cover,filter_map,card_map]
    unfold hits
    exact congrArg card (filter_congr (fun a _ => by simp only [Function.comp_apply,traces]))
  have d := FiveQuotient16.representative_degree G M sub j
  have eight : G.degree (M.rep j)=8 := by
    have le := cap (M.rep j)
    by_contra off
    exact mem_compl.mp (M.repeated j) (sub (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  rw [counts,forced,eight] at d
  have fixed := constants.2.2 j
  omega

#print axioms seven_trace_pentagon_85

/-- The complete crossing layout yields a cut with at most seventeen
monochromatic undirected edges. Its internal edge counts are derived. -/
theorem crossing_layout_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (M : Labels G) (D : Crossing G M) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨_,_,two,counts⟩ := seven_trace_pentagon_85 G sat order mass cap types p dp jc bad M D.row D.full D.traces
  exact bad (FiveCross16.crossing_cut_85 G sat order mass cap types p dp M D two (fun j hj =>
    card_pos.mp (by rw [counts,if_neg hj]; decide)))

#print axioms crossing_layout_cut_85
end Erdos23AdjacentNine.FivePentagon16
