import SubdivisionShape14
import SubdivisionColour14
import SubdivisionTickets14

open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.EightPairCut14
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private same_adj from FourCycleExcluded15
open private mask from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Eight edges among the six double representatives force a cut with
at most seventeen monochromatic edges. -/
theorem eight_edges_cut_85 {p : V} (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5)
    {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) (eight : edgesOn G R=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : OneTriple14.Case G p := ⟨sat,order,mass,cap,many,dp,bad⟩
  have budgets := FourWingCut14.remaining_four G K ar ta R sub cover inj
  have two : (mask G R a).card=2 := by rcases budgets with h|h|h|h <;> obtain ⟨d,k,v⟩ := h <;> omega
  have dense : 9≤edgesOn G (S G) := by rcases budgets with h|h|h|h <;> obtain ⟨d,k,v⟩ := h <;> omega
  obtain ⟨f,⟨M⟩,t,h⟩ := SubdivisionShape14.labelled G K ar ta R sub cover inj two eight
  cases t with
  | false =>
    exact bad (SubdivisionColour14.model_cut G f M h sat.prop (OneTriple14.counts G K).2.1 SubdivisionTickets14.all_profiles)
  | true =>
    let color (i : SingleTripleFrame14.Lab) := (112 : ℕ).testBit i.val
    have proper : ∀ i j,SubdivisionShape14.edgeChoice true i j=true → color i≠color j := by decide +kernel
    apply bad
    apply OneTripleCuts14.dense_bipartite_cut_85 G sat order mass cap many dp dense (fun x => color (M.idx x))
    intro x xm y ym xy
    exact proper _ _ ((h _ _).mp ((same_adj G (M.row x xm) (M.row y ym)).mp xy))

/-- Residual triples (number of double neighbours of the triple, pair
quotient edge count, singleton edge count). -/
theorem remaining_three {p : V} (K : OneTriple14.Case G p)
    {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) :
    let d := (mask G R a).card
    let k := edgesOn G R
    let s := edgesOn G (S G)
    (d=2 ∧ k=7 ∧ s=5) ∨ (d=3 ∧ k=6 ∧ s=7) ∨ (d=3 ∧ k=7 ∧ s=11) := by
  rcases FourWingCut14.remaining_four G K ar ta R sub cover inj with h|h|h|h
  · exact Or.inl h
  · exact (K.bad (eight_edges_cut_85 G K.sat K.order K.mass K.cap K.many K.dp ar ta R sub cover inj h.2.1)).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- A counterexample must have five, seven or eleven edges between
vertices with unique open neighbourhoods. -/
theorem singleton_edges {p : V} (K : OneTriple14.Case G p) :
    edgesOn G (S G)=5 ∨ edgesOn G (S G)=7 ∨ edgesOn G (S G)=11 := by
  obtain ⟨a,ar,ta⟩ := OneTriple14.triple_exists G K
  obtain ⟨R,sub,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G\twins G a)
  rcases remaining_three G K ar ta R sub cover inj with h|h|h
  · exact Or.inl h.2.2
  · exact Or.inr (Or.inl h.2.2)
  · exact Or.inr (Or.inr h.2.2)

#print axioms eight_edges_cut_85
#print axioms remaining_three
#print axioms singleton_edges
end Erdos23AdjacentNine.EightPairCut14
