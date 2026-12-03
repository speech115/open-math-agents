import ElevenCut14
import SevenShape14
import SevenTraceTables14
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.SevenCut14
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Seven edges among the seven singleton vertices suffice for the cut. -/
theorem seven_edges_cut_85 {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5) (seven : edgesOn G (S G)=7) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : OneTriple14.Case G p := ⟨sat,order,mass,cap,many,dp,bad⟩
  obtain ⟨a,ar,ta⟩ := OneTriple14.triple_exists G K
  obtain ⟨R,sub,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G\twins G a)
  have h := ElevenCut14.remaining_two G K ar ta R sub cover inj
  have pair : (mask G R a).card=3 ∧ edgesOn G R=6 := by
    rcases h with h|h <;> obtain ⟨d,k,v⟩ := h <;> omega
  obtain ⟨k,f,⟨M⟩,adj⟩ := SevenShape14.labelled G K ar ta R sub cover inj pair.1 pair.2
  exact bad (TripleColour14.model_cut (SevenPalettes14.model k) G f M adj sat.prop
    (OneTriple14.counts G K).2.1 (SevenTraceTables14.all_profiles k))

theorem last_budget {p : V} (K : OneTriple14.Case G p)
    {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) :
    let d := (mask G R a).card
    let k := edgesOn G R
    let s := edgesOn G (S G)
    d=2 ∧ k=7 ∧ s=5 := by
  rcases ElevenCut14.remaining_two G K ar ta R sub cover inj with h|h
  · exact h
  · exact (K.bad (seven_edges_cut_85 G K.sat K.order K.mass K.cap K.many K.dp h.2.2)).elim

/-- Every graph in this stratum whose number of singleton edges differs from five has
a cut with at most seventeen monochromatic edges. -/
theorem except_five_cut_85 {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5) (other : edgesOn G (S G)≠5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  let K : OneTriple14.Case G p := ⟨sat,order,mass,cap,many,dp,bad⟩
  obtain ⟨a,ar,ta⟩ := OneTriple14.triple_exists G K
  obtain ⟨R,sub,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G\twins G a)
  exact other (last_budget G K ar ta R sub cover inj).2.2

#print axioms seven_edges_cut_85
#print axioms last_budget
#print axioms except_five_cut_85
end Erdos23AdjacentNine.SevenCut14
