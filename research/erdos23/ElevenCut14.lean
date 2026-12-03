import ElevenShape14
import TripleColour14
import FirstElevenTable14
import SecondElevenTable14

open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ElevenCut14
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private same_adj from FourCycleExcluded15
open private mask from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Eleven edges among the seven singleton vertices suffice for the cut. -/
theorem eleven_edges_cut_85 {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5) (eleven : edgesOn G (S G)=11) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : OneTriple14.Case G p := ⟨sat,order,mass,cap,many,dp,bad⟩
  obtain ⟨a,ar,ta⟩ := OneTriple14.triple_exists G K
  obtain ⟨R,sub,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G\twins G a)
  have h := EightPairCut14.remaining_three G K ar ta R sub cover inj
  have pair : (mask G R a).card=3 ∧ edgesOn G R=7 := by
    rcases h with h|h|h <;> obtain ⟨d,k,v⟩ := h <;> omega
  obtain ⟨k,f,⟨M⟩,adj⟩ := ElevenShape14.labelled G K ar ta R sub cover inj pair.1 pair.2
  have bip (bits : ℕ) (proper : ∀ i j : SingleTripleFrame14.Lab,
      (ElevenCatalogue14.rows k i).testBit j.val=true → bits.testBit i.val≠bits.testBit j.val) : False := by
    apply bad
    apply OneTripleCuts14.dense_bipartite_cut_85 G sat order mass cap many dp (by omega) (fun v => bits.testBit (M.idx v).val)
    intro x xm y ym xy
    exact proper _ _ ((adj _ _).mp ((same_adj G (M.row x xm) (M.row y ym)).mp xy))
  have seven := (OneTriple14.counts G K).2.1
  fin_cases k
  · exact bip 39 (by decide +kernel)
  · exact bip 39 (by decide +kernel)
  · exact bad (TripleColour14.model_cut ElevenPalettes14.first G f M adj sat.prop seven FirstElevenTable14.all_profiles)
  · exact bad (TripleColour14.model_cut ElevenPalettes14.second G f M adj sat.prop seven SecondElevenTable14.all_profiles)

theorem remaining_two {p : V} (K : OneTriple14.Case G p)
    {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) :
    let d := (mask G R a).card
    let k := edgesOn G R
    let s := edgesOn G (S G)
    (d=2 ∧ k=7 ∧ s=5) ∨ (d=3 ∧ k=6 ∧ s=7) := by
  rcases EightPairCut14.remaining_three G K ar ta R sub cover inj with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact (K.bad (eleven_edges_cut_85 G K.sat K.order K.mass K.cap K.many K.dp h.2.2)).elim

/-- Every graph in this stratum with at least eight singleton edges has
a cut with at most seventeen monochromatic edges. -/
theorem dense_singletons_cut_85 {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5) (dense : 8≤edgesOn G (S G)) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  let K : OneTriple14.Case G p := ⟨sat,order,mass,cap,many,dp,bad⟩
  have h := EightPairCut14.singleton_edges G K
  have eleven : edgesOn G (S G)=11 := by omega
  exact bad (eleven_edges_cut_85 G sat order mass cap many dp eleven)

#print axioms eleven_edges_cut_85
#print axioms remaining_two
#print axioms dense_singletons_cut_85
end Erdos23AdjacentNine.ElevenCut14
