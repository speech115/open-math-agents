import NineTraceCut15
import NineCutForm0
import NineCutForm1
import NineCutForm2
import NineCutForm3
import NineCutForm4
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FifteenCut85
open RepeatedLayout15 (repeated)
open private N S from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem complete_table (k : Fin 5) :
    ∀ L∈TraceBags15.bags 8 (NinePalette15.alphabet k) (NinePalette15.target k),NinePalette15.Good k L := by
  fin_cases k
  · exact NineCutForm0.all_profiles
  · exact NineCutForm1.all_profiles
  · exact NineCutForm2.all_profiles
  · exact NineCutForm3.all_profiles
  · exact NineCutForm4.all_profiles

/-- Fifteen distinct open neighbourhoods suffice in the degree-five,
85-edge stratum of the twenty-two-vertex problem. -/
theorem fifteen_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨R,_,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G)
  obtain ⟨k,f,im,adj⟩ := FiveNineForms15.five_forms G sat order mass cap types dp bad R cover inj
  obtain ⟨M⟩ := PairFrame15.exists_frame G sat order mass cap types dp bad R cover inj f im
  have pc : (repeated G).card=14 := by
    have n := PairFrame15.block_size G M univ
    simpa [PairFrame15.block,PairFrame15.Lab] using n
  have cnt := card_compl_add_card (S G)
  change (repeated G).card+(S G).card=Fintype.card V at cnt
  exact bad (NineTraceCut15.model_cut G f M k adj sat.prop (by omega) (complete_table k))

theorem fifteen_or_more_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 15≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  rcases types.eq_or_lt with eq|high
  · exact fifteen_cut_85 G sat order mass cap eq.symm p dp
  · exact SixteenCut85.sixteen_or_more_cut_85 G sat order mass cap high p dp

/-- The H3 lower bound now forces exactly fourteen neighbourhoods.
The two numbers in each alternative count repeated classes and triples. -/
theorem fourteen_only {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (N G)).card) (dp : G.degree p=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let k := ((repeated G).image (N G)).card
    let t := (TripleProfileFrontier85.tripleTypes G).card
    (univ.image (N G)).card=14 ∧ ((k=6 ∧ t=2) ∨ (k=7 ∧ t=1) ∨ (k=8 ∧ t=0)) := by
  rcases TripleProfileFrontier85.remaining_counts_85 G sat order mass cap types p dp bad with h|h
  · exact (bad (fifteen_cut_85 G sat order mass cap h.1 p dp)).elim
  · exact h

#print axioms fifteen_cut_85
#print axioms fifteen_or_more_cut_85
#print axioms fourteen_only
end Erdos23AdjacentNine.FifteenCut85
