import PairTraceCut14
import SixTwelveForms14
import PairCutForm14_0
import PairCutForm14_1
import PairCutForm14_2
import PairCutForm14_3
import PairCutForm14_4
import PairCutForm14_5
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.EightPairsCut14
open RepeatedLayout15 (repeated)
open private N S from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem complete_table (k : Fin 6) :
    ∀ L∈TraceBags15.bags 6 (PairPalette14.alphabet k) (PairPalette14.target k),PairPalette14.Good k L := by
  fin_cases k
  · exact PairCutForm14_0.all_profiles
  · exact PairCutForm14_1.all_profiles
  · exact PairCutForm14_2.all_profiles
  · exact PairCutForm14_3.all_profiles
  · exact PairCutForm14_4.all_profiles
  · exact PairCutForm14_5.all_profiles

/-- The eight-pair case with fourteen open neighbourhoods admits the required cut. -/
theorem eight_pairs_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=14) (p : V) (dp : G.degree p=5)
    (eight : ((repeated G).image (N G)).card=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨R,_,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G)
  obtain ⟨k,f,im,adj⟩ := SixTwelveForms14.six_forms G sat order mass cap types dp eight bad R cover inj
  obtain ⟨M⟩ := PairFrame14.exists_frame G sat order mass cap types dp eight bad R cover inj f im
  have pc : (repeated G).card=16 := by
    have n := PairFrame14.block_size G M univ
    simpa [PairFrame14.block,PairFrame14.Lab] using n
  have cnt := card_compl_add_card (S G)
  change (repeated G).card+(S G).card=Fintype.card V at cnt
  exact bad (PairTraceCut14.model_cut G f M k adj sat.prop (by omega) (complete_table k))

/-- A counterexample in this stratum must now contain at least one triple. -/
theorem one_or_two_triples {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let k := ((repeated G).image (N G)).card
    let t := (TripleProfileFrontier85.tripleTypes G).card
    (univ.image (N G)).card=14 ∧ ((k=6 ∧ t=2) ∨ (k=7 ∧ t=1)) := by
  obtain ⟨types,h|h|h⟩ := FifteenCut85.fourteen_only G sat order mass cap many dp bad
  · exact ⟨types,.inl h⟩
  · exact ⟨types,.inr h⟩
  · exact (bad (eight_pairs_cut_85 G sat order mass cap types p dp h.1)).elim

/-- The H3 neighbourhood lower bound and multiplicities at most two suffice
throughout this 85-edge degree-five stratum. -/
theorem at_most_two_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    (atMostTwo : ∀ x,(univ.filter fun y => N G y=N G x).card≤2) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have ⟨_,profiles⟩ := one_or_two_triples G sat order mass cap many dp bad
  obtain ⟨Y,ym⟩ := card_pos.mp (show 0<(TripleProfileFrontier85.tripleTypes G).card by omega)
  obtain ⟨hy,hthree⟩ := mem_filter.mp ym
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  have sub : ((repeated G).filter fun y => N G y=N G x)⊆univ.filter (fun y => N G y=N G x) :=
    fun y m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  have lim := (card_le_card sub).trans (atMostTwo x)
  omega

#print axioms eight_pairs_cut_85
#print axioms one_or_two_triples
#print axioms at_most_two_cut_85
end Erdos23AdjacentNine.EightPairsCut14
