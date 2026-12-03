import FiveCanonicalCert16
import FiveReducedCert16

/-! Eliminate the entire five-class profile and recover the multiplicities
in the surviving sixteen-neighbourhood branch. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveProfileCut16
open SixteenExchange (uniques fullRows originals)
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In the 85-edge, maximum-degree-eight, degree-five branch, sixteen
neighbourhoods with four pair classes and one triple guarantee the desired cut. -/
theorem four_pairs_one_triple_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 :=
  FiveReduced16.cut_of_reduced_table_85 G FiveCanonicalCert16.checked_blocks
    FiveReducedCert16.checked_completions sat order mass cap types p dp jc

/-- All remaining repeated neighbourhoods occur exactly twice. There
are six such pairs. Six full singletons remain, of which zero or two meet a single low. -/
theorem only_six_pairs_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let P := (uniques G)ᶜ
    let J := P.image (fun v => G.neighborFinset v)
    J.card=6 ∧ P.card=12 ∧ (fullRows G).card=6 ∧ (∀ Y∈J,(P.filter fun v => G.neighborFinset v=Y).card=2) ∧
      ((originals G).card=0 ∨ (originals G).card=2) := by
  classical
  intro P J
  have ne : J.card≠5 := fun jc => bad (four_pairs_one_triple_cut_85 G sat order mass cap types p dp jc)
  obtain ⟨jc,counts⟩ := (AssignedRows16.remaining_original_counts_85 G sat order mass cap types p dp bad).resolve_left
    (fun h => ne h.1)
  obtain ⟨mult,_,_,pc,total⟩ := FiveFinish17.sixteen_profiles_85 G sat.prop order mass cap types bad
  let T := J.filter fun Y => (P.filter fun v => G.neighborFinset v=Y).card=3
  change J.card+T.card=6 at total
  change J.card=6 at jc
  have empty : T=∅ := card_eq_zero.mp (by omega)
  change P.card=J.card+6 at pc
  obtain ⟨D⟩ := SixteenExchange.exchange_model_85 G sat order mass cap types p dp bad 6 jc
  have full := D.unique_count
  refine ⟨jc,by omega,by omega,?_,counts⟩
  intro Y ym
  exact (mult Y ym).resolve_right (fun three => notMem_empty Y
    (empty ▸ (mem_filter.mpr ⟨ym,three⟩ : Y∈T)))

#print axioms four_pairs_one_triple_cut_85
#print axioms only_six_pairs_85
end Erdos23AdjacentNine.FiveProfileCut16
