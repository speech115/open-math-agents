import TwoOuterExcluded15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.AdjacentTripleCut15
open TripleWing15 TwinRegion85 OuterRows15
open RepeatedLayout15 (repeated)
open private N from Deficit85
open private mask from AdjacentNine
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- An obstruction cannot have two adjacent classes of three twins.
The four possible residual degrees of p have now all been excluded. -/
theorem incompatible {a b p : V} (K : Config G a b p) : False := by
  let T := mask G (outer G a b) p
  have pos : 0<T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (OuterFive15.isolated_cut G K))
  have hi : T.card≤3 := (WingFive15.five_contacts G K.sat K.adj (left G K) (remote G K) K.dp).2.2
  rcases (show T.card=1 ∨ T.card=2 ∨ T.card=3 by omega) with one|two|three
  · obtain ⟨s,eq⟩ := card_eq_one.mp one
    have m := SoleEdge15.single_edge G K eq
    have lo := WingsTogether15.three_edges G K
    omega
  · exact TwoOuterExcluded15.not_two G K two
  · exact ThreeOuterExcluded15.not_three G K three

theorem adjacent_cut_85 (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    {a b} (ta : (twins G a).card=3) (tb : (twins G b).card=3) (ab : G.Adj a b) :
    ∃ col : V → Bool,lossOn G univ col≤34 := by
  classical
  by_contra bad
  have full (v) (t : (twins G v).card=3) : G.degree v=8 := by
    apply full_repeat G sat order mass cap types p dp bad
    apply mem_compl.mpr; intro single
    have sub : twins G v⊆{v} := fun y m => mem_singleton.mpr ((mem_filter.mp single).2 y (mem_filter.mp m).2)
    have size := (card_le_card sub).trans_eq (card_singleton v); omega
  exact incompatible G (show Config G a b p from ⟨sat,cap,bad,order,mass,types,dp,ab,full _ ta,full _ tb,ta,tb⟩)

/-- At fifteen different neighbourhoods, five repeated types force the target cut. -/
theorem five_type_cut_85 (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (five : ((repeated G).image (N G)).card=5) :
    ∃ col : V → Bool,lossOn G univ col≤34 := by
  by_contra bad
  obtain ⟨a,b,_,ta,tb,ab⟩ := FiveAdjacent15.adjacent_triples_85 G sat order mass cap types p dp five bad
  exact bad (adjacent_cut_85 G sat order mass cap (by omega) p dp ta tb ab)

#print axioms incompatible
#print axioms adjacent_cut_85
#print axioms five_type_cut_85
end Erdos23AdjacentNine.AdjacentTripleCut15
