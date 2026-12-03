import MixedWingPairs15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.MixedEdgeFloor15
open SixClasses15
open TripleWing15 (outer)
open TwinRegion85 (twins)
open RepeatedLayout15 (repeated)
open private N S fiberSum from Deficit85
open private mask mask_disjoint from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : Case G p)
include K

/-- At least two singletons miss both ends of an edge between a triple
and a pair. Its ends collectively see at least nine repeated vertices. -/
theorem nine_neighbours {a b} (ar : a∈repeated G) (br : b∈repeated G) (adj : G.Adj a b)
    (ta : (twins G a).card=3) (tb : (twins G b).card=2) :
    2≤(outer G a b∩S G).card ∧ 9≤((N G a∪N G b)∩repeated G).card := by
  classical
  let F := N G a∪N G b
  let D := outer G a b
  let P := repeated G
  let T := D∩P
  have ab : Disjoint (N G a) (N G b) := by simpa [mask] using mask_disjoint G K.sat.prop univ adj
  have dc : D.card=6 := by
    rw [show D=Fᶜ from rfl,card_compl,K.order,show F=N G a∪N G b from rfl,card_union_of_disjoint ab,
      G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,repeated_full G K ar,repeated_full G K br]
  have sizes := MixedWingPairs15.double_fibres G K ar adj ta
  have even := fiberSum G T
  rw [sum_congr rfl sizes,sum_const,Nat.nsmul_eq_mul] at even
  have positive := card_pos.mpr (MixedWingPairs15.singleton_outside G K ar br adj ta tb)
  have cutD := card_sdiff_add_card_inter D (S G)
  rw [sdiff_eq_inter_compl] at cutD
  change T.card+(D∩S G).card=D.card at cutD
  have rc : P.card=13 := (counts G K).1
  have cutP := card_sdiff_add_card_inter P F
  rw [sdiff_eq_inter_compl,inter_comm P Fᶜ,inter_comm P F] at cutP
  change T.card+(F∩P).card=P.card at cutP
  change 0<(D∩S G).card at positive
  change 2≤(D∩S G).card ∧ 9≤(F∩P).card
  omega

#print axioms nine_neighbours
end Erdos23AdjacentNine.MixedEdgeFloor15
