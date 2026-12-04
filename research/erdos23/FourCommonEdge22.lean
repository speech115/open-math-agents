import FourCommonBudget22

open Finset SimpleGraph
namespace Erdos23AdjacentNine.FourCommonEdge22
open ThreeCommonCore22 (V)
open FourCommonBudget22 (outside outerPairs)
open TwoFivesEdgeCode22 (free fixed ordered Pair)

def six : Finset V := {0,1,2,3,4,5}

private theorem coordinates :
    (∀ i∈outside,∀ j∈outside, i<j → (i,j)∈outerPairs) ∧
    (∀ z∈fixed 4,z.1∉outside ∧ z.2∉outside) ∧
    (∀ z∈free 4,z.1∈six ∨ z.1∈outside) ∧
    (∀ z∈free 4,z.2∈six ∨ z.2∈outside) := by
  refine ⟨?_,?_,?_,?_⟩ <;> (set_option maxRecDepth 10000 in decide +kernel)

/-- An outside edge forces its two endpoints to split the six vertices in the
union of the centre neighbourhoods into disjoint triples. -/
theorem partition (K : SimpleGraph V) [DecidableRel K.Adj] {R : Finset Pair}
    (sub : R⊆free 4) (size : R.card=12) (code : ordered K=fixed 4∪R)
    (degrees : ∀ i : V,i.val<9 → K.degree i≤4)
    (tri : ∀ i j k,K.Adj i j → K.Adj i k → ¬K.Adj j k)
    {r s : V} (rm : r∈outside) (sm : s∈outside) (rs : K.Adj r s) :
    let P := (K.neighborFinset r).erase s
    let Q := (K.neighborFinset s).erase r
    P.card=3 ∧ Q.card=3 ∧ Disjoint P Q ∧ P∪Q=six := by
  classical
  let O := R∩outerPairs
  let P := (K.neighborFinset r).erase s
  let Q := (K.neighborFinset s).erase r
  obtain ⟨small,full⟩ := FourCommonBudget22.single K sub size code degrees
  have orient {i j : V} (out : i∈outside ∨ j∈outside) (lt : i<j) (edge : K.Adj i j) : (i,j)∈R := by
    have h : (i,j)∈ordered K := mem_filter.mpr ⟨mem_univ _,lt,edge⟩
    exact (mem_union.mp (code ▸ h)).resolve_left (fun z => out.elim (coordinates.2.1 _ z).1 (coordinates.2.1 _ z).2)
  have pair {i j : V} (im : i∈outside) (jm : j∈outside) (ij : K.Adj i j) :
      (i,j)∈O ∨ (j,i)∈O := by
    rcases lt_or_gt_of_ne ij.ne with lt|gt
    · exact Or.inl (mem_inter.mpr ⟨orient (Or.inl im) lt ij,coordinates.1 _ im _ jm lt⟩)
    · exact Or.inr (mem_inter.mpr ⟨orient (Or.inl jm) gt ij.symm,coordinates.1 _ jm _ im gt⟩)
  have pos : O.Nonempty := (pair rm sm rs).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  have all := (full pos).2
  obtain ⟨z,single⟩ := card_eq_one.mp (show O.card=1 by have := card_pos.mpr pos; change O.card≤1 at small; omega)
  have localize {i j : V} (im : i∈outside) (jm : j∈outside) (edge : K.Adj i j) :
      (K.neighborFinset i).erase j⊆six := by
    intro k hk
    obtain ⟨ne,km⟩ := mem_erase.mp hk
    have ik := (K.mem_neighborFinset i k).mp km
    have loc : k∈six ∨ k∈outside := by
      rcases lt_or_gt_of_ne ik.ne with lt|gt
      · exact coordinates.2.2.2 _ (sub (orient (Or.inl im) lt ik))
      · exact coordinates.2.2.1 _ (sub (orient (Or.inr im) gt ik.symm))
    apply loc.resolve_right
    intro ko
    have unoriented {p q : V} (h : (p,q)∈O ∨ (q,p)∈O) : s(p,q)=s(z.1,z.2) := by
      rcases h with h|h
      · obtain rfl := mem_singleton.mp (single ▸ h); rfl
      · obtain rfl := mem_singleton.mp (single ▸ h); exact Sym2.eq_swap
    have equal := (unoriented (pair im ko ik)).trans (unoriented (pair im jm edge)).symm
    rcases Sym2.eq_iff.mp equal with ⟨_,eq⟩|⟨_,eq⟩
    · exact ne eq
    · exact ik.ne eq.symm
  have pc : P.card=3 := by
    rw [show P=(K.neighborFinset r).erase s from rfl,card_erase_of_mem ((K.mem_neighborFinset _ _).mpr rs),K.card_neighborFinset_eq_degree,all r rm]
  have qc : Q.card=3 := by
    rw [show Q=(K.neighborFinset s).erase r from rfl,card_erase_of_mem ((K.mem_neighborFinset _ _).mpr rs.symm),K.card_neighborFinset_eq_degree,all s sm]
  have dis : Disjoint P Q := Finset.disjoint_left.mpr (fun k h j => tri r s k rs
    ((K.mem_neighborFinset _ _).mp (mem_erase.mp h).2) ((K.mem_neighborFinset _ _).mp (mem_erase.mp j).2))
  refine ⟨pc,qc,dis,eq_of_subset_of_card_le (union_subset (localize rm sm rs) (localize sm rm rs.symm)) ?_⟩
  change six.card≤(P∪Q).card
  rw [card_union_of_disjoint dis,pc,qc]; decide

#print axioms partition
end Erdos23AdjacentNine.FourCommonEdge22
