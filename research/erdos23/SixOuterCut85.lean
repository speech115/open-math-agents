import SixCoreOrbit16

/-! For each five-vertex prefix and last row, a proposed cut is checked
against the actual adjacency matrix. A triangle is allowed as a rejection
witness, so only triangle-free inputs need to meet the cut bound. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.SixOuterCut85
open SixCoreShapes16 (Label)
open SixOrbitCheck16 (Matrix word grow volume)
open FiveTotals16 (edgesOn)
open private mask neighbor_independent from AdjacentNine
open private right_volume from SixCoreOrbit16

private def cuts : Array (Array Nat) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
  #[1,1,2,1,5,5,6,5,9,9,10,9,13,13,14,13,17,17,18,17,21,21,22,21,25,25,26,25,29,29,30,29],
  #[1,1,6,1,6,1,6,6,9,9,14,9,14,9,14,14,17,17,22,17,22,17,22,22,25,25,30,25,30,25,30,30],
  #[1,1,14,1,14,1,14,14,14,1,14,14,14,14,14,14,17,17,30,17,30,17,30,30,30,17,30,30,30,30,30,30],
  #[3,3,3,3,5,5,3,3,10,3,10,3,12,5,10,3,19,19,19,19,21,21,19,19,26,19,26,19,28,21,26,19],
  #[5,5,10,3,5,5,5,5,10,5,10,10,5,5,10,5,21,21,26,19,21,21,21,21,26,21,26,26,21,21,26,21],
  #[3,3,3,3,12,3,3,3,12,3,3,3,12,12,12,3,19,19,19,19,28,19,19,19,28,19,19,19,28,28,28,19],
  #[1,1,30,1,30,1,30,30,30,1,30,30,30,30,30,30,30,1,30,30,30,30,30,30,30,30,30,30,30,30,30,30],
  #[3,3,3,3,5,5,3,3,26,3,26,3,28,5,26,3,26,3,26,3,28,5,26,3,26,26,26,26,28,28,26,26],
  #[5,5,26,3,5,5,5,5,26,5,26,26,5,5,26,5,26,5,26,26,5,5,26,5,26,26,26,26,26,5,26,26],
  #[3,3,3,3,28,3,3,3,28,3,3,3,28,13,28,3,28,3,3,3,28,28,22,3,28,28,28,3,28,28,28,28],
  #[3,3,3,3,28,3,3,3,28,3,3,3,28,28,28,3,28,3,3,3,28,28,28,3,28,28,28,3,28,28,28,28],
  #[3,3,3,3,28,3,3,3,28,3,3,3,28,28,28,3,28,3,3,3,28,28,28,3,28,28,28,3,28,28,28,28],
  #[3,3,3,3,5,5,7,7,10,11,10,11,28,5,7,7,20,21,26,3,20,21,7,7,24,11,26,11,28,21,26,7]]

private def side (k : Fin 14) (r : Fin 32) : Finset Label :=
  univ.filter fun i => ((cuts[k.val]?.getD #[])[r.val]?.getD 0).testBit i.val

private def across (b : Matrix) (P : Finset Label) : Nat :=
  ∑ i∈P,(Pᶜ.filter fun j => b i j).card

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem certificates (k : Fin 14) : ∀ r : Fin 32,
    let b := grow 5 (word 5 k) r
    let q := across b (side k r)
    volume b≤2*q ∨ 4≤q ∨ ∃ i j h : Label,b i j=true ∧ b j h=true ∧ b h i=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- On six triangle-free vertices some cut crosses all the edges or at least four. -/
theorem cut_four (D : Finset V) (dc : D.card=6) (tri : G.CliqueFree 3) :
    ∃ P⊆D,min 4 (edgesOn G D)≤∑ x∈P,(mask G (D\P) x).card := by
  classical
  obtain ⟨k,r,f,cov,adj⟩ := SixCoreOrbit16.five_and_one G D dc tri
  let b := grow 5 (word 5 k) r
  let T := side k r
  let P := T.map f
  have sub : P⊆D := cov ▸ map_subset_map.mpr (subset_univ _)
  have comp : Tᶜ.map f=D\P := by
    change Tᶜ.map f=D\T.map f
    rw [←cov, ←Finset.map_sdiff]; rfl
  have row (i : Label) : (Tᶜ.filter fun j => b i j).map f=mask G (D\P) (f i) := by
    ext x
    constructor
    · intro xm
      obtain ⟨j,jm,rfl⟩ := mem_map.mp xm
      obtain ⟨jt,hit⟩ := mem_filter.mp jm
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((adj i j).mpr hit),comp ▸ mem_map_of_mem _ jt⟩
    · intro xm
      obtain ⟨ix,xd⟩ := mem_inter.mp xm
      obtain ⟨j,jt,rfl⟩ := mem_map.mp (comp.symm ▸ xd)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨jt,(adj i j).mp ((G.mem_neighborFinset _ _).mp ix)⟩,rfl⟩
  have score : across b T=∑ x∈P,(mask G (D\P) x).card := by
    change _=∑ x∈T.map f,_
    rw [sum_map]
    exact sum_congr rfl fun i _ => (card_map ..).symm.trans (congrArg card (row i))
  have vol : volume b=2*edgesOn G D := right_volume G D f cov b (fun i j _ _ => adj i j)
  have cert := certificates k r
  change volume b≤2*across b T ∨ 4≤across b T ∨ _ at cert
  refine ⟨P,sub,?_⟩
  rcases cert with allEdges|four|⟨i,j,h,ij,jh,hi⟩
  · omega
  · omega
  · exact False.elim (neighbor_independent G tri (f i) (f j) (f h)
      ((G.mem_neighborFinset _ _).mpr ((adj i j).mpr ij))
      ((G.mem_neighborFinset _ _).mpr ((adj h i).mpr hi).symm) ((adj j h).mpr jh))

#print axioms cut_four
end Erdos23AdjacentNine.SixOuterCut85
