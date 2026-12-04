import SixCoreOrbit16

/-! For each five-vertex prefix and last row, a proposed cut is checked
against the actual adjacency matrix. A triangle is allowed as a rejection
witness, so only triangle-free inputs need to meet the cut bound. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.SixOuterCut85
open SixCoreShapes16 (Label)
open SixOrbitCheck16 (Matrix word grow volume)
open FiveTotals16 (edgesOn)
open private Independent mask neighbor_independent FiveHighParts.induced_volume from AdjacentNine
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

/-- Candidate label orders for the five-cycles occurring in the extensions. -/
private def cycleRow : Fin 5 → Fin 5 → Label :=
  ![![0,3,2,1,4],![0,1,2,5,3],![0,2,1,5,4],![0,1,2,5,4],![0,2,1,3,5]]

private theorem cycle_inj : ∀ t,Function.Injective (cycleRow t) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem certificates (k : Fin 14) : ∀ r : Fin 32,
    let b := grow 5 (word 5 k) r
    let T := side k r
    let q := across b T
    (volume b=2*q ∧ ∀ i j,b i j=true → (i∈T ↔ j∉T)) ∨
      (volume b≤2*q+2 ∧ ∃ t,∀ i : Fin 5,b (cycleRow t i) (cycleRow t (i+1))=true) ∨
      ∃ i j h : Label,b i j=true ∧ b j h=true ∧ b h i=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A six-vertex triangle-free graph has a cut crossing every edge, or a
five-cycle and a cut crossing all but at most one edge. -/
theorem cut_or_pentagon (D : Finset V) (dc : D.card=6) (tri : G.CliqueFree 3) :
    ∃ P⊆D,
      (edgesOn G D=∑ x∈P,(mask G (D\P) x).card) ∧ Independent G P ∧ Independent G (D\P) ∨
      (edgesOn G D≤(∑ x∈P,(mask G (D\P) x).card)+1) ∧
        ∃ g : Fin 5 ↪ V,univ.map g⊆D ∧ ∀ i,G.Adj (g i) (g (i+1)) := by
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
  refine ⟨P,sub,?_⟩
  rcases cert with ⟨allEdges,proper⟩|⟨almost,t,walk⟩|⟨i,j,h,ij,jh,hi⟩
  · change volume b=2*across b T at allEdges
    refine Or.inl ⟨by omega,?_,?_⟩
    · intro x xm y ym xy
      obtain ⟨i,it,rfl⟩ := mem_map.mp xm
      obtain ⟨j,jt,rfl⟩ := mem_map.mp ym
      exact ((proper i j ((adj i j).mp xy)).mp it) jt
    · intro x xm y ym xy
      obtain ⟨i,it,rfl⟩ := mem_map.mp (comp.symm ▸ xm)
      obtain ⟨j,jt,rfl⟩ := mem_map.mp (comp.symm ▸ ym)
      exact mem_compl.mp it ((proper i j ((adj i j).mp xy)).mpr (mem_compl.mp jt))
  · change volume b≤2*across b T+2 at almost
    let g := (⟨cycleRow t,cycle_inj t⟩ : Fin 5 ↪ Label).trans f
    refine Or.inr ⟨by omega,g,?_,fun i => (adj _ _).mpr (walk i)⟩
    intro x xm
    obtain ⟨i,_,rfl⟩ := mem_map.mp xm
    exact cov ▸ mem_map_of_mem f (mem_univ (cycleRow t i))
  · exact False.elim (neighbor_independent G tri (f i) (f j) (f h)
      ((G.mem_neighborFinset _ _).mpr ((adj i j).mpr ij))
      ((G.mem_neighborFinset _ _).mpr ((adj h i).mpr hi).symm) ((adj j h).mpr jh))

/-- On six triangle-free vertices some cut crosses all the edges or at least four. -/
theorem cut_four (D : Finset V) (dc : D.card=6) (tri : G.CliqueFree 3) :
    ∃ P⊆D,min 4 (edgesOn G D)≤∑ x∈P,(mask G (D\P) x).card := by
  classical
  obtain ⟨P,sub,allEdges|⟨almost,g,subg,cycle⟩⟩ := cut_or_pentagon G D dc tri
  · exact ⟨P,sub,by have := allEdges.1; omega⟩
  · have lower (i : Fin 5) : 2≤(mask G D (g i)).card := by
      have right := cycle i
      have left := cycle (i-1)
      rw [sub_add_cancel] at left
      have mem (j : Fin 5) := subg (mem_map_of_mem g (mem_univ j))
      have ne : ∀ j : Fin 5,j-1≠j+1 := by decide
      have pair : ({g (i-1),g (i+1)} : Finset V)⊆mask G D (g i) := insert_subset
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr left.symm,mem _⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr right,mem _⟩))
      simpa only [card_pair (g.injective.ne (ne i))] using card_le_card pair
    have ten := sum_le_sum (s:=univ) (fun i _ => lower i)
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at ten
    have bound := sum_le_sum_of_subset_of_nonneg (f:=fun v => (mask G D v).card) subg (fun _ _ _ => Nat.zero_le _)
    rw [sum_map] at bound
    have vol := FiveHighParts.induced_volume G D
    change (∑ x∈D,(mask G D x).card)=2*edgesOn G D at vol
    exact ⟨P,sub,by omega⟩

#print axioms cut_or_pentagon
#print axioms cut_four
end Erdos23AdjacentNine.SixOuterCut85
