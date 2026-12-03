import SingletonTreeBudget15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixWeightedCount15
open SixClasses15
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S symN from Deficit85
open private mask mask_add volume_peel general_cut FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Adding copies of a single open neighbourhood adds only cross edges. -/
theorem add_class (B T : Finset V) (a : V) (sep : Disjoint B T) (rows : T⊆twins G a) :
    edgesOn G (B∪T)=edgesOn G B+T.card*(mask G B a).card := by
  classical
  have no {x} (xm : x∈T) : mask G T x=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro y ym
    have vx : N G x=N G a := (mem_filter.mp (rows xm)).2
    have vy : N G y=N G a := (mem_filter.mp (rows (mem_inter.mp ym).2)).2
    have yx := symN G (mem_inter.mp ym).1
    exact G.irrefl ((G.mem_neighborFinset _ _).mp ((vy.trans vx.symm) ▸ yx)))
  have vol : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  rw [sum_congr rfl (fun x xm => (congrArg card (no xm)).trans card_empty),sum_const_zero] at vol
  have h := PairTransversal15.edge_union G B T sep
  have step (x) (xm : x∈T) : (mask G B x).card=(mask G B a).card := by
    change (N G x∩B).card=(N G a∩B).card
    rw [show N G x=N G a from (mem_filter.mp (rows xm)).2]
  rw [sum_congr rfl step,sum_const,Nat.nsmul_eq_mul] at h
  omega

variable {p : V} (K : Case G p)
include K

/-- Cutting all ten vertices of the five double classes from their
complement forces at least two edges among the five representatives. -/
theorem pair_floor (B : Finset V) (bc : B.card=10) (bs : B⊆repeated G)
    (k : ℕ) (quad : edgesOn G B=4*k) : 2≤k := by
  classical
  have split := sum_congr (s₁:=B) rfl (fun x (_ : x∈B) => card_sdiff_add_card_inter (N G x) B)
  rw [sum_add_distrib] at split
  have vol : (∑ x∈B,(N G x∩B).card)=2*edgesOn G B := FiveHighParts.induced_volume G B
  rw [vol,quad,sum_congr (s₁:=B) rfl (fun x xm => (G.card_neighborFinset_eq_degree x).trans (repeated_full G K (bs xm))),
    sum_const,Nat.nsmul_eq_mul,bc] at split
  have cut := general_cut G B
  rw [K.mass] at cut
  have fail : ¬lossOn G univ (fun x => decide (x∈B))≤34 := fun hc => K.bad ⟨_,hc⟩
  change (∑ x∈B,(G.neighborFinset x\B).card)+2*(4*k)=10*8 at split
  omega

theorem singleton_balance : edgesOn G (repeated G)=edgesOn G (S G)+19 := by
  classical
  let P := repeated G
  have pc : P.card=13 := (counts G K).1
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  have peel := volume_peel G (S G) P disjoint_compl_right
  rw [show S G∪P=univ from union_compl _,vol P,vol (S G)] at peel
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,K.mass] at peel
  rw [sum_congr (s₁:=P) rfl (fun x xm => repeated_full G K xm),sum_const,Nat.nsmul_eq_mul,pc] at peel
  change edgesOn G P=edgesOn G (S G)+19
  omega

/-- k counts pair-to-pair edges in a transversal; d counts the double
classes adjacent to the triple. -/
theorem budgets {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (cover : R.image (N G)=(repeated G\twins G a).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    let d := (mask G R a).card
    let k := edgesOn G R
    2≤k ∧ 5+d≤edgesOn G (S G) ∧ edgesOn G (S G)+19=4*k+6*d := by
  classical
  let P := repeated G
  let T := twins G a
  let B := P\T
  intro d k
  have ts : T⊆P := by
    intro x xm
    change x∈twins G a at xm
    rw [FiveTripleClasses15.repeated_fibre G ar] at xm
    exact (mem_filter.mp xm).1
  have bc : B.card=10 := by rw [card_sdiff_of_subset ts,show P.card=13 from (counts G K).1,ta]
  have dis : Disjoint B T := sdiff_disjoint
  have whole : B∪T=P := sdiff_union_of_subset ts
  obtain ⟨quad,twice⟩ := PairTransversal15.doubling G B R cover inj (PairTransversal15.remaining_doubles G K ar ta)
  have empty {u} (miss : u∉N G a) : mask G T u=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro y m
    exact miss ((mem_filter.mp (mem_inter.mp m).2).2 ▸ symN G (mem_inter.mp m).1))
  have flat {u} (miss : u∉N G a) : (mask G P u).card=2*(mask G R u).card := by
    have h := mask_add G u B T dis
    rw [whole,empty miss,card_empty,add_zero,twice] at h
    exact h
  have self : a∉N G a := fun m => G.irrefl ((G.mem_neighborFinset _ _).mp m)
  have bound := SingletonTreeBudget15.singleton_budget G K ar d (flat self) (fun u miss => ⟨_,flat miss⟩)
  have weighted := add_class G B T a dis Subset.rfl
  rw [whole,quad,ta,twice] at weighted
  have bal := singleton_balance G K
  change edgesOn G P=edgesOn G (S G)+19 at bal
  change edgesOn G P=4*k+3*(2*d) at weighted
  exact ⟨pair_floor G K B bc sdiff_subset k quad,bound,by omega⟩

#print axioms pair_floor
#print axioms singleton_balance
#print axioms budgets
end Erdos23AdjacentNine.SixWeightedCount15
