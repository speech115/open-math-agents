import AdjacentHighCut22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ShortfallBudget22
open FiveTotals16 (edgesOn)
open ExteriorBalance22 (shortfall)
open private mask mask_add Independent FiveHighParts.induced_volume from AdjacentNine
open private DenseExterior85.zero from DenseExterior85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Every subset pays at most the total exterior shortfall below four. -/
theorem lower {B P : Finset V} (sub : P⊆B) :
    4*P.card≤(∑ x∈P,(mask G B x).card)+shortfall G B := by
  have localBound := sum_le_sum (s:=P) (fun x _ => show 4≤(mask G B x).card+(4-(mask G B x).card) by omega)
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at localBound
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun x => 4-(mask G B x).card) sub (fun _ _ _ => Nat.zero_le _)
  change _≤shortfall G B at total
  omega

theorem independent_of_zero {Z : Finset V} (zero : edgesOn G Z=0) : Independent G Z := by
  intro x hx y hy e
  have vol : (∑ i∈Z,(mask G Z i).card)=2*edgesOn G Z := FiveHighParts.induced_volume G Z
  have bound := single_le_sum (f:=fun i => (mask G Z i).card) (fun _ _ => Nat.zero_le _) hx
  have pos := card_pos.mpr (show (mask G Z x).Nonempty from ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hy⟩⟩)
  omega

/-- For an independent five-set X, split an independent row into P on X
and Q on the opposite shore Y. The budget includes the edges of Y
remaining after Q is deleted. -/
theorem mixed_budget {B X Y P Q : Finset V} (mass : edgesOn G B=22) (xc : X.card=5)
    (dis : Disjoint X Y) (cover : X∪Y=B) (ix : Independent G X)
    (px : P⊆X) (qy : Q⊆Y) (iq : Independent G Q) (avoid : ∀ i∈P,∀ j∈Q,¬G.Adj i j) :
    4*Q.card+edgesOn G (Y\Q)≤2+shortfall G B+Q.card*(5-P.card) := by
  classical
  have xb : X⊆B := cover ▸ subset_union_left
  have xq := dis.mono_right qy
  have vol := FiveSets23.independent_volume G B X xb ix
  have rest : B\X=Y := cover ▸ union_sdiff_cancel_left dis
  rw [rest,mass] at vol
  have qvol := FiveSets23.independent_volume G Y Q qy iq
  have both := lower G (show X∪Q⊆B from subset_trans (union_subset_union_right qy) cover.subset)
  rw [sum_union xq,card_union_of_disjoint xq,xc] at both
  have split := sum_congr (s₁:=Q) rfl (fun j (_ : j∈Q) => show
    (mask G B j).card=(mask G X j).card+(mask G Y j).card from cover ▸ mask_add G j X Y dis)
  rw [sum_add_distrib] at split
  have hi := sum_le_sum (s:=Q) (fun j jm => show (mask G X j).card≤(X\P).card from
    card_le_card (fun i h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun a => avoid i a j jm ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm⟩))
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset px,xc] at hi
  omega

/-- A six-set with at least two edges has at most one vertex whose
deletion removes all its edges. -/
theorem unique_cover {Y : Finset V} {p q : V} (pm : p∈Y)
    (two : 2≤edgesOn G Y) (ip : Independent G (Y.erase p)) (iq : Independent G (Y.erase q)) : p=q := by
  classical
  by_contra ne
  let I := Y.erase p
  have sp := FiveSets23.independent_volume G Y {p} (singleton_subset_iff.mpr pm)
    (fun x hx y hy => by obtain rfl := mem_singleton.mp hx; obtain rfl := mem_singleton.mp hy; exact G.loopless.irrefl _)
  have off : Y\{p}=I := by ext; simp [I,and_comm]
  rw [off,show edgesOn G I=0 from DenseExterior85.zero G _ ip,sum_singleton,zero_add] at sp
  have n := card_le_card (show mask G Y p⊆{q} by
    intro j h
    by_contra k
    exact iq p (mem_erase.mpr ⟨ne,pm⟩) j (mem_erase.mpr ⟨fun e => k (mem_singleton.mpr e),(mem_inter.mp h).2⟩)
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1))
  rw [card_singleton] at n
  omega

#print axioms lower
#print axioms mixed_budget
#print axioms unique_cover
end Erdos23AdjacentNine.ShortfallBudget22
