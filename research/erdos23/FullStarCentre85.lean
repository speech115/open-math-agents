import MatchedExterior85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullStarCentre85
open FiveTotals16 (edgesOn)
open private mask Independent neighbor_independent mask_disjoint from AdjacentNine
open private crosses from SixBipartition16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Each wing neighbour of the centre misses the three leaves. It must
therefore use at least two of the seven internal wing edges. If three
wing vertices meet the centre, one leaf needs all seven other wings. -/
theorem centre (D W : Finset V) (dc : D.card=6) (tri : G.CliqueFree 3)
    (we : edgesOn G W=7) (row : ∀ w∈W,8=3+(mask G W w).card+(mask G D w).card)
    (small : ∀ x∈D,(mask G W x).card≤7) (total : (∑ x∈D,(mask G W x).card)=36)
    {c : V} (cm : c∈D) (rc : (mask G D c).card=3) :
    (mask G W c).card≤3 ∧ ((mask G W c).card=3 → ∃ l∈mask G D c,(mask G W l).card=7) := by
  classical
  let T := mask G W c
  let J := mask G D c
  let h := fun x => (mask G W x).card
  have tw : T⊆W := inter_subset_right
  have jd : J⊆D := inter_subset_right
  have ind : Independent G T := fun i hi j hj => neighbor_independent G tri c i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have cost (w) (wm : w∈T) : 2≤(mask G W w).card := by
    have dis := mask_disjoint G tri D ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1)
    have sub : mask G D w⊆D\J := fun x xm => mem_sdiff.mpr ⟨(mem_inter.mp xm).2,fun xj => Finset.disjoint_left.mp dis xj xm⟩
    have cap := card_le_card sub
    rw [card_sdiff_of_subset jd,dc,show J.card=3 from rc] at cap
    have := row w (tw wm)
    omega
  have charge := sum_le_sum (s:=T) cost
  rw [sum_const,Nat.nsmul_eq_mul] at charge
  have cross := sum_congr (s₁:=T) rfl (fun w wm => congrArg card (crosses G T (W\T) ind w wm))
  rw [union_sdiff_of_subset tw] at cross
  rw [cross] at charge
  have eff := PairTransversal15.edge_union G (W\T) T disjoint_sdiff_self_right.symm
  rw [(union_comm _ _).trans (union_sdiff_of_subset tw),we] at eff
  change T.card≤3 ∧ (h c=3 → ∃ l∈J,h l=7)
  refine ⟨by omega,?_⟩
  intro hc
  by_contra! missing
  have jp : J⊆D.erase c := fun l lm => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp lm).1).ne.symm,jd lm⟩
  have rest := sum_le_sum (s:=D.erase c\J) (fun x xm => small x (mem_of_mem_erase (mem_sdiff.mp xm).1))
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset jp,card_erase_of_mem cm,dc,show J.card=3 from rc] at rest
  have ub := sum_le_sum (s:=J) (f:=h) (g:=fun _ => 6) (by
    intro l lm
    have mx : h l≤7 := small l (jd lm)
    have := missing l lm
    omega)
  rw [sum_const,Nat.nsmul_eq_mul,show J.card=3 from rc] at ub
  have s := sum_sdiff (f:=h) jp
  have v := add_sum_erase D h cm
  change (∑ x∈D.erase c\J,h x)≤_ at rest
  change (∑ x∈D,h x)=36 at total
  omega

#print axioms centre
end Erdos23AdjacentNine.FullStarCentre85
