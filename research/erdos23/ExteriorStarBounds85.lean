import ExteriorMatching85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExteriorStarBounds85
open FiveTotals16 (edgesOn)
open private N totalDeficit from Deficit85
open private mask mask_disjoint Independent neighbor_independent shift_into from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A vertex outside an eighteen-loss cut has at least half of its
neighbours on the other side whenever seventeen losses are impossible. -/
theorem stable (W : Finset V) (cost : lossOn G univ (fun x => decide (x∈W))=36)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) {c : V} (off : c∉W) :
    G.degree c≤2*(mask G W c).card := by
  classical
  have ind : Independent G {c} := by
    intro x xm y ym; rw [mem_singleton.mp xm,mem_singleton.mp ym]; exact G.loopless.irrefl _
  have shift := shift_into G W {c} (disjoint_singleton_right.mpr off) ind
  have fail := not_exists.mp bad (fun x => decide (x∈W∪{c}))
  rw [cost,sum_singleton,sum_singleton] at shift
  omega

/-- An exterior with degree sum 43 uses five of the six degree deficits.
An eight-neighbour wing row would require at least seven full wing
vertices, but there are only six internal wing edges to serve them. -/
theorem seven (D W : Finset V) (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8) (dc : D.card=6)
    (sep : Disjoint W D) (degrees : (∑ x∈D,G.degree x)=43) (we : edgesOn G W=6)
    (contact : ∀ w∈W,G.degree w=8 → 0<(mask G W w).card) (x : V) :
    (mask G W x).card≤7 := by
  classical
  let I := mask G W x
  let F := I.filter fun w => G.degree w=8
  have iw : I⊆W := inter_subset_right
  have fi : F⊆I := filter_subset _ _
  have ind : Independent G I := fun i hi j hj => neighbor_independent G tri x i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have count : F.card≤edgesOn G W := ExteriorWingMove85.full_contacts G W I iw ind contact
  have delta := totalDeficit G order mass cap
  have sep' : Disjoint D (I\F) := sep.symm.mono_right (sdiff_subset.trans iw)
  have used := sum_le_sum_of_subset_of_nonneg (f:=fun v => 8-G.degree v)
    (subset_univ (D∪(I\F))) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union sep',delta] at used
  have inner := sum_congr (s₁:=D) rfl (fun w _ => Nat.sub_add_cancel (cap w))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,dc,degrees] at inner
  have outside := sum_le_sum (s:=I\F) (f:=fun _ => 1) (g:=fun w => 8-G.degree w) (by
    intro w wm
    obtain ⟨wi,wf⟩ := mem_sdiff.mp wm
    have off : G.degree w≠8 := fun eq => wf (mem_filter.mpr ⟨wi,eq⟩)
    have := cap w
    omega)
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,card_sdiff_of_subset fi] at outside
  change I.card≤7
  omega

/-- The three leaves of a centred exterior with 37 contacts include a
seven-contact row; the centre itself has exactly three contacts. -/
theorem leaf (D W : Finset V) (dc : D.card=6) (wc : W.card=10) (tri : G.CliqueFree 3)
    (rows : ∀ x∈D,(mask G W x).card≤7) (total : (∑ x∈D,(mask G W x).card)=37)
    {c : V} (cm : c∈D) (rc : (mask G D c).card=3) (lower : 3≤(mask G W c).card) :
    (mask G W c).card=3 ∧ ∃ l∈mask G D c,(mask G W l).card=7 := by
  classical
  let h := fun x => (mask G W x).card
  let J := mask G D c
  let P := D.erase c
  have jp : J⊆P := by
    intro j jm
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).ne.symm,(mem_inter.mp jm).2⟩
  have isolates := sum_le_sum (s:=P\J) (fun x xm => rows x (mem_of_mem_erase (mem_sdiff.mp xm).1))
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset jp,show P.card=5 by simp [P,cm,dc],show J.card=3 from rc] at isolates
  have pairs := sum_le_sum (s:=J) (f:=fun x => h c+h x) (g:=fun _ => 10) (by
    intro x xm
    have cx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
    rw [←wc,←card_union_of_disjoint (mask_disjoint G tri W cx)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right))
  rw [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,show J.card=3 from rc] at pairs
  have full := add_sum_erase D h cm
  have parts := sum_sdiff (f:=h) jp
  change (∑ x∈P\J,h x)≤_ at isolates
  change h c+(∑ x∈P,h x)=(∑ x∈D,h x) at full
  change (∑ x∈D,h x)=37 at total
  change 3≤h c at lower
  change h c=3 ∧ ∃ l∈J,h l=7
  refine ⟨by omega,?_⟩
  by_contra! missing
  have ub := sum_le_sum (s:=J) (f:=h) (g:=fun _ => 6) (by
    intro x xm
    have mx := rows x (mem_inter.mp xm).2
    change h x≤7 at mx
    have := missing x xm
    omega)
  rw [sum_const,Nat.nsmul_eq_mul,show J.card=3 from rc] at ub
  omega

#print axioms stable
#print axioms seven
#print axioms leaf
end Erdos23AdjacentNine.ExteriorStarBounds85
