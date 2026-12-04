import OddTripleCut85
import PairTransversal15
import SixteenEvenCut85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExteriorWingMove85
open TripleWing15
open FiveTotals16 (edgesOn)
open private N totalDeficit from Deficit85
open private mask Independent neighbor_independent from AdjacentNine
open private cross_count crosses from SixBipartition16
open private even_loss from Singleton85
open private zero_edges from SixteenEvenCut85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Move a degree-eight vertex with five exterior neighbours out of one
root neighbourhood. Its neighbourhood and the remaining exterior vertex
give a bipartition after the move. -/
theorem move_cut_of_le (A B D : Finset V) (tri : G.CliqueFree 3) (ab : Disjoint A B)
    (comp : D=(A∪B)ᶜ) (dc : D.card=6) (ia : Independent G A) (ib : Independent G B)
    (budget : (∑ x∈D,G.degree x)≤2*edgesOn G D+37)
    {w : V} (wa : w∈A) (full : G.degree w=8) (five : (mask G D w).card=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let P := mask G D w
  let E := insert w D
  have sub : P⊆D := inter_subset_right
  have we : w∉D := fun h => mem_compl.mp (comp ▸ h) (mem_union_left _ wa)
  have wb := Finset.disjoint_left.mp ab wa
  have rem : (D\P).card=1 := by rw [card_sdiff_of_subset sub,dc,show P.card=5 from five]
  obtain ⟨z,hz⟩ := card_eq_one.mp rem
  have ip : Independent G P := fun x hx y hy => neighbor_independent G tri w x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have xp (x) (hx : x∈E\P) : x=w ∨ x=z := by
    obtain ⟨xe,xp⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp xe with h|h
    · exact Or.inl h
    · exact Or.inr (mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨h,xp⟩))
  have zm : z∈D\P := hz ▸ mem_singleton_self z
  have wz : ¬G.Adj w z := fun h => (mem_sdiff.mp zm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,(mem_sdiff.mp zm).1⟩)
  have iq : Independent G (E\P) := by
    intro x hx y hy
    rcases xp x hx with rfl|rfl <;> rcases xp y hy with rfl|rfl
    · exact G.loopless.irrefl _
    · exact wz
    · exact fun h => wz h.symm
    · exact G.loopless.irrefl _
  have cover : E=((A.erase w)∪B)ᶜ := by
    ext x
    by_cases h : x=w
    · subst x; simp [E,wb]
    · simp [E,comp,h]
  have ps : P⊆E := sub.trans (subset_insert _ _)
  obtain ⟨c,h⟩ := WingCut15.flip G (A.erase w) B E P (ab.mono_left (erase_subset _ _)) cover ps
    (fun x hx y hy => ia x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) ib
  rw [cross_count G (E\P) P E disjoint_sdiff_self_right.symm
    ((union_comm _ _).trans (union_sdiff_of_subset ps)) iq ip] at h
  have eu := PairTransversal15.edge_union G D {w} (by simpa using we)
  have sing : edgesOn G {w}=0 := zero_edges G _ (by simp)
  rw [sing,sum_singleton,five,show D∪{w}=E by ext; simp [E]] at eu
  change lossOn G univ c+2*edgesOn G E≤∑ x∈insert w D,G.degree x at h
  rw [sum_insert we,full] at h
  obtain ⟨k,hk⟩ := even_loss G c
  exact ⟨c,by omega⟩

theorem move_cut (A B D : Finset V) (tri : G.CliqueFree 3) (ab : Disjoint A B)
    (comp : D=(A∪B)ᶜ) (dc : D.card=6) (ia : Independent G A) (ib : Independent G B)
    (budget : (∑ x∈D,G.degree x)=2*edgesOn G D+36)
    {w : V} (wa : w∈A) (full : G.degree w=8) (five : (mask G D w).card=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 :=
  move_cut_of_le G A B D tri ab comp dc ia ib (by omega) wa full five

/-- Distinct full vertices of an independent wing set each consume an
edge across the boundary of that set. -/
theorem full_contacts (W I : Finset V) (iw : I⊆W) (ind : Independent G I)
    (contact : ∀ w∈W,G.degree w=8 → 0<(mask G W w).card) :
    (I.filter fun w => G.degree w=8).card≤edgesOn G W := by
  classical
  let F := I.filter fun w => G.degree w=8
  have fi : F⊆I := filter_subset _ _
  have cover := union_sdiff_of_subset iw
  have crossRow (w) (wi : w∈I) : mask G W w=mask G (W\I) w := by
    simpa only [cover] using crosses G I (W\I) ind w wi
  have few := sum_le_sum (s:=F) (f:=fun _ => 1) (g:=fun w => (mask G (W\I) w).card) (by
    intro w wf
    rw [←crossRow w (fi wf)]
    exact contact w (iw (fi wf)) (mem_filter.mp wf).2)
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at few
  have sup := sum_le_sum_of_subset_of_nonneg (f:=fun w => (mask G (W\I) w).card) fi (fun _ _ _ => Nat.zero_le _)
  have eu := PairTransversal15.edge_union G (W\I) I disjoint_sdiff_self_right.symm
  rw [(union_comm _ _).trans cover] at eu
  change F.card≤edgesOn G W
  omega

/-- An independent row of eight wing neighbours cannot all be supplied:
every full neighbour needs a distinct edge incident to the row, while
the degree deficits outside the exterior pay for the other neighbours. -/
theorem seven_wing_neighbours (D W : Finset V) (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8) (dc : D.card=6)
    (sep : Disjoint W D) (evenW : ∀ w∈W,G.degree w%2=0)
    (budget : (∑ x∈D,G.degree x)=2*edgesOn G D+36)
    (wingEdges : edgesOn G W+edgesOn G D=10)
    (contact : ∀ w∈W,G.degree w=8 → 0<(mask G W w).card)
    (x : V) : (mask G W x).card≤7 := by
  classical
  let I := mask G W x
  let F := I.filter fun w => G.degree w=8
  have iw : I⊆W := inter_subset_right
  have fi : F⊆I := filter_subset _ _
  have ind : Independent G I := fun i hi j hj => neighbor_independent G tri x i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have upper := (card_le_card (show I⊆N G x from inter_subset_left)).trans ((G.card_neighborFinset_eq_degree x).le.trans (cap x))
  change I.card≤7
  by_contra! large
  have ic : I.card=8 := by omega
  have fc : F.card≤edgesOn G W := full_contacts G W I iw ind contact
  have deficit := totalDeficit G order mass cap
  have separate : Disjoint D (I\F) := sep.symm.mono_right (sdiff_subset.trans iw)
  have used := sum_le_sum_of_subset_of_nonneg (f:=fun v => 8-G.degree v) (subset_univ (D∪(I\F))) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union separate,deficit] at used
  have outside := sum_le_sum (s:=I\F) (f:=fun _ => 2) (g:=fun w => 8-G.degree w) (by
    intro w wm
    obtain ⟨wi,wf⟩ := mem_sdiff.mp wm
    have off : G.degree w≠8 := fun eq => wf (mem_filter.mpr ⟨wi,eq⟩)
    have ev := evenW w (iw wi)
    have bound := cap w
    omega)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset fi,ic] at outside
  have inside := sum_congr (s₁:=D) rfl (fun w _ => Nat.sub_add_cancel (cap w))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,dc,budget] at inside
  omega

#print axioms move_cut_of_le
#print axioms move_cut
#print axioms full_contacts
#print axioms seven_wing_neighbours
end Erdos23AdjacentNine.ExteriorWingMove85
