import OuterRows15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.WingsTogether15
open TripleWing15 OuterRows15
open FiveTotals16 (edgesOn)
open private N from Deficit85
open private mask mask_add neighbor_independent internal_sum general_cut FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
include K

/-- Colour both wings together. The cut captures thirty edges to the
two triple classes and every edge from the residual set to the wings.
The six residual vertices have total degree at least 42. -/
theorem cut_bound : lossOn G univ (fun x => decide (x∈wings G a b))≤26+4*edgesOn G (outer G a b) := by
  classical
  let D := outer G a b
  let W := wings G a b
  have swap : outer G b a=D := by simp only [D,outer,union_comm (N G b) (N G a)]
  have sideRow {u v w : V} (S : Side G u v) (ww : w∈wing G u v) :
      (N G w\wings G u v).card=3+(mask G (outer G u v) w).card := by
    have emp : mask G (wing G u v) w=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro j m
      exact neighbor_independent G K.sat.prop u w j (mem_sdiff.mp ww).1 (mem_sdiff.mp (mem_inter.mp m).2).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
    have row : N G w∩wings G u v=mask G (wing G v u) w := by
      change N G w∩(wing G u v∪wing G v u)=_
      rw [inter_union_distrib_left,show N G w∩wing G u v=∅ from emp,empty_union]; rfl
    have h := card_sdiff_add_card_inter (N G w) (wings G u v)
    rw [row,G.card_neighborFinset_eq_degree,S.wingDegree w ww] at h; omega
  have row (x) (xw : x∈W) : (N G x\W).card=3+(mask G D x).card := by
    rcases mem_union.mp xw with l|r
    · exact sideRow (left G K) l
    · have h := sideRow (right G K) r
      rw [swap,show wings G b a=W from union_comm _ _] at h; exact h
  have cut := general_cut G W
  rw [sum_congr (s₁:=W) rfl row,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    show W.card=10 from ten G K,internal_sum G W D,K.mass] at cut
  have part (v) (vd : v∈D) : G.degree v=(mask G W v).card+(mask G D v).card := by
    have h := (left G K).outerDegree v vd
    rw [←mask_add G v _ _ (separated G K)] at h; exact h
  have inside := sum_congr (s₁:=D) rfl part
  rw [sum_add_distrib,show (∑ v∈D,(mask G D v).card)=2*edgesOn G D from FiveHighParts.induced_volume G D] at inside
  have global := sum_add_sum_compl D (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges,K.mass] at global
  have hi := sum_le_sum (s:=Dᶜ) (fun x _ => K.cap x)
  rw [sum_const,Nat.nsmul_eq_mul,card_compl,K.order,show D.card=6 from six G K] at hi
  change lossOn G univ (fun x => decide (x∈W))≤26+4*edgesOn G D
  omega

theorem three_edges : 3≤edgesOn G (outer G a b) := by
  have bound := cut_bound G K
  by_contra! h
  exact K.bad ⟨fun x => decide (x∈wings G a b),by omega⟩

#print axioms cut_bound
#print axioms three_edges
end Erdos23AdjacentNine.WingsTogether15
