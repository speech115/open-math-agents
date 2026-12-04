import ExteriorMatching85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MatchedExterior85
open FiveTotals16 (edgesOn)
open private N from Deficit85
open private mask mask_add mask_disjoint Independent internal_sum FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Without a star centre, two disjoint edges give four vertices of
which any common neighbour can see at most two. -/
theorem four_set (D : Finset V) (tri : G.CliqueFree 3) (pos : 0<edgesOn G D)
    (no : ¬∃ c∈D,Independent G (D.erase c)) :
    ∃ S⊆D,S.card=4 ∧ ∀ w,(mask G S w).card≤2 := by
  classical
  have fail := (mt (ExteriorMatching85.star_of_meeting G D tri pos)) no
  push Not at fail
  obtain ⟨i,j,k,l,im,jm,km,lm,ij,kl,ik,il,jk,jl⟩ := fail
  let P : Finset V := {i,j}
  let Q : Finset V := {k,l}
  have dis : Disjoint P Q := by simp [P,Q,ik.symm,il.symm,jk.symm,jl.symm]
  have sub : P∪Q⊆D := union_subset (insert_subset im (singleton_subset_iff.mpr jm)) (insert_subset km (singleton_subset_iff.mpr lm))
  have one (w x y : V) (xy : G.Adj x y) : (mask G {x,y} w).card≤1 := by
    by_cases xw : x∈N G w
    · have yw : y∉N G w := fun m => Finset.disjoint_left.mp (mask_disjoint G tri univ xy)
          (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xw).symm,mem_univ w⟩)
          (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm,mem_univ w⟩)
      simp [mask,xw,yw]
    · exact (card_le_card (show mask G {x,y} w⊆{y} from fun z zm => by
        rcases mem_insert.mp (mem_inter.mp zm).2 with rfl|h
        · exact (xw (mem_inter.mp zm).1).elim
        · exact h)).trans_eq (card_singleton _)
  refine ⟨P∪Q,sub,?_,fun w => ?_⟩
  · rw [card_union_of_disjoint dis]; simp [P,Q,ij.ne,kl.ne]
  · rw [mask_add G w P Q dis]
    have hp : (mask G P w).card≤1 := one w i j ij
    have hq : (mask G Q w).card≤1 := one w k l kl
    omega

/-- Thirty-six contacts exhaust the four matching ends' twenty contacts
and the remaining two rows' sixteen. All exterior edges therefore lie
on the four ends. -/
theorem tight_rows (D W S : Finset V) (dc : D.card=6) (wc : W.card=10)
    (cap : ∀ x,G.degree x≤8) (sub : S⊆D) (sc : S.card=4)
    (two : ∀ w,(mask G S w).card≤2)
    (part : ∀ x∈D,G.degree x=(mask G W x).card+(mask G D x).card)
    (total : (∑ x∈D,(mask G W x).card)=36) :
    (∀ w∈W,(mask G S w).card=2) ∧ (∀ x∈D\S,(mask G W x).card=8) ∧ edgesOn G D≤4 := by
  classical
  let Y := D\S
  have yc : Y.card=2 := by rw [show Y=D\S from rfl,card_sdiff_of_subset sub,dc,sc]
  have bound (x : V) : (mask G W x).card≤8 := (card_le_card (show mask G W x⊆N G x from inter_subset_left)).trans ((G.card_neighborFinset_eq_degree _).le.trans (cap x))
  have sy := sum_sdiff (f:=fun x => (mask G W x).card) sub
  rw [internal_sum G S W,total] at sy
  change (∑ x∈Y,(mask G W x).card)+(∑ w∈W,(mask G S w).card)=36 at sy
  have leY := sum_le_sum (s:=Y) (fun x _ => bound x)
  have leW := sum_le_sum (s:=W) (fun w _ => two w)
  have cY : (∑ _x∈Y,(8:ℕ))=16 := by simp [yc]
  have cW : (∑ _w∈W,(2:ℕ))=20 := by simp [wc]
  have ry := (sum_eq_sum_iff_of_le (s:=Y) (fun x _ => bound x)).mp (by omega)
  have rw' := (sum_eq_sum_iff_of_le (s:=W) (fun w _ => two w)).mp (by omega)
  refine ⟨rw',ry,?_⟩
  have empty (x) (xm : x∈Y) : (mask G D x).card=0 := by
    have := part x (mem_sdiff.mp xm).1
    have := cap x
    have := ry x xm
    omega
  have no (x) (xm : x∈D) : mask G Y x=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro y ym
    have m := mem_inter.mp ym
    have f := card_eq_zero.mp (empty y m.2)
    have seen : x∈mask G D y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m.1).symm,xm⟩
    simp [f] at seen)
  have ub := sum_le_sum (s:=S) (f:=fun x => (mask G D x).card) (g:=fun _ => 2) (by
    intro x xm
    have h := mask_add G x S Y disjoint_sdiff_self_right
    rw [union_sdiff_of_subset sub,no x (sub xm),card_empty,add_zero] at h
    exact h.trans_le (two x))
  rw [sum_const,Nat.nsmul_eq_mul,sc] at ub
  have sp := sum_sdiff (f:=fun x => (mask G D x).card) sub
  rw [sum_eq_zero (fun x xm => empty x xm),zero_add,show (∑ x∈D,(mask G D x).card)=2*edgesOn G D from FiveHighParts.induced_volume G D] at sp
  omega

#print axioms four_set
#print axioms tight_rows
end Erdos23AdjacentNine.MatchedExterior85
