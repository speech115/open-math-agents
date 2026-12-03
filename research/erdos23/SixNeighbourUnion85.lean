import RowBound85

/-! Counting the degree sum on the vertices unseen by an independent six-set. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixNeighbourUnion85
open private N totalDeficit from Deficit85
open private Independent mask neighbor_independent internal_sum from AdjacentNine
open private ind_union from FiveAvoid85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In any obstruction at this edge count and degree cap, every independent
six-set has at least twelve distinct neighbours. -/
theorem twelve_neighbours_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34)
    (A : Finset V) (size : A.card=6) (ind : ∀ a∈A,∀ b∈A,¬G.Adj a b) :
    12≤(A.biUnion (fun x => G.neighborFinset x)).card := by
  classical
  let U := A.biUnion (N G)
  let R := (A∪U)ᶜ
  have outside (x) (xr : x∈R) : x∉A ∧ x∉U := by
    simpa only [R,mem_compl,mem_union,not_or] using xr
  have clear (a) (am : a∈A) (x) (xr : x∈R) : ¬G.Adj a x := fun h =>
    (outside x xr).2 (mem_biUnion.mpr ⟨a,am,(G.mem_neighborFinset _ _).mpr h⟩)
  have alpha := (Nine85.independence_in_obstruction_85 G tri order mass cap bad).le
  have bound (v) : (mask G R v).card≤2 := by
    have ii : Independent G (mask G R v) := fun x xm y ym =>
      neighbor_independent G tri v x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
    have all := ind_union G A (mask G R v) ind ii (fun a am y ym => clear a am y (mem_inter.mp ym).2)
    have dis : Disjoint A (mask G R v) := Finset.disjoint_left.mpr fun x xm xt => (outside x (mem_inter.mp xt).2).1 xm
    have h := (show G.IsIndepSet (A∪mask G R v : Finset V) from fun _ xm _ ym _ => all _ xm _ ym).card_le_indepNum.trans alpha
    rw [card_union_of_disjoint dis,size] at h; omega
  have zero (a) (am : a∈A) : (mask G R a).card=0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun x xm => clear a am x (mem_inter.mp xm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1))
  have sum := internal_sum G R univ
  have rows (x : V) : (mask G univ x).card=G.degree x := by simp [mask]
  simp_rw [rows] at sum
  have split := sum_add_sum_compl A (fun v => (mask G R v).card)
  rw [sum_congr rfl zero,sum_const_zero,zero_add] at split
  have maxSum := sum_le_sum (s:=Aᶜ) (fun x _ => bound x)
  rw [sum_const,Nat.nsmul_eq_mul,card_compl,order,size] at maxSum
  have deficit := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (subset_univ R)
  rw [totalDeficit G order mass cap] at deficit
  have degrees := sum_congr (s₁:=R) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at degrees
  have cardR : R.card=22-(A∪U).card := by rw [show R=(A∪U)ᶜ from rfl,card_compl,order]
  have lim := card_union_le A U
  change 12≤U.card
  omega

#print axioms twelve_neighbours_85
end Erdos23AdjacentNine.SixNeighbourUnion85
