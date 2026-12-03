import SoleLedger15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.SoleCover15
open TripleWing15 OuterRows15
open private N from Deficit85
open private mask mask_add mask_disjoint neighbor_independent volume_union independent_zero internal_sum from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p s : V} (K : Config G a b p)
include K

/-- Among the eight wing neighbours of an isolated residual eight there
is a full vertex with no neighbour on either wing. Its five residual
neighbours form an independent set. -/
theorem five_independent (one : mask G (outer G a b) p={s}) :
    ∃ w∈wings G a b,G.degree w=8 ∧ (mask G (outer G a b) w).card=5 := by
  classical
  let D := outer G a b
  let W := wings G a b
  let J := D.filter fun x => G.degree x=7
  obtain ⟨_,bound,h,dh,hw⟩ := SoleLedger15.bounds G K one
  let X := N G h
  let M := W\X
  let Y := X.filter fun x => G.degree x=7
  let F := X\Y
  have yx : Y⊆X := filter_subset ..
  have xc : X.card=8 := (G.card_neighborFinset_eq_degree _).trans dh
  have fc : F.card=8-Y.card := by rw [show F=X\Y from rfl,card_sdiff_of_subset yx,xc]
  have sep : Disjoint Y J := (wings_disjoint G).mono (yx.trans hw) (filter_subset ..)
  have all7 : Y∪J⊆univ.filter (fun x => G.degree x=7) := by
    intro x m
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp m).elim (fun v => (mem_filter.mp v).2) (fun v => (mem_filter.mp v).2)⟩
  have total := (card_le_card all7).trans_eq (TripleTwo85.minimum_five_remaining_85 G K.sat K.order K.mass K.cap K.types p K.dp K.bad).2.2
  rw [card_union_of_disjoint sep] at total
  have full (x) (xf : x∈F) : G.degree x=8 := by
    have xp : x≠p := fun eq => Finset.disjoint_left.mp (wings_disjoint G) (hw (mem_sdiff.mp xf).1) (eq ▸ remote G K)
    exact (degrees G K xp).resolve_left (fun d => (mem_sdiff.mp xf).2 (mem_filter.mpr ⟨(mem_sdiff.mp xf).1,d⟩))
  have vol := volume_union G M X (show Disjoint M X from disjoint_sdiff_self_left)
  rw [show M∪X=W from sdiff_union_of_subset hw] at vol
  have wingsVol := volume_union G (wing G a b) (wing G b a) (separated G K)
  rw [independent_zero G _ (fun i hi j hj => neighbor_independent G K.sat.prop a i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1),
    independent_zero G _ (fun i hi j hj => neighbor_independent G K.sat.prop b i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1),internal_sum G (wing G b a) (wing G a b)] at wingsVol
  change (∑ x∈W,(mask G W x).card)=0+0+2*cross G _ _ at wingsVol
  have some : ∃ w∈F,mask G M w=∅ := by
    by_contra! all
    have lower := sum_le_sum (s:=F) (f:=fun _ => 1) (g:=fun x => (mask G M x).card) (fun x m => card_pos.mpr (all x m))
    rw [sum_const,Nat.nsmul_eq_mul,mul_one] at lower
    have up := sum_le_sum_of_subset_of_nonneg (f:=fun x => (mask G M x).card)
      (show F⊆X from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
    change cross G _ _≤4+J.card at bound
    omega
  obtain ⟨w,wf,empty⟩ := some
  have wx := (mem_sdiff.mp wf).1
  have ww := hw wx
  have inX : mask G X w=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro z zm; exact neighbor_independent G K.sat.prop h w z wx (mem_inter.mp zm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1))
  have nothing := mask_add G w M X (show Disjoint M X from disjoint_sdiff_self_left)
  rw [show M∪X=W from sdiff_union_of_subset hw,empty,inX,card_empty] at nothing
  have split := mask_add G w _ _ (separated G K)
  change (mask G W w).card=_ at split
  have rem : (mask G D w).card=5 := by
    rcases mem_union.mp ww with wl|wr
    · have e := (left G K).wingDegree w wl
      change G.degree w=3+_+(mask G D w).card at e
      rw [full w wf] at e; omega
    · have e := (right G K).wingDegree w wr
      rw [show outer G b a=D by simp only [D,outer,union_comm (N G b) (N G a)],full w wf] at e
      omega
  exact ⟨w,ww,full w wf,rem⟩

#print axioms five_independent
end Erdos23AdjacentNine.SoleCover15
