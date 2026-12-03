import OneTripleBudget14

/-! Quotient edge counts for the remaining multiplicity profile. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TriplePairRange14
open OneTriple14
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S symN from Deficit85
open private same_adj from FourCycleExcluded15
open private mask Independent independent_zero neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : Case G p)
include K

/-- For a subset of the six pair representatives, lifting to all the
vertices with those rows doubles its cardinality. -/
theorem lift_size {a} (ar : a∈repeated G) (ta : (twins G a).card=3) {R : Finset V}
    (cover : R.image (N G)=(repeated G\twins G a).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (q : Finset V) (sub : q⊆R) :
    ((repeated G\twins G a).filter fun v => N G v∈q.image (N G)).card=2*q.card := by
  classical
  let B := repeated G\twins G a
  have f := sum_card_fiberwise_eq_card_filter B (q.image (N G)) (N G)
  have m (Y) (ym : Y∈q.image (N G)) : (B.filter fun v => N G v=Y).card=2 :=
    remaining_doubles G K ar ta Y (cover ▸ image_subset_image sub ym)
  rw [sum_congr rfl m,sum_const,Nat.nsmul_eq_mul,card_image_of_injOn (inj.mono (show (q : Set V)⊆↑R from sub))] at f
  change _=(B.filter fun v => N G v∈q.image (N G)).card at f
  exact f.symm.trans (Nat.mul_comm _ _)

/-- Every vertex touches at most two pair classes outside the triple's
neighbourhood. Three such neighbours would lift, together with the
triple, to an independent set of nine vertices. -/
theorem far_degree {a} (ar : a∈repeated G) (ta : (twins G a).card=3) {R : Finset V}
    (cover : R.image (N G)=(repeated G\twins G a).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (x : V) : (mask G (R\N G a) x).card≤2 := by
  classical
  let q := mask G (R\N G a) x
  let T := twins G a
  let B := repeated G\T
  let Y := B.filter fun v => N G v∈q.image (N G)
  have yc : Y.card=2*q.card := lift_size G K ar ta cover inj q (fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).1)
  have loc {y} (ym : y∈Y) : y∈N G x ∧ y∉N G a := by
    obtain ⟨r,rq,eq⟩ := mem_image.mp (mem_filter.mp ym).2
    obtain ⟨rx,far⟩ := mem_inter.mp rq
    exact ⟨symN G (eq ▸ symN G rx),fun ya => (mem_sdiff.mp far).2 (symN G (eq.symm ▸ symN G ya))⟩
  have sep : Disjoint T Y := Finset.disjoint_left.mpr (fun _ tm ym => (mem_sdiff.mp (mem_filter.mp ym).1).2 tm)
  have ind : Independent G (T∪Y) := by
    intro v vm w wm vw
    rcases mem_union.mp vm with vt|vy <;> rcases mem_union.mp wm with wt|wy
    · exact ((same_adj G (mem_filter.mp vt).2 (mem_filter.mp wt).2).mp vw).ne rfl
    · exact (loc wy).2 ((mem_filter.mp vt).2 ▸ (G.mem_neighborFinset _ _).mpr vw)
    · exact (loc vy).2 ((mem_filter.mp wt).2 ▸ (G.mem_neighborFinset _ _).mpr vw.symm)
    · exact neighbor_independent G K.sat.prop x v w (loc vy).1 (loc wy).1 vw
  have lim := (show G.IsIndepSet (T∪Y : Finset V) from fun _ vm _ wm _ => ind _ vm _ wm).card_le_indepNum.trans
    (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass K.cap K.bad).le
  rw [card_union_of_disjoint sep,show T.card=3 from ta,yc] at lim
  change q.card≤2; omega

/-- The three entries are the number of pairs meeting the triple, the
number of edges among six pair representatives and the number of edges
among the seven singletons. Only five triples of counts can occur. -/
theorem five_budgets {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (cover : R.image (N G)=(repeated G\twins G a).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    let d := (mask G R a).card
    let k := edgesOn G R
    let s := edgesOn G (S G)
    (d=2 ∧ k=7 ∧ s=5) ∨ (d=2 ∧ k=8 ∧ s=9) ∨
    (d=3 ∧ k=6 ∧ s=7) ∨ (d=3 ∧ k=7 ∧ s=11) ∨ (d=4 ∧ k=5 ∧ s=9) := by
  classical
  intro d k s
  let B := repeated G\twins G a
  let A := mask G R a
  let C := R\N G a
  have ts : twins G a⊆repeated G := fun _ m => (mem_filter.mp (FiveTripleClasses15.repeated_fibre G ar ▸ m)).1
  have bc : B.card=12 := by
    rw [show B=repeated G\twins G a from rfl,card_sdiff_of_subset ts,(counts G K).1,ta]
  have rc : R.card=6 := by
    have y := lift_size G K ar ta cover inj R Subset.rfl
    have allv : B.filter (fun v => N G v∈R.image (N G))=B := filter_true_of_mem (fun _ m => cover ▸ mem_image_of_mem _ m)
    change (B.filter _).card=2*R.card at y
    rw [allv,bc] at y; omega
  have ca : C=R\A := by ext v; simp [C,A,mask]
  have asub : A⊆R := inter_subset_right
  have cc : C.card+d=6 := by rw [ca,card_sdiff_of_subset asub]; change R.card-A.card+A.card=6; have := card_le_card asub; omega
  have da := lift_size G K ar ta cover inj A asub
  have le : (B.filter (fun v => N G v∈A.image (N G)))⊆N G a := by
    intro v h
    obtain ⟨r,rm,eq⟩ := mem_image.mp (mem_filter.mp h).2
    exact symN G (eq ▸ symN G (mem_inter.mp rm).1)
  have top := card_le_card le
  change (B.filter _).card=2*d at da
  rw [da,G.card_neighborFinset_eq_degree,repeated_full G K ar] at top
  have far (x) : (mask G C x).card≤2 := far_degree G K ar ta cover inj x
  have fvol : (∑ x∈C,(mask G C x).card)=2*edgesOn G C := FiveHighParts.induced_volume G C
  have flim := sum_le_sum (s:=C) (fun x _ => far x)
  have near := sum_le_sum (s:=A) (fun x _ => far x)
  rw [sum_const,Nat.nsmul_eq_mul] at flim near
  have sep : Disjoint C A := ca ▸ sdiff_disjoint
  have zero := independent_zero G A (fun x xm y ym => neighbor_independent G K.sat.prop a x y (mem_inter.mp xm).1 (mem_inter.mp ym).1)
  have avol : (∑ x∈A,(mask G A x).card)=2*edgesOn G A := FiveHighParts.induced_volume G A
  have split := PairTransversal15.edge_union G C A sep
  rw [show C∪A=R from ca ▸ sdiff_union_of_subset asub] at split
  have upper : k≤6+d := by
    change (∑ x∈A,(mask G C x).card)≤d*2 at near
    change k=_ at split
    omega
  obtain ⟨_,floor,bal⟩ := OneTripleBudget14.budgets G K ar ta R cover inj
  have mantel := (show (G.induce (S G : Set V)).CliqueFree (2+1) from
    (G.cliqueFree_induce_iff _ _).mpr K.sat.prop.cliqueFreeOn).card_edgeFinset_le
  rw [show Fintype.card (S G : Set V)=7 from (Fintype.card_coe _).trans (counts G K).2.1] at mantel
  change s≤12 at mantel
  change 2+d≤s at floor
  change s+35=4*k+6*d at bal
  have which : d=2 ∨ d=3 ∨ d=4 := by omega
  rcases which with h|h|h <;> omega

#print axioms far_degree
#print axioms five_budgets
end Erdos23AdjacentNine.TriplePairRange14
