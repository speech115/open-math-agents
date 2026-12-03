import FiveAdjacent15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.TripleWing15
open TwinRegion85
open FiveTotals16 (edgesOn)
open private N symN from Deficit85
open private mask neighbor_independent mask_add mask_disjoint Independent volume_union volume_peel
  independent_zero FiveHighParts.induced_volume internal_sum from AdjacentNine
open private ind_union from FiveAvoid85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev wing (a b : V) := N G a \ twins G b
noncomputable abbrev outer (a b : V) := (N G a∪N G b)ᶜ
noncomputable abbrev cross (L R : Finset V) := ∑ x∈L,(mask G R x).card

structure Side (a b : V) : Prop where
  size : (wing G a b).card=5
  split : twins G b∪wing G a b=N G a
  wingDegree : ∀ x∈wing G a b,G.degree x=3+(mask G (wing G b a) x).card+(mask G (outer G a b) x).card
  outerDegree : ∀ x∈outer G a b,G.degree x=(mask G (wing G a b) x).card+
    (mask G (wing G b a) x).card+(mask G (outer G a b) x).card
  overlap : ∀ x∈outer G a b,G.degree x≤5+(mask G (wing G a b) x).card

theorem side (tri : G.CliqueFree 3) (alpha : G.indepNum≤8) {a b}
    (adj : G.Adj a b) (da : G.degree a=8) (ta : (twins G a).card=3) (tb : (twins G b).card=3) : Side G a b := by
  classical
  let A := N G a
  let B := N G b
  let D := outer G a b
  let L := wing G a b
  let R := wing G b a
  have sa : twins G b⊆A := fun v vm => symN G ((mem_filter.mp vm).2.symm ▸ (G.mem_neighborFinset _ _).mpr adj.symm)
  have sb : twins G a⊆B := fun v vm => symN G ((mem_filter.mp vm).2.symm ▸ (G.mem_neighborFinset _ _).mpr adj)
  have la : twins G b∪L=A := union_sdiff_of_subset sa
  have rb : twins G a∪R=B := union_sdiff_of_subset sb
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G tri univ adj
  have size : L.card=5 := by change (A\twins G b).card=5; rw [card_sdiff_of_subset sa,tb,show A.card=8 from (G.card_neighborFinset_eq_degree _).trans da]
  have total (x) : G.degree x=(mask G A x).card+(mask G B x).card+(mask G D x).card := by
    have h := mask_add G x (A∪B) D disjoint_compl_right
    rw [mask_add G x A B ab] at h
    simpa only [show A∪B∪D=univ from union_compl _,mask,inter_univ,G.card_neighborFinset_eq_degree] using h
  have strip {u v x : V} (off : x∉N G v) : mask G (wing G u v) x=mask G (N G u) x := by
    ext y
    exact ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩,
      fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨(mem_inter.mp m).2,fun yt =>
        off ((mem_filter.mp yt).2 ▸ symN G (mem_inter.mp m).1)⟩⟩⟩
  refine ⟨size,la,?_,?_,?_⟩
  · intro x xl
    have xa := (mem_sdiff.mp xl).1
    have no : mask G A x=∅ := eq_empty_iff_forall_notMem.mpr fun y m =>
      neighbor_independent G tri a x y xa (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have whole : mask G (twins G a) x=twins G a := inter_eq_right.mpr fun y m =>
      symN G ((mem_filter.mp m).2.symm ▸ xa)
    have h := mask_add G x (twins G a) R disjoint_sdiff_self_right
    rw [rb,whole,ta] at h
    have d := total x
    rw [no,card_empty,h,zero_add] at d
    exact d
  · intro x xd
    have na : x∉A := fun h => mem_compl.mp xd (mem_union_left _ h)
    have nb : x∉B := fun h => mem_compl.mp xd (mem_union_right _ h)
    rw [strip nb,strip na]
    exact total x
  · intro x xd
    have nb : x∉B := fun h => mem_compl.mp xd (mem_union_right _ h)
    rw [strip nb]
    let Y := N G x\A
    have inds := ind_union G Y (twins G a) (fun i hi j hj => neighbor_independent G tri x i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1)
      (fun i hi j hj => neighbor_independent G tri b i j (sb hi) (sb hj))
      (fun i hi j hj ij => (mem_sdiff.mp hi).2 (show i∈N G a from (mem_filter.mp hj).2 ▸ (G.mem_neighborFinset _ _).mpr ij.symm))
    have sep : Disjoint Y (twins G a) := Finset.disjoint_left.mpr (by
      intro v vm vt
      exact mem_compl.mp xd (mem_union_left _ ((mem_filter.mp vt).2 ▸ symN G (mem_sdiff.mp vm).1)))
    have lim := (show G.IsIndepSet (Y∪twins G a : Finset V) from fun _ u _ v _ => inds _ u _ v).card_le_indepNum.trans alpha
    rw [card_union_of_disjoint sep,ta] at lim
    have h := card_sdiff_add_card_inter (N G x) A
    change Y.card+(mask G A x).card=_ at h
    rw [G.card_neighborFinset_eq_degree] at h
    change _≤5+(mask G A x).card
    omega

theorem budget (tri : G.CliqueFree 3) (mass : G.edgeFinset.card=85) {a b : V}
    (adj : G.Adj a b) (db : G.degree b=8) (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (left : Side G a b) (right : Side G b a) :
    let D := outer G a b
    cross G (wing G a b) (wing G b a)+(∑ x∈D,G.degree x)=46+edgesOn G D := by
  classical
  intro D
  let A := N G a
  let B := N G b
  let L := wing G a b
  let R := wing G b a
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G tri univ adj
  have peel := volume_peel G (A∪B) D disjoint_compl_right
  rw [show A∪B∪D=univ from union_compl _] at peel
  have vol : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  rw [vol,volume_union G A B sep,independent_zero G A (fun i hi j hj => neighbor_independent G tri a i j hi hj),
    independent_zero G B (fun i hi j hj => neighbor_independent G tri b i j hi hj),internal_sum G B A] at peel
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at peel
  have part := sum_union (f:=fun x => (mask G B x).card) (show Disjoint (twins G b) L from disjoint_sdiff_self_right)
  rw [left.split] at part
  have full (x) (xt : x∈twins G b) : (mask G B x).card=8 := by
    change (N G x∩B).card=8
    rw [show N G x=B from (mem_filter.mp xt).2,inter_self]; exact (G.card_neighborFinset_eq_degree b).trans db
  have three (x) (xl : x∈L) : (mask G B x).card=3+(mask G R x).card := by
    have h := mask_add G x (twins G a) R disjoint_sdiff_self_right
    rw [right.split,show mask G (twins G a) x=twins G a from inter_eq_right.mpr (fun y m => symN G ((mem_filter.mp m).2.symm ▸ (mem_sdiff.mp xl).1)),ta] at h
    exact h
  rw [sum_congr rfl full,sum_congr rfl three,sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,tb,left.size] at part
  change _+_ = 0+0+2*(∑ x∈A,(mask G B x).card)+2*(∑ x∈D,G.degree x) at peel
  change cross G L R+_=_
  change (∑ x∈A,(mask G B x).card)=3*8+(5*3+cross G L R) at part
  omega

#print axioms side
#print axioms budget
end Erdos23AdjacentNine.TripleWing15
