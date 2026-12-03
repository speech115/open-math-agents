import OuterRows15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OuterLow15
open TripleWing15 TwinRegion85 OuterRows15
open FiveTotals16 (edgesOn)
open private N S symN sameSize from Deficit85
open private mask FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
noncomputable abbrev low := univ.filter fun x => G.degree x<8
include K

private theorem full_isolated (ip : mask G (outer G a b) p=∅) {x} (xd : x∈outer G a b) (dx : G.degree x=8) :
    mask G (outer G a b) x=∅ := by
  apply WingContact15.isolated G K.sat.prop K.cap K.adj (left G K) (right G K) (six G K) K.bad xd dx
  intro y ym
  have yp : y≠p := by
    intro eq; subst y
    exact notMem_empty x (ip ▸ (mem_inter.mpr ⟨symN G (mem_inter.mp ym).1,xd⟩ : x∈mask G (outer G a b) p))
  rcases degrees G K yp with h|h <;> omega

/-- With an isolated degree-five vertex every residual edge joins two
sevens. The crossing lower bound forces all three sevens into the residual set. -/
theorem all_low (ip : mask G (outer G a b) p=∅) : low G⊆outer G a b := by
  classical
  let D := outer G a b
  let J := D.filter fun x => G.degree x=7
  let Z := insert p J
  let H := D\Z
  have pd := remote G K
  have d5 := K.dp
  have dc := six G K
  change D.card=6 at dc
  have jd : J⊆D := filter_subset ..
  have zd : Z⊆D := insert_subset pd jd
  have pj : p∉J := fun m => by have h : G.degree p=7 := (mem_filter.mp m).2; omega
  have full (x) (xm : x∈H) : G.degree x=8 := by
    obtain ⟨xd,off⟩ := mem_sdiff.mp xm
    have xp : x≠p := fun e => off (mem_insert.mpr (.inl e))
    exact (degrees G K xp).resolve_left (fun d => off (mem_insert_of_mem (mem_filter.mpr ⟨xd,d⟩)))
  have quiet (x) (xm : x∈D\J) : mask G D x=∅ := by
    by_cases e : x=p
    · exact e ▸ ip
    · exact full_isolated G K ip (mem_sdiff.mp xm).1 (full x (mem_sdiff.mpr ⟨(mem_sdiff.mp xm).1,
        fun h => (mem_insert.mp h).elim e (mem_sdiff.mp xm).2⟩))
  have hdeg := sum_sdiff (f:=fun x => G.degree x) zd
  change (∑ x∈H,G.degree x)+(∑ x∈insert p J,G.degree x)=_ at hdeg
  rw [sum_insert pj,sum_congr rfl full,sum_congr (s₁:=J) rfl (fun x m => (mem_filter.mp m).2),
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,d5,
    show H.card=6-(J.card+1) by rw [show H=D\Z from rfl,card_sdiff_of_subset zd,dc,show Z.card=J.card+1 from card_insert_of_notMem pj]] at hdeg
  have rows (x) (xm : x∈J) : mask G D x=mask G J x := by
    ext y
    refine ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,?_⟩,
      fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,jd (mem_inter.mp m).2⟩⟩
    by_contra yj
    have yq := quiet y (mem_sdiff.mpr ⟨(mem_inter.mp m).2,yj⟩)
    exact notMem_empty x (yq ▸ (mem_inter.mpr ⟨symN G (mem_inter.mp m).1,jd xm⟩ : x∈mask G D y))
  have v := sum_sdiff (f:=fun x => (mask G D x).card) jd
  have vd : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  have vj : (∑ x∈J,(mask G J x).card)=2*edgesOn G J := FiveHighParts.induced_volume G J
  rw [sum_congr (s₁:=D\J) rfl (fun x m => card_eq_zero.mpr (quiet x m)),sum_const_zero,
    sum_congr (s₁:=J) rfl (fun x m => congrArg card (rows x m)),vd,vj] at v
  have bound := ((G.cliqueFree_induce_iff (J : Set V) 3).mpr K.sat.prop.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (J : Set V)=J.card from Fintype.card_coe J] at bound
  change edgesOn G J≤_ at bound
  have c := cross_floor G K pd ip
  rw [d5] at c
  have budget := TripleWing15.budget G K.sat.prop K.mass K.adj K.db K.ta K.tb (left G K) (right G K)
  change cross G _ _+(∑ x∈D,G.degree x)=46+edgesOn G D at budget
  have js : J⊆univ.filter (fun x => G.degree x=7) := fun x m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  have three := (TripleTwo85.minimum_five_remaining_85 G K.sat K.order K.mass K.cap K.types p K.dp K.bad).2.2
  have le := (card_le_card js).trans_eq three
  have j3 : J.card=3 := by
    rcases (show J.card=0 ∨ J.card=1 ∨ J.card=2 ∨ J.card=3 by omega) with h|h|h|h
    · rw [h] at bound hdeg; change edgesOn G J≤0 at bound; omega
    · rw [h] at bound hdeg; change edgesOn G J≤0 at bound; omega
    · rw [h] at bound hdeg; change edgesOn G J≤1 at bound; omega
    · exact h
  have eq := eq_of_subset_of_card_le js (three.trans j3.symm).le
  intro x xl
  by_cases xp : x=p
  · exact xp ▸ pd
  have dx := (degrees G K xp).resolve_right (fun h => (Nat.ne_of_lt (mem_filter.mp xl).2) h)
  exact jd (eq.symm ▸ mem_filter.mpr ⟨mem_univ _,dx⟩)

/-- The other two residual vertices form one degree-eight twin class. -/
theorem high_pair (ip : mask G (outer G a b) p=∅) :
    ∃ h∈outer G a b,G.degree h=8 ∧ mask G (outer G a b) h=∅ ∧
      outer G a b\low G=twins G h := by
  classical
  let D := outer G a b
  let H := D\low G
  have ld := all_low G K ip
  have lc := (ContactBudget85.low_contact_budget_85 G K.sat K.order K.mass K.cap K.types p K.dp K.bad).1
  have hc : H.card=2 := by rw [show H=D\low G from rfl,card_sdiff_of_subset ld,show D.card=6 from six G K,show (low G).card=4 from lc]
  obtain ⟨h,hh⟩ := card_pos.mp (show 0<H.card by omega)
  have hd := (mem_sdiff.mp hh).1
  have d8 : G.degree h=8 := by
    have lim := K.cap h
    have high : ¬G.degree h<8 := fun d => (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨mem_univ _,d⟩)
    omega
  have iso := full_isolated G K ip hd d8
  have tm (v) (eq : N G v=N G h) : v∈H := by
    have dv := (sameSize G eq).trans d8
    refine mem_sdiff.mpr ⟨mem_compl.mpr ?_,fun m => (Nat.ne_of_lt (mem_filter.mp m).2) dv⟩
    intro h'
    apply mem_compl.mp hd
    rcases mem_union.mp h' with va|vb
    · exact mem_union_left _ (symN G (eq ▸ symN G va : a∈N G h))
    · exact mem_union_right _ (symN G (eq ▸ symN G vb : b∈N G h))
  have rep : ∃ v,v≠h ∧ N G v=N G h := by
    by_contra! single
    have hit := (TripleContact85.one_or_two_contacts_at_five_85 G K.sat K.order K.mass K.cap K.types p K.dp h d8
      (fun v e => by by_contra ne; exact single v ne e) K.bad).1
    have empty : (N G h).filter (fun i => G.degree i<8)=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro i m
      exact notMem_empty i (iso ▸ (mem_inter.mpr ⟨(mem_filter.mp m).1,ld (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)⟩ : i∈mask G D h)))
    rw [empty,card_empty] at hit; omega
  obtain ⟨v,ne,eq⟩ := rep
  have sub : {v,h}⊆twins G h := insert_subset (mem_filter.mpr ⟨mem_univ _,eq⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  have size := card_le_card sub
  rw [card_pair ne] at size
  exact ⟨h,hd,d8,iso,(eq_of_subset_of_card_le (fun x m => tm x (mem_filter.mp m).2) (hc ▸ size)).symm⟩

#print axioms all_low
#print axioms high_pair
end Erdos23AdjacentNine.OuterLow15
