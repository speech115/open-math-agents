import SoleOuter15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.SoleLedger15
open TripleWing15 TwinRegion85 OuterRows15
open FiveTotals16 (edgesOn)
open private N symN from Deficit85
open private mask mask_add neighbor_independent volume_union independent_zero FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p s : V} (K : Config G a b p)
include K

theorem quiet_eight (one : mask G (outer G a b) p={s}) {x} (xd : x∈outer G a b) (dx : G.degree x=8) :
    mask G (outer G a b) x=∅ := by
  apply WingContact15.isolated G K.sat.prop K.cap K.adj (left G K) (right G K) (six G K) K.bad xd dx
  intro y ym
  have seven := SoleOuter15.sole_seven G K one
  have yp : y≠p := by
    intro eq; subst y
    have h : x∈mask G (outer G a b) p := mem_inter.mpr ⟨symN G (mem_inter.mp ym).1,xd⟩
    have xs := mem_singleton.mp (one ▸ h)
    rw [xs] at dx
    omega
  rcases degrees G K yp with h|h <;> omega

/-- After removing p, every internal edge lies among at most three sevens.
The two wings consequently have at most four plus the number of residual
sevens crossing edges. At least one residual eight supplies an independent
eight-set in the wings. -/
theorem bounds (one : mask G (outer G a b) p={s}) :
    let D := outer G a b
    let J := D.filter fun x => G.degree x=7
    edgesOn G D≤3 ∧ cross G (wing G a b) (wing G b a)≤4+J.card ∧
      ∃ h,G.degree h=8 ∧ N G h⊆wings G a b := by
  classical
  intro D J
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
  have hdeg := sum_sdiff (f:=fun x => G.degree x) zd
  change (∑ x∈H,G.degree x)+(∑ x∈insert p J,G.degree x)=_ at hdeg
  rw [sum_insert pj,sum_congr rfl full,sum_congr (s₁:=J) rfl (fun x m => (mem_filter.mp m).2),
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,d5,
    show H.card=6-(J.card+1) by rw [show H=D\Z from rfl,card_sdiff_of_subset zd,dc,show Z.card=J.card+1 from card_insert_of_notMem pj]] at hdeg
  have quiet (x) (xm : x∈H) := quiet_eight G K one (mem_sdiff.mp xm).1 (full x xm)
  have rows (x) (xm : x∈Z) : mask G D x=mask G Z x := by
    ext y
    refine ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,?_⟩,
      fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,zd (mem_inter.mp m).2⟩⟩
    by_contra yz
    have off := quiet y (mem_sdiff.mpr ⟨(mem_inter.mp m).2,yz⟩)
    exact notMem_empty x (off ▸ (mem_inter.mpr ⟨symN G (mem_inter.mp m).1,zd xm⟩ : x∈mask G D y))
  have v := sum_sdiff (f:=fun x => (mask G D x).card) zd
  have vd : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  have vj : (∑ x∈J,(mask G J x).card)=2*edgesOn G J := FiveHighParts.induced_volume G J
  rw [sum_congr (s₁:=D\Z) rfl (fun x m => card_eq_zero.mpr (quiet x m)),sum_const_zero,
    sum_congr (s₁:=Z) rfl (fun x m => congrArg card (rows x m)),vd] at v
  have split := volume_union G J {p} (disjoint_singleton_right.mpr pj)
  rw [union_singleton,vj,independent_zero G {p} (by intro i hi j hj; simp only [mem_singleton] at hi hj; subst i; subst j; exact G.loopless.irrefl _),sum_singleton] at split
  have pc := card_le_card (show mask G J p⊆mask G D p from fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,jd (mem_inter.mp m).2⟩)
  rw [show mask G D p={s} from one,card_singleton] at pc
  have bound := ((G.cliqueFree_induce_iff (J : Set V) 3).mpr K.sat.prop.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (J : Set V)=J.card from Fintype.card_coe J] at bound
  change edgesOn G J≤_ at bound
  have budget := TripleWing15.budget G K.sat.prop K.mass K.adj K.db K.ta K.tb (left G K) (right G K)
  change cross G _ _+(∑ x∈D,G.degree x)=46+edgesOn G D at budget
  have js : J⊆univ.filter (fun x => G.degree x=7) := fun x m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  have three := (TripleTwo85.minimum_five_remaining_85 G K.sat K.order K.mass K.cap K.types p K.dp K.bad).2.2
  have le := (card_le_card js).trans_eq three
  have et : edgesOn G J≤2 := by
    rcases (show J.card=0 ∨ J.card=1 ∨ J.card=2 ∨ J.card=3 by omega) with h|h|h|h <;> rw [h] at bound
    · change edgesOn G J≤0 at bound; omega
    · change edgesOn G J≤0 at bound; omega
    · change edgesOn G J≤1 at bound; omega
    · exact bound
  change (∑ x∈Z,(mask G Z x).card)=2*edgesOn G J+0+2*(mask G J p).card at split
  have ec : edgesOn G D≤3 := by omega
  have hc : H.card=6-(1+J.card) := by rw [show H=D\Z from rfl,card_sdiff_of_subset zd,dc,show Z.card=J.card+1 from card_insert_of_notMem pj]; omega
  obtain ⟨h,hm⟩ := card_pos.mp (show 0<H.card by omega)
  exact ⟨ec,by omega,h,full h hm,(isolated_row G K (mem_sdiff.mp hm).1 (quiet h hm)).1⟩

#print axioms quiet_eight
#print axioms bounds
end Erdos23AdjacentNine.SoleLedger15
