import WingContact15
import WingMatching15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.WingFive15
open TripleWing15 TwinRegion85
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open private N symN from Deficit85
open private common_of_nonedge from ThreeSevens85
open private full_repeat from FiveTripleClasses15
open private mask mask_disjoint neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem narrow (tri : G.CliqueFree 3) (D : Finset V) (dc : D.card=6)
    (deg : ∀ x∈D,G.degree x=7 ∨ G.degree x=8)
    (iso : ∀ x∈D,G.degree x=8 → mask G D x=∅)
    (global : (univ.filter fun x => G.degree x=7).card=3)
    (c : ℕ) (two : 2≤c) (budget : c+(∑ x∈D,G.degree x)=46+edgesOn G D) :
    (univ.filter fun x => G.degree x=7)⊆D ∧ c≤3 := by
  classical
  let J := D.filter (fun x => G.degree x=7)
  let H := D\J
  let S := univ.filter (fun x => G.degree x=7)
  have jd : J⊆D := filter_subset ..
  have js : J⊆S := fun x m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  have le := (card_le_card js).trans_eq global
  have full (x) (xm : x∈H) : G.degree x=8 := (deg x (mem_sdiff.mp xm).1).resolve_left
    fun h => (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨(mem_sdiff.mp xm).1,h⟩)
  have hdeg := sum_sdiff (f:=fun x => G.degree x) jd
  change (∑ x∈H,G.degree x)+(∑ x∈J,G.degree x)=_ at hdeg
  rw [sum_congr rfl full,sum_congr (s₁:=J) rfl (fun x m => (mem_filter.mp m).2),
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,show H.card=6-J.card by rw [show H=D\J from rfl,card_sdiff_of_subset jd,dc]] at hdeg
  have rows (x) (xm : x∈J) : mask G D x=mask G J x := by
    ext y
    refine ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,?_⟩,
      fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,jd (mem_inter.mp m).2⟩⟩
    by_contra yj
    have yd := (mem_inter.mp m).2
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
    have sm : x∈mask G D y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,jd xm⟩
    exact notMem_empty x (iso y yd (full y (mem_sdiff.mpr ⟨yd,yj⟩)) ▸ sm)
  have volumes := sum_sdiff (f:=fun x => (mask G D x).card) jd
  have vd : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  have vj : (∑ x∈J,(mask G J x).card)=2*edgesOn G J := FiveHighParts.induced_volume G J
  rw [sum_congr (s₁:=D\J) rfl (fun x m => card_eq_zero.mpr (iso x (mem_sdiff.mp m).1 (full x m))),
    sum_const_zero,sum_congr (s₁:=J) rfl (fun x m => congrArg card (rows x m)),vj,vd] at volumes
  have tr := ((G.cliqueFree_induce_iff (J : Set V) 3).mpr tri.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (J : Set V)=J.card from Fintype.card_coe J] at tr
  change edgesOn G J≤_ at tr
  have cases : J.card=0 ∨ J.card=1 ∨ J.card=2 ∨ J.card=3 := by omega
  have three : J.card=3 ∧ c≤3 := by
    rcases cases with h|h|h|h <;> rw [h] at tr hdeg
    · change edgesOn G J≤0 at tr; omega
    · change edgesOn G J≤0 at tr; omega
    · change edgesOn G J≤1 at tr; omega
    · change edgesOn G J≤2 at tr; omega
  have eq : J=S := eq_of_subset_of_card_le js (by rw [show S.card=3 from global,three.1])
  exact ⟨show S⊆D from eq ▸ jd,three.2⟩

/-- The unique degree-five vertex is outside both neighbourhoods of
any adjacent triple-class representatives in this obstruction. -/
theorem five_outside (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) {a b : V} (adj : G.Adj a b)
    (da : G.degree a=8) (db : G.degree b=8) (ta : (twins G a).card=3) (tb : (twins G b).card=3) :
    p∈outer G a b := by
  classical
  let L := wing G a b
  let R := wing G b a
  let D := outer G a b
  have ab : Disjoint (N G a) (N G b) := by simpa [mask] using mask_disjoint G sat.prop univ adj
  have dc : D.card=6 := by
    change (N G a∪N G b)ᶜ.card=6
    rw [card_compl,card_union_of_disjoint ab,order,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da,db]
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have left := side G sat.prop alpha adj da ta tb
  have right := side G sat.prop alpha adj.symm db tb ta
  have swap : outer G b a=D := by simp only [D,outer,union_comm (N G b) (N G a)]
  have sep : Disjoint L R := ab.mono sdiff_subset sdiff_subset
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1
  obtain ⟨unique,noSix,sevens⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap types p dp bad
  have sevenOrEight (x) (off : x≠p) : G.degree x=7 ∨ G.degree x=8 := by
    have n5 : G.degree x≠5 := fun hx => off (unique x hx)
    have n6 : G.degree x≠6 := fun hx => notMem_empty x (card_eq_zero.mp noSix ▸ mem_filter.mpr ⟨mem_univ _,hx⟩)
    have lower : 5≤G.degree x := floor x
    have upper : G.degree x≤8 := cap x
    omega
  by_contra pd
  have deg (v) (vm : v∈D) := sevenOrEight v (fun h => pd (h ▸ vm))
  have iso (v) (vm : v∈D) (d : G.degree v=8) := WingContact15.isolated G sat.prop cap adj left right dc bad vm d
    (by intro y m; rcases deg y (mem_inter.mp m).2 with dy|dy <;> omega)
  obtain ⟨x,xl,y,yr,u,ul,v,vr,xy,uv,xu,yv⟩ := WingMatching15.matching G alpha L R left.size right.size sep
    (fun i hi j hj => neighbor_independent G sat.prop a i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1)
    (fun i hi j hj => neighbor_independent G sat.prop b i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1)
  have ex := WingMatching15.endpoint_sum G L R xl yr ul vr xy uv xu yv
  have eu := WingMatching15.endpoint_sum G L R ul vr xl yr uv xy xu.symm yv.symm
  obtain ⟨location,few⟩ := narrow G sat.prop D dc deg iso sevens (cross G L R) (ex.1.trans ex.2)
    (budget G sat.prop mass adj db ta tb left right)
  have full {w} (wu : w∈N G a∪N G b) (wp : w≠p) : G.degree w=8 :=
    (sevenOrEight w wp).resolve_left fun d => mem_compl.mp (location (mem_filter.mpr ⟨mem_univ _,d⟩)) wu
  have expensive {i j} (il : i∈L) (jr : j∈R) (ij : G.Adj i j) (ip : i≠p) (jp : j≠p) :
      4≤(mask G R i).card+(mask G L j).card := by
    have di := full (mem_union_left _ (mem_sdiff.mp il).1) ip
    have dj := full (mem_union_right _ (mem_sdiff.mp jr).1) jp
    have wi := left.wingDegree i il
    have wj := right.wingDegree j jr
    rw [swap] at wj
    change _=3+(mask G R i).card+(mask G D i).card at wi
    change _=3+(mask G L j).card+(mask G D j).card at wj
    have lim := card_le_card (show mask G D i∪mask G D j⊆D from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop D ij),dc] at lim
    omega
  by_cases xp : x=p
  · subst x
    have := expensive ul vr uv xu.symm (fun eq => Finset.disjoint_left.mp sep xl (eq ▸ vr)); omega
  by_cases yp : y=p
  · subst y
    have := expensive ul vr uv (fun eq => Finset.disjoint_left.mp sep (eq ▸ ul) yr) yv.symm; omega
  have := expensive xl yr xy xp yp; omega

/-- In the five-repeated-type case the two triples are adjacent and the
degree-five vertex has no edge to either triple. -/
theorem remote_five_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (five : ((repeated G).image (N G)).card=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ a b,(twins G a).card=3 ∧ (twins G b).card=3 ∧ G.Adj a b ∧ ¬G.Adj a p ∧ ¬G.Adj b p := by
  obtain ⟨a,b,_,ta,tb,adj⟩ := FiveAdjacent15.adjacent_triples_85 G sat order mass cap types p dp five bad
  have ht : 14≤(univ.image (N G)).card := by omega
  have full (x) (three : (twins G x).card=3) : G.degree x=8 := by
    apply full_repeat G sat order mass cap ht p dp bad
    apply mem_compl.mpr
    intro single
    have sub : twins G x⊆{x} := fun y m => mem_singleton.mpr ((mem_filter.mp single).2 y (mem_filter.mp m).2)
    have := (card_le_card sub).trans_eq (card_singleton x); omega
  have out := mem_compl.mp (five_outside G sat order mass cap ht p dp bad adj (full _ ta) (full _ tb) ta tb)
  exact ⟨a,b,ta,tb,adj,fun h => out (mem_union_left _ ((G.mem_neighborFinset _ _).mpr h)),
    fun h => out (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h))⟩

/-- Maximality forces each vertex outside the two neighbourhoods to meet
both five-vertex wings. For the degree-five vertex this leaves at most
three neighbours among the six residual vertices. -/
theorem five_contacts (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    {a b p : V} (adj : G.Adj a b) (left : Side G a b) (pd : p∈outer G a b) (dp : G.degree p=5) :
    1≤(mask G (wing G a b) p).card ∧ 1≤(mask G (wing G b a) p).card ∧
      (mask G (outer G a b) p).card≤3 := by
  classical
  have hit {u v : V} (uv : G.Adj u v) (out : p∈outer G u v) :
      0<(mask G (wing G u v) p).card := by
    have pu : ¬G.Adj u p := fun h => mem_compl.mp out (mem_union_left _ ((G.mem_neighborFinset _ _).mpr h))
    have pv : ¬G.Adj v p := fun h => mem_compl.mp out (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h))
    have ne : u≠p := fun h => pv (h ▸ uv.symm)
    obtain ⟨w,uw,pw⟩ := common_of_nonedge G sat ne pu
    apply card_pos.mpr
    refine ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pw,
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr uw,?_⟩⟩⟩
    intro tw
    have member : p∈N G w := (G.mem_neighborFinset _ _).mpr pw.symm
    rw [(mem_filter.mp tw).2] at member
    exact pv ((G.mem_neighborFinset _ _).mp member)
  have l := hit adj pd
  have r := hit adj.symm (by simpa only [outer,union_comm (N G b) (N G a)] using pd)
  have count := left.outerDegree p pd
  exact ⟨l,r,by omega⟩

#print axioms five_outside
#print axioms remote_five_85
#print axioms five_contacts
end Erdos23AdjacentNine.WingFive15
