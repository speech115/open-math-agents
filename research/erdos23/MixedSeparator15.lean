import TripleCommon85

/-! A nonadjacent triple and pair cannot partition the other repeated
vertices between their two neighbourhoods. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.MixedSeparator15
open TwinRegion85
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S totalDeficit symN from Deficit85
open private mask from AdjacentNine
open private exchange from TriplePairs18
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A triple and a pair which are nonadjacent and have no common repeated
neighbour must leave a further repeated vertex adjacent to neither. -/
theorem mixed_separator_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    (pc : (repeated G).card=12) (a b : V) (different : N G a≠N G b) (non : ¬G.Adj a b)
    (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=2)
    (outside : shared G a b⊆S G) (cover : repeated G⊆ends G a b∪around G a b) :
    ∃ col : V → Bool,lossOn G univ col≤34 := by
  classical
  by_contra bad
  let P := repeated G
  let E := ends G a b
  let U := around G a b
  let X := shared G a b
  let D := rest G a b
  let W := E∪D
  let L := univ.filter fun x => G.degree x<8
  have H := region G sat a b different non
  have ec : E.card=5 := by rw [show E.card=_ from H.classes,ta,tb]
  have part (t : V) (big : 2≤(twins G t).card) : twins G t⊆P := by
    intro x xm; apply mem_compl.mpr; intro sx
    have sub : twins G t⊆{x} := fun y m => mem_singleton.mpr ((mem_filter.mp sx).2 y ((mem_filter.mp m).2.trans (mem_filter.mp xm).2.symm))
    have lim := (card_le_card sub).trans_eq (card_singleton x); omega
  have ep : E⊆P := union_subset (part a (by omega)) (part b (by omega))
  have pc' : (P\E).card=7 := by rw [card_sdiff_of_subset ep,pc,ec]
  have uc := card_union_add_card_inter (N G a) (N G b)
  change U.card+X.card=_ at uc
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da,db] at uc
  have xu : X⊆U := fun _ h => mem_union_left _ (mem_inter.mp h).1
  have inc : (P\E)∪X⊆U := union_subset (fun _ m => (mem_union.mp (cover (mem_sdiff.mp m).1)).resolve_left (mem_sdiff.mp m).2) xu
  have sep : Disjoint (P\E) X := Finset.disjoint_left.mpr fun v m x => mem_compl.mp (mem_sdiff.mp m).1 (outside x)
  have up := card_le_card inc
  rw [card_union_of_disjoint sep,pc'] at up
  have lo := RepeatedLayout15.twin_overlap G sat.prop
    (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le a b db non (twins G a) (fun _ m => (mem_filter.mp m).2)
  change (twins G a).card≤X.card at lo
  have dc : D.card=22-(5+U.card) := by change (E∪U)ᶜ.card=_; rw [card_compl,card_union_of_disjoint H.separated,ec,order]
  have ed : Disjoint E D := Finset.disjoint_left.mpr fun _ em dm => mem_compl.mp dm (mem_union_left _ em)
  have wx : Disjoint W X := Finset.disjoint_left.mpr fun _ wm xm =>
    (mem_union.mp wm).elim (fun em => Finset.disjoint_left.mp H.separated em (xu xm)) (fun dm => mem_compl.mp dm (mem_union_right _ (xu xm)))
  have deg (x) (xm : x∈X) : G.degree x=5+(mask G D x).card := by
    have h := ((G.card_neighborFinset_eq_degree x).symm.trans (congrArg card (H.row x xm))).trans
      (card_union_of_disjoint (ed.mono_right inter_subset_right))
    exact ec ▸ h
  have inj : Set.InjOn (mask G D) X := by
    intro x xm y ym eq
    exact (mem_filter.mp (outside ym)).2 x ((H.row x xm).trans ((congrArg (fun s => E∪s) eq).trans (H.row y ym).symm))
  have small (x) (xm : x∈X) : (mask G D x).card≤3 := by have := cap x; have := deg x xm; omega
  obtain ⟨_,two,_,five⟩ := SmallPathRows15.small_rows G sat.prop D X _ rfl (by omega) small H.maximal inj
  have xc : X.card=3 := by
    by_contra ne
    have x4 : X.card=4 := by omega
    have lim := five (by omega) x4
    have wc : W.card=10 := by rw [show W=E∪D from rfl,card_union_of_disjoint ed,ec]; omega
    have total := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (subset_univ (W∪X))
    rw [totalDeficit G order mass cap] at total
    have sums := sum_congr (s₁:=W∪X) rfl (fun x _ => Nat.sub_add_cancel (cap x))
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_union_of_disjoint wx,wc,x4,
      sum_union (f:=fun x => G.degree x) wx,sum_congr (s₁:=X) rfl deg,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,x4] at sums
    have cut := cut_volume G a b H
    change lossOn G univ (fun x => decide (x∈W))+2*(∑ x∈W,G.degree x)=2*G.edgeFinset.card+4*edgesOn G D at cut
    rw [mass] at cut
    exact bad ⟨fun x => decide (x∈W),by omega⟩
  have seven (x) (xm : x∈X) : G.degree x=7 := by rw [deg x xm,two (by omega) (by omega) x xm]
  have lc : L.card=4 := (ContactBudget85.low_contact_budget_85 G sat order mass cap types p dp bad).1
  have pl : p∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have px : p∉X := fun m => by have := seven p m; omega
  have xl : X⊆L := fun x m => mem_filter.mpr ⟨mem_univ _,by have := seven x m; omega⟩
  have all : insert p X=L := eq_of_subset_of_card_le (insert_subset pl xl)
    (by rw [card_insert_of_notMem px,xc,lc])
  have pick : ¬U⊆(P\E)∪L := by
    intro sub
    have h := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨x,xu,off⟩ := not_subset.mp pick
  have full : G.degree x=8 := by
    have high := cap x
    by_contra ne
    exact off (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  have sx : x∈S G := by
    by_contra ns
    have xp : x∈P := mem_compl.mpr ns
    exact off (mem_union_left _ (mem_sdiff.mpr ⟨xp,fun xe => Finset.disjoint_left.mp H.separated xe xu⟩))
  have single := (mem_filter.mp sx).2
  have only (v) (vm : v∈mask G L x) : v=p := by
    rcases mem_insert.mp (all.symm ▸ (mem_inter.mp vm).2 : v∈insert p X) with eq|vx
    · exact eq
    · exact (H.no_cross v vx x xu (((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1).symm)).elim
  have hit := (TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap types p dp x full single bad).1
  have filt : (N G x).filter (fun i => G.degree i<8)=mask G L x := by ext i; simp [L,mask]
  rw [filt] at hit
  have singleton : mask G L x={p} := eq_of_subset_of_card_le (fun v vm => mem_singleton.mpr (only v vm))
    (by rw [card_singleton]; exact hit)
  have one := (congrArg card singleton).trans (card_singleton p)
  obtain ⟨i,_,z,zl,iz,sole,T,tc,tp,exchangeRow⟩ := exchange G sat order mass cap
    (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1 bad L rfl x full single one
  have ip : i=p := singleton_inj.mp (sole.symm.trans singleton)
  have zx : z∈X := (mem_insert.mp (all.symm ▸ zl : z∈insert p X)).resolve_left
    (fun zp => iz.ne (ip.trans zp.symm))
  obtain ⟨v,vm⟩ := card_pos.mp (show 0<T.card by omega)
  have vl := (exchangeRow v vm).1
  have zv := (mem_inter.mp (vl.symm ▸ mem_singleton_self z : z∈mask G L v)).1
  have ve : v∈E := (mem_union.mp (H.row z zx ▸ symN G zv : v∈E∪mask G D z)).resolve_right
    (fun dm => mem_compl.mp (mem_inter.mp dm).2 (cover (tp vm)))
  have sub : X⊆{z} := by
    intro t tx
    have vt : v∈N G t := (H.row t tx).symm ▸ (mem_union_left (mask G D t) ve)
    exact vl ▸ (mem_inter.mpr ⟨symN G vt,xl tx⟩ : t∈mask G L v)
  have oneX := (card_le_card sub).trans_eq (card_singleton z)
  omega

#print axioms mixed_separator_cut_85
end Erdos23AdjacentNine.MixedSeparator15
