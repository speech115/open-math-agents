import SmallPathRows15

/-! The graph left after removing the end classes and their neighbours
controls every common neighbour of the endpoints. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PathResidual15
open RepeatedLayout15 (Layout repeated fibre)
open FourShapeTable15 (Label)
open FiveTotals16 (edgesOn)
open private N symN S totalDeficit from Deficit85
open private mask neighbor_independent general_cut FiveHighParts.induced_volume from AdjacentNine
open private same_adj from FourCycleExcluded15
open private common_of_nonedge from ThreeSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev ends (M : Layout G 2) := fibre G M.r 0 ∪ fibre G M.r 3
noncomputable abbrev neighbours (M : Layout G 2) := N G (M.r 0)∪N G (M.r 3)
noncomputable abbrev common (M : Layout G 2) := N G (M.r 0)∩N G (M.r 3)
noncomputable abbrev rest (M : Layout G 2) := (ends G M ∪ neighbours G M)ᶜ

structure Parts (M : Layout G 2) : Prop where
  size : (ends G M).card=5 ∨ (ends G M).card=6
  disjoint : Disjoint (ends G M) (neighbours G M)
  supported : repeated G⊆ends G M∪neighbours G M
  union_size : (neighbours G M).card+(common G M).card=16
  clean : ∀ a∈ends G M,N G a⊆neighbours G M
  no_cross : ∀ x∈common G M,∀ u∈neighbours G M,¬G.Adj x u
  row : ∀ x∈common G M,N G x=ends G M∪mask G (rest G M) x

theorem parts (tri : G.CliqueFree 3) (M : Layout G 2) : Parts G M := by
  classical
  let F := fibre G M.r
  let A := fun i => N G (M.r i)
  let E := ends G M
  let U := neighbours G M
  let X := common G M
  let D := rest G M
  have ds : Disjoint (F 0) (F 3) := Finset.disjoint_left.mpr fun _ h j =>
    (show (0:Label)≠3 by decide) (M.injective ((mem_filter.mp h).2.symm.trans (mem_filter.mp j).2))
  have sizes : E.card=5 ∨ E.card=6 := by
    obtain ⟨d,pair,others⟩ := M.pair
    change (F 0∪F 3).card=5 ∨ (F 0∪F 3).card=6
    rw [card_union_of_disjoint ds]
    change (F d).card=2 at pair
    change ∀ i,i≠d → (F i).card=3 at others
    fin_cases d <;> simp_all
  have label {a} (am : a∈E) : N G a=A 0 ∨ N G a=A 3 := by
    rcases mem_union.mp am with h|h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (mem_filter.mp h).2
  have clean (a) (am : a∈E) : N G a⊆U := by
    rcases label am with eq|eq <;> rw [eq]
    · exact subset_union_left
    · exact subset_union_right
  have dis : Disjoint E U := Finset.disjoint_left.mpr (by
    intro a ae au
    have isolated (i j : Label) (eq : N G a=A i) (h : a∈A j)
        (non : FourShapeTable15.edge (FourShapeTable15.shape 2) i j=false) : False := by
      have adj := (same_adj G eq rfl).mp (((G.mem_neighborFinset _ _).mp h).symm)
      simpa [non] using (M.adj i j).mp adj
    rcases label ae with eq|eq <;> rcases mem_union.mp au with h|h <;> exact isolated _ _ eq h rfl)
  have cover : repeated G⊆E∪U := by
    intro x xm
    obtain ⟨i,eq⟩ := M.cover x xm
    have fm : x∈F i := mem_filter.mpr ⟨xm,eq⟩
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ fm)
    · exact mem_union_right _ (mem_union_left _ (symN G (eq.symm ▸ (G.mem_neighborFinset _ _).mpr ((M.adj 1 0).mpr rfl))))
    · exact mem_union_right _ (mem_union_right _ (symN G (eq.symm ▸ (G.mem_neighborFinset _ _).mpr ((M.adj 2 3).mpr rfl))))
    · exact mem_union_left _ (mem_union_right _ fm)
  have uc := card_union_add_card_inter (A 0) (A 3)
  have cnt (i) : (A i).card=8 := (G.card_neighborFinset_eq_degree _).trans (M.degree i)
  rw [cnt,cnt] at uc
  have no (x) (xm : x∈X) (u) (um : u∈U) : ¬G.Adj x u := by
    rcases mem_union.mp um with m|m
    · exact neighbor_independent G tri (M.r 0) x u (mem_inter.mp xm).1 m
    · exact neighbor_independent G tri (M.r 3) x u (mem_inter.mp xm).2 m
  refine ⟨sizes,dis,cover,uc,clean,no,?_⟩
  intro x xm
  ext v; constructor
  · intro m
    by_cases ve : v∈E
    · exact mem_union_left _ ve
    · exact mem_union_right _ (mem_inter.mpr ⟨m,mem_compl.mpr fun h =>
        no x xm v ((mem_union.mp h).resolve_left ve) ((G.mem_neighborFinset _ _).mp m)⟩)
  · intro m
    rcases mem_union.mp m with em|dm
    · apply symN G
      rcases label em with eq|eq <;> rw [eq]
      · exact (mem_inter.mp xm).1
      · exact (mem_inter.mp xm).2
    · exact (mem_inter.mp dm).1

/-- With four repeated classes the only remaining path profile has a double
at one end and exactly three common neighbours, each of degree seven. -/
theorem three_sevens (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) (M : Layout G 2) :
    (common G M).card=3 ∧ (ends G M).card=5 ∧ ∀ x∈common G M,G.degree x=7 := by
  classical
  let X := common G M
  let E := ends G M
  let U := neighbours G M
  let D := rest G M
  let W := E∪D
  obtain ⟨ec,eu,cov,uc,clean,no,row⟩ := parts G sat.prop M
  change E.card=5 ∨ E.card=6 at ec
  change U.card+X.card=16 at uc
  have xu : X⊆U := fun _ h => mem_union_left _ (mem_inter.mp h).1
  have ed : Disjoint E D := Finset.disjoint_left.mpr fun _ em dm => mem_compl.mp dm (mem_union_left _ em)
  have wu : Disjoint W U := Finset.disjoint_left.mpr fun v vm u =>
    (mem_union.mp vm).elim (fun em => Finset.disjoint_left.mp eu em u) (fun dm => mem_compl.mp dm (mem_union_right _ u))
  have wx : Disjoint W X := wu.mono_right xu
  have wc : W.card=E.card+D.card := card_union_of_disjoint ed
  have dc : D.card=22-(E.card+U.card) := by
    change (E∪U)ᶜ.card=22-_
    rw [card_compl,card_union_of_disjoint eu,order]
  obtain ⟨_,sing,xr,lo,_,_⟩ := FourPathEnds15.end_bounds_85 G sat.prop order mass cap bad M
  change 3≤X.card at lo
  have hi : X.card≤4 := FiveCommonPath15.at_most_four_85 G sat order mass cap bad M
  have num : D.card=3 ∨ D.card=4 ∨ D.card=5 := by omega
  have deg (x) (xm : x∈X) : G.degree x=E.card+(mask G D x).card := by
    exact (G.card_neighborFinset_eq_degree _).symm.trans ((congrArg card (row x xm)).trans (card_union_of_disjoint (ed.mono_right inter_subset_right)))
  have small (x) (xm : x∈X) : (mask G D x).card≤3 := by have := deg x xm; have := cap x; omega
  have maximal (x) (xm : x∈X) (y) (ym : y∈D\mask G D x) : ∃ z∈mask G D x,G.Adj y z := by
    have yd := (mem_sdiff.mp ym).1
    have non : ¬G.Adj x y := fun e => (mem_sdiff.mp ym).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,yd⟩)
    obtain ⟨z,xz,yz⟩ := common_of_nonedge G sat (p:=x) (q:=y)
      (fun eq => mem_compl.mp yd (mem_union_right _ (xu (eq ▸ xm)))) non
    have zm : z∈N G x := (G.mem_neighborFinset _ _).mpr xz
    rw [row x xm] at zm
    exact ⟨z,(mem_union.mp zm).resolve_left (fun em =>
      mem_compl.mp yd (mem_union_right _ (clean z em ((G.mem_neighborFinset _ _).mpr yz.symm)))),yz⟩
  have inj : Set.InjOn (mask G D) X := by
    intro x xm y ym eq
    have sy : y∈S G := by simpa only [repeated,compl_compl] using sing (xr ym)
    exact (mem_filter.mp sy).2 x ((row x xm).trans ((congrArg (fun s => E∪s) eq).trans (row y ym).symm))
  obtain ⟨three,two,four,five⟩ := SmallPathRows15.small_rows G sat.prop D X _ rfl num small maximal inj
  have notFour (xc : X.card=4) : False := by
    have sz : W.card=10 := by omega
    have total := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (subset_univ (W∪X))
    rw [totalDeficit G order mass cap] at total
    have sums := sum_congr (s₁:=W∪X) rfl (fun x _ => Nat.sub_add_cancel (cap x))
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_union_of_disjoint wx,sz,xc] at sums
    rw [sum_union (f:=fun x => G.degree x) wx,sum_congr (s₁:=X) rfl deg,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,xc] at sums
    have cut := general_cut G W
    have volume : (∑ x∈W,(mask G W x).card)=2*edgesOn G D := by
      have none (a) (em : a∈E) : (mask G W a).card=0 :=
        card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y h => Finset.disjoint_left.mp wu (mem_inter.mp h).2 (clean a em (mem_inter.mp h).1))
      have drop (x) (dm : x∈D) : mask G W x=mask G D x := by
        ext y
        constructor
        · intro h
          exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_union.mp (mem_inter.mp h).2).resolve_left fun em =>
            mem_compl.mp dm (mem_union_right _ (clean y em (symN G (mem_inter.mp h).1)))⟩
        · intro h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,mem_union_right _ (mem_inter.mp h).2⟩
      change (∑ x∈E∪D,(mask G W x).card)=_
      rw [sum_union ed,sum_congr rfl none,sum_const_zero,zero_add,sum_congr rfl (fun x m => congrArg card (drop x m))]
      exact FiveHighParts.induced_volume G D
    have split (x : V) : ((N G x)\W).card+(mask G W x).card=G.degree x :=
      (card_sdiff_add_card_inter ..).trans (G.card_neighborFinset_eq_degree _)
    have account := sum_congr (s₁:=W) rfl (fun x _ => split x)
    rw [sum_add_distrib,volume] at account
    rw [mass] at cut
    change lossOn G univ (fun x => decide (x∈W))+2*(∑ x∈W,((N G x)\W).card)=2*85 at cut
    have fail := (not_exists.mp bad) (fun x => decide (x∈W))
    rcases ec with e|e
    · have lim := five (by omega) xc
      omega
    · have lim := four (by omega) xc
      omega
  have xc : X.card=3 := by
    by_contra ne
    exact notFour (by omega)
  have e5 : E.card=5 := ec.resolve_right fun h => by have t := three (by omega); omega
  exact ⟨xc,e5,fun x xm => by rw [deg x xm,e5,two (by omega) lo x xm]⟩

#print axioms parts
#print axioms three_sevens
end Erdos23AdjacentNine.PathResidual15
