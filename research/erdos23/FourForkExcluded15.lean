import FourMatchingExcluded15

/-! In a three-vertex path plus an isolate, the centre and isolate force
three common singleton neighbours. The two leaves then force a singleton
that either duplicates the centre or has only full-degree neighbours. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FourForkExcluded15
open RepeatedLayout15 (Layout repeated fibre)
open FourShapeTable15 (Label shape)
open private N S symN clean_repeats no_proper_containment from Deficit85
open private same_adj from FourCycleExcluded15
open private neighbor_independent Independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem dominate (alpha : G.indepNum≤8) (A : Finset V) (ac : A.card=8)
    (ind : Independent G A) {x : V} (out : x∉A) : ∃ y∈A,G.Adj x y := by
  classical
  by_contra! none
  have both : Independent G (insert x A) := by
    intro a am b bm ab
    rcases mem_insert.mp am with rfl|ha <;> rcases mem_insert.mp bm with rfl|hb
    · exact ab.ne rfl
    · exact none _ hb ab
    · exact none _ ha ab.symm
    · exact ind _ ha _ hb ab
  have h := (show G.IsIndepSet (insert x A : Finset V) from fun _ am _ bm _ => both _ am _ bm).card_le_indepNum.trans alpha
  rw [card_insert_of_notMem out,ac] at h; omega

private abbrev link := FourShapeTable15.edge (shape 1)
private theorem centre : ∀ i,link i 1=true ↔ i=0 ∨ i=2 := by decide +kernel
private theorem ends : ∀ i,link i 0=true ∨ link i 2=true → i=1 := by decide +kernel
private theorem independent : ∀ i j : Label,i≠1 → j≠1 → link i j=false := by decide +kernel

theorem no_fork (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (cap : ∀ x,G.degree x≤8) (alpha : G.indepNum≤8) (M : Layout G 1) : False := by
  classical
  let P := repeated G
  let F := fibre G M.r
  let A := fun i => N G (M.r i)
  let D := F 0∪F 2
  let Y := A 1\D
  have counts (i) : (A i).card=8 := (G.card_neighborFinset_eq_degree _).trans (M.degree i)
  have chooseRow {x} (xp : x∈P) : ∃ i,x∈F i := by
    obtain ⟨i,eq⟩ := M.cover x xp
    exact ⟨i,mem_filter.mpr ⟨xp,eq⟩⟩
  have member {x i} (xm : x∈F i) (j) : x∈A j ↔ link i j=true := by
    have row := (mem_filter.mp xm).2
    exact ⟨fun h => (M.adj _ _).mp ((same_adj G row rfl).mp ((G.mem_neighborFinset _ _).mp h).symm),
      fun h => (G.mem_neighborFinset _ _).mpr (((same_adj G row rfl).mpr ((M.adj _ _).mpr h)).symm)⟩
  have dis (i j : Label) (ne : i≠j) : Disjoint (F i) (F j) := Finset.disjoint_left.mpr
    fun _ hi hj => ne (M.injective ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have dP : D⊆P := union_subset (filter_subset _ _) (filter_subset _ _)
  have leaves {x} (dx : x∈D) : ∃ i,(i=0 ∨ i=2) ∧ x∈F i := by
    rcases mem_union.mp dx with h|h
    · exact ⟨0,Or.inl rfl,h⟩
    · exact ⟨2,Or.inr rfl,h⟩
  have da : D⊆A 1 := by
    intro x xm
    obtain ⟨i,ix,h⟩ := leaves xm
    exact (member h 1).mpr ((centre i).mpr ix)
  have yR : Y⊆Pᶜ := by
    intro x xm; apply mem_compl.mpr
    intro xp
    obtain ⟨i,xi⟩ := chooseRow xp
    rcases (centre i).mp ((member xi 1).mp (mem_sdiff.mp xm).1) with rfl|rfl
    · exact (mem_sdiff.mp xm).2 (mem_union_left _ xi)
    · exact (mem_sdiff.mp xm).2 (mem_union_right _ xi)
  have ext : A 1∩A 3⊆Y := by
    intro x xm
    refine mem_sdiff.mpr ⟨(mem_inter.mp xm).1,?_⟩
    intro xd
    obtain ⟨i,ix,xi⟩ := leaves xd
    have h := (member xi 3).mp (mem_inter.mp xm).2
    rcases ix with rfl|rfl <;> contradiction
  have common := M.three_common G sat.prop alpha (by decide : (1:Label)≠3)
    (fun e => Bool.noConfusion (show false=true from (M.adj 1 3).mp e))
  have ySize : Y.card=8-D.card := (card_sdiff_of_subset da).trans (by rw [counts])
  have ds : D.card=(F 0).card+(F 2).card := card_union_of_disjoint (dis 0 2 (by decide))
  obtain ⟨d,d2,rest⟩ := M.pair
  change (F d).card=2 at d2
  change ∀ i,i≠d → (F i).card=3 at rest
  have f0 : (F 0).card=2 ∨ (F 0).card=3 := M.mult 0
  have f2 : (F 2).card=2 ∨ (F 2).card=3 := M.mult 2
  have le := common.trans (card_le_card ext)
  have dc : D.card=5 := by
    by_cases h : (0:Label)=d
    · subst d
      have h2 := rest 2 (by decide); omega
    · have h0 := rest 0 h; omega
  have dLeaf : d=0 ∨ d=2 := by
    by_contra! no
    have h0 := rest 0 (Ne.symm no.1)
    have h2 := rest 2 (Ne.symm no.2)
    omega
  have cc : (F 1).card=3 := rest 1 (by rcases dLeaf with rfl|rfl <;> decide)
  have ic : (F 3).card=3 := rest 3 (by rcases dLeaf with rfl|rfl <;> decide)
  have yc : Y.card=3 := by omega
  have joint : A 1∩A 3=Y := eq_of_subset_of_card_le ext (by rw [yc]; exact common)
  have y3 : Y⊆A 3 := joint ▸ inter_subset_right
  let I := D∪F 3
  have ip : I⊆P := union_subset dP (filter_subset _ _)
  have size : I.card=8 := by
    have ds3 : Disjoint D (F 3) := Finset.disjoint_union_left.mpr ⟨dis 0 3 (by decide),dis 2 3 (by decide)⟩
    rw [show I=D∪F 3 from rfl,card_union_of_disjoint ds3,dc,ic]
  have irow {x} (xm : x∈I) : ∃ i,i≠1 ∧ x∈F i := by
    rcases mem_union.mp xm with dx|hx
    · obtain ⟨i,ix,im⟩ := leaves dx
      exact ⟨i,by rcases ix with rfl|rfl <;> decide,im⟩
    · exact ⟨3,by decide,hx⟩
  have ii : Independent G I := by
    intro x xm y ym xy
    obtain ⟨i,i1,ix⟩ := irow xm
    obtain ⟨j,j1,jy⟩ := irow ym
    have h := (M.adj i j).mp ((same_adj G (mem_filter.mp ix).2 (mem_filter.mp jy).2).mp xy)
    exact Bool.noConfusion ((independent i j i1 j1).symm.trans h)
  have into {x y i} (h : G.Adj x y) (yi : y∈F i) : x∈A i :=
    ((mem_filter.mp yi).2 ▸ (G.mem_neighborFinset _ _).mpr h.symm : x∈N G (M.r i))
  have noTogether {x y i} (xi : x∈A i) (yi : y∈A i) := neighbor_independent G sat.prop (M.r i) x y xi yi
  have dominateLeaves {x} (xr : x∈Pᶜ) (ny : x∉Y) : x∈A 0 ∨ x∈A 2 := by
    by_contra! none
    obtain ⟨u,ui,xu⟩ := dominate G alpha I size ii (fun h => mem_compl.mp xr (ip h))
    have misses {v} (vm : v∈D) (xv : G.Adj x v) : False := by
      obtain ⟨i,ix,vi⟩ := leaves vm
      rcases ix with rfl|rfl
      · exact none.1 (into xv vi)
      · exact none.2 (into xv vi)
    have x3 : x∈A 3 := by
      rcases mem_union.mp ui with ud|u3
      · exact (misses ud xu).elim
      · exact into xu u3
    have outside : x∉A 1 := fun h => ny (mem_sdiff.mpr ⟨h,fun dx => mem_compl.mp xr (dP dx)⟩)
    obtain ⟨v,vm,xv⟩ := dominate G alpha (A 1) (counts 1) (fun a am b bm => neighbor_independent G sat.prop _ a b am bm) outside
    by_cases vd : v∈D
    · exact misses vd xv
    · exact noTogether x3 (y3 (mem_sdiff.mpr ⟨vm,vd⟩)) xv
  have onlyCentre {x} (xp : x∈P) (hit : x∈A 0 ∨ x∈A 2) : x∈F 1 := by
    obtain ⟨i,xi⟩ := chooseRow xp
    have eq := ends i (hit.imp (member xi 0).mp (member xi 2).mp)
    exact eq ▸ xi
  have both : A 0∩A 2⊆F 1 := by
    intro x xm
    obtain ⟨x0,x2⟩ := mem_inter.mp xm
    by_cases xp : x∈P
    · exact onlyCentre xp (Or.inl x0)
    exfalso
    have singleton : x∈S G := by simpa only [P,repeated,mem_compl,not_not] using xp
    have yn {y} (yr : y∈Pᶜ) (xy : G.Adj x y) : y∈Y := by
      by_contra no
      rcases dominateLeaves yr no with y0|y2
      · exact noTogether x0 y0 xy
      · exact noTogether x2 y2 xy
    by_cases x3 : x∈A 3
    · have incl : I⊆N G x := by
        intro v vm
        have lift {i} (vi : v∈F i) (xi : x∈A i) : v∈N G x := symN G ((mem_filter.mp vi).2.symm ▸ xi : x∈N G v)
        rcases mem_union.mp vm with vd|v3
        · obtain ⟨i,ix,vi⟩ := leaves vd
          rcases ix with rfl|rfl
          · exact lift vi x0
          · exact lift vi x2
        · exact lift v3 x3
      have eq : I=N G x := eq_of_subset_of_card_le incl (by rw [size,G.card_neighborFinset_eq_degree]; exact cap x)
      have deg : G.degree x=8 := (G.card_neighborFinset_eq_degree x).symm.trans ((congrArg card eq).symm.trans size)
      have clean (v) (vm : v∈N G x) : G.degree v=8 := by
        obtain ⟨j,rj⟩ := M.cover v (ip (eq.symm ▸ vm))
        exact (G.card_neighborFinset_eq_degree v).symm.trans ((congrArg card rj).trans
          ((G.card_neighborFinset_eq_degree _).trans (M.degree j)))
      exact clean_repeats G sat.prop order cap alpha x deg clean singleton
    · have incl : N G x⊆A 1 := by
        intro y ym
        have xy := (G.mem_neighborFinset _ _).mp ym
        by_cases yp : y∈P
        · obtain ⟨i,yi⟩ := chooseRow yp
          have xi := into xy yi
          fin_cases i
          · exact da (mem_union_left _ yi)
          · exact (noTogether x0 (show M.r 1∈A 0 from (G.mem_neighborFinset _ _).mpr ((M.adj 0 1).mpr rfl)) ((G.mem_neighborFinset _ _).mp (symN G xi))).elim
          · exact da (mem_union_right _ yi)
          · exact (x3 xi).elim
        · exact (mem_sdiff.mp (yn (mem_compl.mpr yp) xy)).1
      have eq := no_proper_containment G sat incl
      exact xp ((mem_filter.mp singleton).2 _ eq.symm ▸ M.mem 1)
  have unionBound : A 0∪A 2⊆F 1∪(Pᶜ\Y) := by
    intro x xm
    by_cases xp : x∈P
    · exact mem_union_left _ (onlyCentre xp (mem_union.mp xm))
    · apply mem_union_right _; refine mem_sdiff.mpr ⟨mem_compl.mpr xp,?_⟩
      intro xy
      have x1 := (mem_sdiff.mp xy).1
      rcases mem_union.mp xm with x0|x2
      · exact neighbor_independent G sat.prop x _ _ (symN G x0) (symN G x1) ((M.adj 0 1).mpr rfl)
      · exact neighbor_independent G sat.prop x _ _ (symN G x2) (symN G x1) ((M.adj 2 1).mpr rfl)
  have limit := (card_le_card unionBound).trans (card_union_le _ _)
  have few := card_le_card both
  have total := card_union_add_card_inter (A 0) (A 2)
  have rc : Pᶜ.card=11 := M.singles
  rw [counts,counts] at total
  rw [cc,card_sdiff_of_subset yR,rc,yc] at limit
  omega

/-- Every four-class, fifteen-type obstruction has its repeated rows
arranged along the path 0-1-2-3. -/
theorem path_only_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34)
    (four : ((repeated G).image (fun x => G.neighborFinset x)).card=4) : Nonempty (Layout G 2) := by
  obtain M|M := FourMatchingExcluded15.two_shapes_85 G sat order mass cap types p dp bad four
  · exact (no_fork G sat order cap (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le M.some).elim
  · exact M

#print axioms no_fork
#print axioms path_only_85
end Erdos23AdjacentNine.FourForkExcluded15
