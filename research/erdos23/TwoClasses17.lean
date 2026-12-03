import EighteenCut85

/-! Two repeated neighbourhood classes in the seventeen-type branch. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoClasses17
open private N S symN from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private tag complementary same_traces from NineteenPairs85
open private exchange from TriplePairs18
open private single_edge_on from SixSingletons85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem width_two : ∀ K : Finset (Finset (Fin 2)),
    (∀ s∈K,∀ t∈K,s⊆t → s=t) → K.card≤2 := by decide

private theorem two_row_width (W D L : Finset V) (R : Finset V)
    (unique : ∀ x∈W,∀ y,N G y=N G x → y=x)
    (outside : ∀ x∈W,x∉L)
    (lows : ∀ x∈W,mask G L x=R)
    (cover : ∀ x∈W,N G x⊆L∪D)
    (size : ∀ x∈W,(mask G D x).card=6)
    (rows : (D.image (fun v => N G v\L)).card≤2) :
    W.card≤2 := by
  classical
  let row := fun v => N G v\L
  let J := D.image row
  let idx : ↥J ↪ Fin 2 := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card ↥J≤2 by simpa using rows))
  let label (v : V) : Fin 2 := if h : row v∈J then idx ⟨row v,h⟩ else 0
  let Q := fun w => (mask G D w).image label
  let K := W.image Q
  have same (a b) (am : a∈D) (bm : b∈D) (eq : label a=label b) : row a=row b := by
    have ma : row a∈J := mem_image_of_mem _ am
    have mb : row b∈J := mem_image_of_mem _ bm
    simp only [label,dif_pos ma,dif_pos mb] at eq
    exact congrArg Subtype.val (idx.injective eq)
  have recover (x y) (xm : x∈W) (ym : y∈W) (sub : Q x⊆Q y) : x=y := by
    have incl : mask G D x⊆mask G D y := by
      intro v vm
      obtain ⟨w,wm,eq⟩ := mem_image.mp (sub (mem_image_of_mem label vm))
      have vw := same w v (mem_inter.mp wm).2 (mem_inter.mp vm).2 eq
      have h : y∈row w := mem_sdiff.mpr ⟨symN G (mem_inter.mp wm).1,outside y ym⟩
      rw [vw] at h
      exact mem_inter.mpr ⟨symN G (mem_sdiff.mp h).1,(mem_inter.mp vm).2⟩
    have masks := eq_of_subset_of_card_le incl ((size y ym).le.trans (size x xm).ge)
    have split (a) (m : a∈W) : N G a=mask G L a∪mask G D a := by
      change N G a=N G a∩L∪(N G a∩D)
      rw [←inter_union_distrib_left,inter_eq_left.mpr (cover a m)]
    exact unique y ym x (by rw [split x xm,split y ym,lows x xm,lows y ym,masks])
  have inj : Set.InjOn Q W := fun _ xm _ ym e => recover _ _ xm ym e.le
  have card : K.card=W.card := card_image_of_injOn inj
  rw [←card]
  apply width_two
  intro s sm t tm sub
  obtain ⟨x,xm,rfl⟩ := mem_image.mp sm
  obtain ⟨y,ym,rfl⟩ := mem_image.mp tm
  rw [recover x y xm ym sub]

/-- With two repeated classes, complementary low pairs force any two adjacent
full singleton vertices to see at least five repeated vertices each. -/
private theorem independent_if_double (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (B L : Finset V) (sub : L⊆B) (lc : L.card=4)
    (unique : ∀ x∈B,∀ y,N G y=N G x → y=x)
    (full : ∀ x∈B\L,G.degree x=8) (two : ∀ x∈B\L,(mask G L x).card=2)
    (jc : (Bᶜ.image (N G)).card=2) (pc : Bᶜ.card≤9) :
    G.IsIndepSet (↑(B\L) : Set V) := by
  classical
  let U := B\L
  let P := Bᶜ
  let J := P.image (N G)
  let Q := tag G P
  let H := mask G U
  have inJ (v) : Q v⊆J := image_subset_image inter_subset_right
  have split (x) (xm : x∈U) : (H x).card+(mask G P x).card=6 := by
    have first := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub,two x xm] at first
    have second := mask_add G x B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],
      full x xm,first] at second
    change 8=2+(H x).card+(mask G P x).card at second
    omega
  have inject (x) (xm : x∈U) : Set.InjOn Q (H x) := by
    intro a am b bm eq
    obtain ⟨ax,au⟩ := mem_inter.mp am
    obtain ⟨bx,bu⟩ := mem_inter.mp bm
    have ar := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp ax) (two x xm) (two a au)
    have br := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp bx) (two x xm) (two b bu)
    exact same_traces G sat B L lc two unique au bu (ar.trans br.symm) eq
  have nonempty (v) (vm : v∈U) : (Q v).Nonempty := by
    have inc : (H v).image Q⊆J.powerset := by
      intro s sm; obtain ⟨w,_,rfl⟩ := mem_image.mp sm
      exact mem_powerset.mpr (inJ w)
    have bound := card_le_card inc
    rw [card_image_of_injOn (inject v vm),card_powerset,show J.card=2 from jc] at bound
    have eq := split v vm
    obtain ⟨w,wm⟩ := card_pos.mp (show 0<(mask G P v).card by norm_num at bound; omega)
    exact ⟨_,mem_image_of_mem (N G) wm⟩
  have dis (x y) (xy : G.Adj x y) : Disjoint (Q x) (Q y) := by
    apply Finset.disjoint_left.mpr
    intro s sx sy
    obtain ⟨a,am,sa⟩ := mem_image.mp sx
    obtain ⟨b,bm,sb⟩ := mem_image.mp sy
    have xa := symN G (mem_inter.mp am).1
    rw [sa.trans sb.symm] at xa
    exact neighbor_independent G sat.prop b x y xa (symN G (mem_inter.mp bm).1) xy
  have one (x) (xm : x∈U) : (H x).card≤1 := by
    obtain ⟨s,sm⟩ := nonempty x xm
    let R := J.erase s
    have rc : R.card=1 := by rw [show R=J.erase s from rfl,card_erase_of_mem (inJ x sm),show J.card=2 from jc]
    have row (v) (vm : v∈H x) : Q v=R := by
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1
      have incl : Q v⊆R := fun t tm => mem_erase.mpr ⟨fun eq => Finset.disjoint_left.mp (dis x v adj) (eq ▸ sm) tm,inJ v tm⟩
      exact eq_of_subset_of_card_le incl (rc ▸ card_pos.mpr (nonempty v (mem_inter.mp vm).2))
    exact card_le_one.mpr fun a am b bm => inject x xm am bm ((row a am).trans (row b bm).symm)
  intro x xm y ym _ xy
  have dx := split x xm; have dy := split y ym
  have bx := one x xm; have by' := one y ym
  have dp : Disjoint (mask G P x) (mask G P y) := Finset.disjoint_left.mpr fun t tx ty =>
    neighbor_independent G sat.prop t x y (symN G (mem_inter.mp tx).1) (symN G (mem_inter.mp ty).1) xy
  have bound := card_le_card (union_subset (inter_subset_right : mask G P x⊆P) (inter_subset_right : mask G P y⊆P))
  change (mask G P x∪mask G P y).card≤P.card at bound
  rw [card_union_of_disjoint dp] at bound
  change P.card≤9 at pc
  omega

/-- Two repeated classes on seven vertices suffice for the target cut in the
seventeen-type branch. -/
theorem two_classes_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=7) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let B := S G
  let L := univ.filter fun v => G.degree v<8
  let P := Bᶜ
  let U := B\L
  let M := U.filter fun v => (mask G L v).card=1
  let D := P∪M
  let e := (G.induce (L : Set V)).edgeFinset.card
  change P.card=7 at pc
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨zero,budget,_,cases⟩ := EighteenCut85.seventeen_types_frontier_85 G sat order mass cap types p dp bad
  change e=0 → M.card=0 at zero
  change 2*e+M.card+10≤2*P.card at budget
  have jc : (P.image (N G)).card=2 := by
    rcases cases with h|h|h|h
    · exact h.2
    all_goals have eq : P.card=_ := h.1; omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=11 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have only (v) (vb : v∈B) : ∀ u,N G u=N G v → u=v := (mem_filter.mp vb).2
  have full (v) (vu : v∈U) : G.degree v=8 := by
    have h := cap v; by_contra off
    exact (mem_sdiff.mp vu).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have contacts (v) (vu : v∈U) : 1≤(mask G L v).card ∧ (mask G L v).card≤2 ∧
      ((mask G L v).card=1 → ∃ t,G.Adj p t ∧ G.degree t=7) := by
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp v
      (full v vu) (only v (mem_sdiff.mp vu).1) bad
    simpa only [show (N G v).filter (fun i => G.degree i<8)=mask G L v by ext i; simp [L,mask]] using h
  have two (v) (vu : v∈U) (vm : v∉M) : (mask G L v).card=2 := by
    have h := contacts v vu
    have off : (mask G L v).card≠1 := fun m => vm (mem_filter.mpr ⟨vu,m⟩); omega
  have existsM : M.Nonempty := by
    by_contra empty
    have ind := independent_if_double G sat B L sub lc only full (fun v vu => two v vu (fun m => empty ⟨v,m⟩))
      jc (show P.card≤9 by omega)
    have ub := ind.card_le_indepNum.trans_eq (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad)
    change U.card≤8 at ub; omega
  obtain ⟨x,xm⟩ := existsM
  have pos := card_pos.mpr (show M.Nonempty from ⟨x,xm⟩)
  have ec : e=1 := by by_cases h : e=0 <;> omega
  obtain ⟨t,pt,dt⟩ := (contacts x (mem_filter.mp xm).1).2.2 (mem_filter.mp xm).2
  let E : Finset V := {p,t}
  let Q := N G p∪N G t
  let W := U\Q
  let R := L\E
  have pl : p∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have tl : t∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have es : E⊆L := insert_subset pl (singleton_subset_iff.mpr tl)
  have esz : E.card=2 := card_pair pt.ne
  have rsz : R.card=2 := by rw [show R=L\E from rfl,card_sdiff_of_subset es,lc,esz]
  obtain ⟨a,al,b,bl,_,edge⟩ := single_edge_on G L ec
  have ends (i) (il : i∈L) (z) (zl : z∈L) (iz : G.Adj i z) : i∈E := by
    rcases (edge p pl t tl).mp pt with ⟨pa,tb⟩|⟨pb,ta⟩ <;>
      rcases (edge i il z zl).mp iz with ⟨ia,_⟩|⟨ib,_⟩ <;> simp only [E,mem_insert,mem_singleton] <;> grind
  have reaches (v i) (ie : i∈E) (vi : i∈N G v) : v∈Q := by
    rcases mem_insert.mp ie with h|h
    · exact mem_union_left _ (h ▸ symN G vi)
    · exact mem_union_right _ (mem_singleton.mp h ▸ symN G vi)
  have soleHit (v i) (ie : i∈E) (sole : mask G L v={i}) : v∈Q :=
    reaches v i ie (mem_inter.mp (sole.symm ▸ mem_singleton_self i : i∈mask G L v)).1
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  have repl (v) (vm : v∈M) := exchange G sat order mass cap floor bad L rfl v
    (full v (mem_filter.mp vm).1) (only v (mem_sdiff.mp (mem_filter.mp vm).1).1) (mem_filter.mp vm).2
  have mq : M⊆Q := by
    intro v vm
    obtain ⟨i,il,z,zl,iz,sole,_⟩ := repl v vm
    exact soleHit v i (ends i il z zl iz) sole
  have wr (v) (vw : v∈W) : mask G L v=R := by
    obtain ⟨vu,vq⟩ := mem_sdiff.mp vw
    have tv := two v vu (fun m => vq (mq m))
    apply eq_of_subset_of_card_le _ (rsz.trans tv.symm).le
    intro i im
    exact mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun ie => vq (reaches v i ie (mem_inter.mp im).1)⟩
  have cover (v) (vw : v∈W) : N G v⊆L∪D := by
    intro w wv; by_contra off
    have wl : w∉L := fun m => off (mem_union_left _ m)
    have wd : w∉D := fun m => off (mem_union_right _ m)
    have wp : w∉P := fun m => wd (mem_union_left _ m)
    have wu : w∈U := mem_sdiff.mpr ⟨notMem_compl.mp wp,wl⟩
    have tv : (mask G L v).card=2 := by rw [wr v vw,rsz]
    have eq := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp wv) tv
      (two w wu (fun m => wd (mem_union_right _ m)))
    change mask G L w=L\(mask G L v) at eq
    rw [wr v vw,show R=L\E from rfl,Finset.sdiff_sdiff_eq_self es] at eq
    have pn : p∈mask G L w := eq.symm ▸ mem_insert_self _ _
    have tn : t∈mask G L w := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact neighbor_independent G sat.prop w p t (mem_inter.mp pn).1 (mem_inter.mp tn).1 pt
  have disLD : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro v vl vd; rcases mem_union.mp vd with vp|vm
    · exact mem_compl.mp vp (sub vl)
    · exact (mem_sdiff.mp (mem_filter.mp vm).1).2 vl
  have size (v) (vw : v∈W) : (mask G D v).card=6 := by
    have acc := mask_add G v L D disLD
    have all : mask G (L∪D) v=N G v := inter_eq_left.mpr (cover v vw)
    rw [all,G.card_neighborFinset_eq_degree,full v (mem_sdiff.mp vw).1,wr v vw,rsz] at acc; omega
  let row := fun v => N G v\L
  have codes : D.image row⊆P.image row := by
    intro s sm
    obtain ⟨v,vm,rfl⟩ := mem_image.mp sm
    rcases mem_union.mp vm with vp|mm
    · exact mem_image_of_mem _ vp
    · obtain ⟨_,_,_,_,_,_,T,tc,ts,rt⟩ := repl v mm
      obtain ⟨u,um⟩ := card_pos.mp (show 0<T.card by omega)
      exact mem_image.mpr ⟨u,ts um,(rt u um).2⟩
  have small : (D.image row).card≤2 := by
    have eq : P.image row=(P.image (N G)).image (fun Y => Y\L) := by rw [image_image]; rfl
    exact (card_le_card codes).trans (eq ▸ card_image_le.trans_eq jc)
  have width := two_row_width G W D L R (fun v vw => only v (mem_sdiff.mp (mem_sdiff.mp vw).1).1)
    (fun v vw => (mem_sdiff.mp (mem_sdiff.mp vw).1).2) wr cover size small
  have balance := card_sdiff_add_card_inter U Q
  change W.card+(U∩Q).card=U.card at balance
  obtain ⟨i,il,z,zl,iz,_,T,tc,ts,rt⟩ := repl x xm
  have tq : T⊆Q := fun w wm => soleHit _ z (ends z zl i il iz.symm) (rt w wm).1
  have eqs : E⊆Q := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr pt.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr pt)))
  have eu : Disjoint E (U∩Q) := Finset.disjoint_left.mpr fun v ve vu => (mem_sdiff.mp (mem_inter.mp vu).1).2 (es ve)
  have et : Disjoint E T := Finset.disjoint_left.mpr fun v ve vt => mem_compl.mp (ts vt) (sub (es ve))
  have ut : Disjoint (U∩Q) T := Finset.disjoint_left.mpr fun v vu vt =>
    mem_compl.mp (ts vt) (mem_sdiff.mp (mem_inter.mp vu).1).1
  have count := card_le_card (union_subset (union_subset eqs (inter_subset_right : U∩Q⊆Q)) tq)
  change ((E∪(U∩Q))∪T).card≤Q.card at count
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨et,ut⟩),card_union_of_disjoint eu,esz] at count
  have dis : Disjoint (N G p) (N G t) := Finset.disjoint_left.mpr fun v vp vt =>
    neighbor_independent G sat.prop v p t (symN G vp) (symN G vt) pt
  have qc : Q.card=12 := by simp [Q,card_union_of_disjoint dis,dp,dt]
  omega

#print axioms two_classes_cut_85

/-- A counterexample at seventeen types must contain at least eight repeated
vertices, in three, four or five distinct classes. -/
theorem seventeen_remaining_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let P := (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ
    let J := P.image (fun v => G.neighborFinset v)
    (P.card=8 ∧ J.card=3) ∨ (P.card=9 ∧ J.card=4) ∨ (P.card=10 ∧ J.card=5) := by
  classical
  intro P J
  rcases (EighteenCut85.seventeen_types_frontier_85 G sat order mass cap types p dp bad).2.2.2 with h|h
  · exact (bad (two_classes_cut_85 G sat order mass cap types p dp h.1)).elim
  · exact h

#print axioms seventeen_remaining_85

end Erdos23AdjacentNine.TwoClasses17
