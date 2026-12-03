import TracePeel17

/-! Repeated classes of total size eight in the seventeen-neighbourhood branch. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThreeClasses17
open private N S symN from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private tag complementary same_traces from NineteenPairs85
open private repeated_class_size from ContactBudget85
open private common_width exchange from TriplePairs18
open private single_edge_on from SixSingletons85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Ten full singleton vertices cannot all meet the four lows twice when eight
vertices belong to three repeated neighbourhood classes. Under the double-contact
assumption even one edge between two full singleton vertices is impossible. -/
theorem independent_three_classes (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (B L : Finset V) (lc : L.card=4) (sub : L⊆B)
    (unique : ∀ x∈B,∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (full : ∀ x∈B\L,G.degree x=8) (two : ∀ x∈B\L,(G.neighborFinset x∩L).card=2)
    (pc : Bᶜ.card=8) (jc : (Bᶜ.image (fun v => G.neighborFinset v)).card=3)
    (multiple : ∀ Y∈Bᶜ.image (fun v => G.neighborFinset v),2≤(Bᶜ.filter fun x => G.neighborFinset x=Y).card) :
    G.IsIndepSet (↑(B\L) : Set V) := by
  classical
  let P := Bᶜ
  let U := B\L
  let J := P.image (N G)
  let H := mask G U
  change J.card=3 at jc
  change P.card=8 at pc
  change ∀ x∈U,(mask G L x).card=2 at two
  let idx := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=3 by simpa using jc)
  let label (Y : Finset V) : Fin 3 := if h : Y∈J then idx ⟨Y,h⟩ else 0
  let f (v : V) := label (N G v)
  let Q (v : V) := (mask G P v).image f
  let k (i : Fin 3) := (P.filter fun v => f v=i).card
  have inj : Set.InjOn label J := by
    intro a am b bm eq
    simp only [label,dif_pos (show a∈J from am),dif_pos (show b∈J from bm)] at eq
    exact congrArg Subtype.val (idx.injective eq)
  have same (v w) (vp : v∈P) (wp : w∈P) (h : f v=f w) : N G v=N G w :=
    inj (mem_image_of_mem _ vp) (mem_image_of_mem _ wp) h
  have kl (i) : 2≤k i := by
    let Y := idx.symm i
    have h : label Y.val=i := by simp [label,Y.property,Y]
    have eq : P.filter (fun v => f v=i)=P.filter (fun v => N G v=Y.val) := by
      ext v
      constructor
      · intro vm
        obtain ⟨vp,vf⟩ := mem_filter.mp vm
        exact mem_filter.mpr ⟨vp,inj (mem_image_of_mem _ vp) Y.property (vf.trans h.symm)⟩
      · intro vm
        obtain ⟨vp,vr⟩ := mem_filter.mp vm
        exact mem_filter.mpr ⟨vp,(congrArg label vr).trans h⟩
    change 2≤(P.filter fun v => f v=i).card
    rw [eq]; exact multiple Y.val Y.property
  have count (T : Finset V) : (∑ i : Fin 3,(T.filter fun v => f v=i).card)=T.card := by
    have eq := sum_fiberwise_of_maps_to (s:=T) (t:=(univ : Finset (Fin 3))) (g:=f)
      (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
    simpa only [sum_const,Nat.nsmul_eq_mul,mul_one] using eq
  have sum3 (g : Fin 3 → ℕ) : (∑ i,g i)=g 0+g 1+g 2 := by
    rw [show (univ : Finset (Fin 3))={0,1,2} by decide]
    simp [add_assoc]
  have total : k 0+k 1+k 2=8 := by
    have h := (count P).trans pc
    change (∑ i : Fin 3,k i)=8 at h
    exact (sum3 k).symm.trans h
  have l0 := kl 0; have l1 := kl 1; have l2 := kl 2
  let a : Fin 5 := ⟨k 0,by omega⟩
  let b : Fin 5 := ⟨k 1,by omega⟩
  let c : Fin 5 := ⟨k 2,by omega⟩
  let weight := TracePeel17.wt a b c
  have weigh (v) : (mask G P v).card=weight (Q v) := by
    have fiber (i) : ((mask G P v).filter fun w => f w=i).card=if i∈Q v then k i else 0 := by
      split
      next seen =>
        obtain ⟨t,tm,ft⟩ := mem_image.mp seen
        apply congrArg Finset.card
        apply Subset.antisymm (filter_subset_filter _ inter_subset_right)
        intro w wm
        obtain ⟨wp,fw⟩ := mem_filter.mp wm
        have row := same t w (mem_inter.mp tm).2 wp (ft.trans fw.symm)
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨symN G (row ▸ symN G (mem_inter.mp tm).1),wp⟩,fw⟩
      next off =>
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro w wm
        exact off (mem_image.mpr ⟨w,(mem_filter.mp wm).1,(mem_filter.mp wm).2⟩)
    rw [←count (mask G P v),sum_congr rfl (fun i _ => fiber i),sum3]
    rfl
  have degrees (v) (vm : v∈U) : (H v).card+weight (Q v)=6 := by
    have first := mask_add G v L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub,two v vm] at first
    have second := mask_add G v B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ v).card=G.degree v by simp [mask],
      full v vm,first,weigh v] at second
    change 8=2+(H v).card+weight (Q v) at second
    omega
  have recover (x y) (eq : Q x=Q y) : tag G P x=tag G P y := by
    have step (i j) (le : Q i⊆Q j) : tag G P i⊆tag G P j := by
      intro Y ym
      obtain ⟨v,vm,rfl⟩ := mem_image.mp ym
      obtain ⟨w,wm,eq'⟩ := mem_image.mp (le (mem_image_of_mem f vm))
      exact mem_image.mpr ⟨w,wm,same w v (mem_inter.mp wm).2 (mem_inter.mp vm).2 eq'⟩
    exact Subset.antisymm (step x y eq.le) (step y x eq.ge)
  have distinct (x) (xm : x∈U) : Set.InjOn Q (H x) := by
    intro v vm w wm eq
    obtain ⟨vx,vu⟩ := mem_inter.mp vm
    obtain ⟨wx,wu⟩ := mem_inter.mp wm
    have vr := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp vx) (two x xm) (two v vu)
    have wr := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp wx) (two x xm) (two w wu)
    exact same_traces G sat B L lc two unique vu wu (vr.trans wr.symm) (recover v w eq)
  have dis (x y) (xy : G.Adj x y) : Disjoint (Q x) (Q y) := by
    apply Finset.disjoint_left.mpr
    intro s sx sy
    obtain ⟨v,vm,fv⟩ := mem_image.mp sx
    obtain ⟨w,wm,fw⟩ := mem_image.mp sy
    have row := same v w (mem_inter.mp vm).2 (mem_inter.mp wm).2 (fv.trans fw.symm)
    have xv : x∈N G v := symN G (mem_inter.mp vm).1
    rw [row] at xv
    exact neighbor_independent G sat.prop w x y xv (symN G (mem_inter.mp wm).1) xy
  let A := U.filter fun v => (H v).Nonempty
  let K := A.image Q
  have live (s) (sm : s∈K) : weight s<6 := by
    obtain ⟨x,xm,rfl⟩ := mem_image.mp sm
    obtain ⟨xu,xh⟩ := mem_filter.mp xm
    have d := degrees x xu; have h := card_pos.mpr xh; omega
  have fits (s) (sm : s∈K) : 6-weight s≤(K.filter fun t => Disjoint s t).card := by
    obtain ⟨x,xm,rfl⟩ := mem_image.mp sm
    have xu := (mem_filter.mp xm).1
    have incl : (H x).image Q⊆K.filter fun t => Disjoint (Q x) t := by
      intro t tm; obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
      obtain ⟨vx,vu⟩ := mem_inter.mp vm
      have va : v∈A := mem_filter.mpr ⟨vu,⟨x,mem_inter.mpr ⟨symN G vx,xu⟩⟩⟩
      exact mem_filter.mpr ⟨mem_image_of_mem Q va,dis x v ((G.mem_neighborFinset _ _).mp vx)⟩
    have bound := card_le_card incl
    rw [card_image_of_injOn (distinct x xu)] at bound
    have d := degrees x xu; omega
  have none := TracePeel17.survive weight K live fits 4
  rw [show TracePeel17.pool weight 4=∅ from TracePeel17.exhausted a b c l0 l1 l2 total] at none
  intro x xm y ym _ xy
  have va : x∈A := mem_filter.mpr ⟨xm,⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ym⟩⟩⟩
  exact notMem_empty _ (none (mem_image_of_mem Q va))

#print axioms independent_three_classes

/-- With three row types, omitting one type leaves at most two. Two distinct
six-element traces among at most eleven available vertices would have to be
both incomparable and intersecting, which needs at least three available types. -/
private theorem forbidden_row (W D L R : Finset V) (dc : D.card≤12)
    (unique : ∀ x∈W,∀ y,N G y=N G x → y=x)
    (outside : ∀ x∈W,x∉L) (lows : ∀ x∈W,mask G L x=R)
    (cover : ∀ x∈W,N G x⊆L∪D) (size : ∀ x∈W,(mask G D x).card=6)
    (rows : (D.image (fun v => N G v\L)).card≤3)
    (z : V) (zd : z∈D) (avoid : ∀ x∈W,z∉N G x) : W.card≤1 := by
  classical
  let row (v : V) := N G v\L
  let C (x : V) := mask G D x
  let T (x : V) := (C x).image row
  let J := D.image row
  have incl (x) : T x⊆J := image_subset_image inter_subset_right
  have see (x) (xm : x∈W) (v) (vd : v∈D) (seen : row v∈T x) : v∈C x := by
    obtain ⟨t,tm,eq⟩ := mem_image.mp seen
    have h : x∈row t := mem_sdiff.mpr ⟨symN G (mem_inter.mp tm).1,outside x xm⟩
    exact mem_inter.mpr ⟨symN G (mem_sdiff.mp (eq ▸ h)).1,vd⟩
  have recover (x y) (xm : x∈W) (ym : y∈W) (sub : T x⊆T y) : x=y := by
    have cin : C x⊆C y := fun v vm => see y ym v (mem_inter.mp vm).2 (sub (mem_image_of_mem row vm))
    have eq := eq_of_subset_of_card_le cin ((size y ym).trans (size x xm).symm).le
    have split (v) (vm : v∈W) : N G v=mask G L v∪C v := by
      change N G v=N G v∩L∪(N G v∩D)
      rw [←inter_union_distrib_left,inter_eq_left.mpr (cover v vm)]
    exact unique y ym x (by rw [split x xm,split y ym,lows x xm,lows y ym,eq])
  have off (x) (xm : x∈W) : row z∉T x := fun h => avoid x xm (mem_inter.mp (see x xm z zd h)).1
  apply card_le_one.mpr
  intro x xm y ym
  by_contra ne
  obtain ⟨i,ix,iy⟩ := Finset.not_subset.mp (fun h => ne (recover x y xm ym h))
  obtain ⟨j,jy,jx⟩ := Finset.not_subset.mp (fun h => ne (recover y x ym xm h).symm)
  have subD (v) (vm : v∈W) : C v⊆D.erase z := fun w wm => mem_erase.mpr
    ⟨fun eq => avoid v vm (eq ▸ (mem_inter.mp wm).1),(mem_inter.mp wm).2⟩
  have overlap : ¬Disjoint (C x) (C y) := by
    intro dis
    have h := card_le_card (union_subset (subD x xm) (subD y ym))
    rw [card_union_of_disjoint dis,card_erase_of_mem zd] at h
    have sx : (C x).card=6 := size x xm
    have sy : (C y).card=6 := size y ym; omega
  obtain ⟨v,vx,vy⟩ := Finset.not_disjoint_iff.mp overlap
  have kx : row v∈T x := mem_image_of_mem _ vx
  have ky : row v∈T y := mem_image_of_mem _ vy
  have znx := off x xm; have zny := off y ym
  have diff1 : i≠j := fun e => iy (e ▸ jy)
  have diff2 : i≠row v := fun e => iy (e ▸ ky)
  have diff3 : j≠row v := fun e => jx (e ▸ kx)
  have zi : i≠row z := fun e => znx (e ▸ ix)
  have zj : j≠row z := fun e => zny (e ▸ jy)
  have zk : row v≠row z := fun e => znx (e ▸ kx)
  have setIn : ({i,j,row v,row z} : Finset _)⊆J := insert_subset (incl x ix)
    (insert_subset (incl y jy) (insert_subset (incl x kx) (singleton_subset_iff.mpr (mem_image_of_mem _ zd))))
  have h := card_le_card setIn
  simp [diff1,diff2,diff3,zi,zj,zk] at h
  change J.card≤3 at rows
  omega
/-- In the three-class degree-five case a counterexample has exactly two low edges,
and every repeated vertex sees at most one low. -/
theorem three_class_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun v => G.degree v<8
    let P := Bᶜ
    let M := (B\L).filter fun v => (G.neighborFinset v∩L).card=1
    let A := P.filter fun v => (G.neighborFinset v∩L).card=1
    (G.induce (L : Set V)).edgeFinset.card=2 ∧ (∃ t,G.Adj p t ∧ G.degree t=7) ∧
      (∀ v∈P,(G.neighborFinset v∩L).card≤1) ∧
      ((M.card=1 ∧ A.card=3) ∨ (M.card=2 ∧ A.card=4)) := by
  classical
  intro B L P M A
  let U := B\L
  let D := P∪M
  let e := (G.induce (L : Set V)).edgeFinset.card
  change P.card=8 at pc
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨zero,budget,_,cases⟩ := EighteenCut85.seventeen_types_frontier_85 G sat order mass cap types p dp bad
  change e=0 → M.card=0 at zero
  change 2*e+M.card+10≤2*P.card at budget
  have jc : (P.image (N G)).card=3 := by
    rcases cases with h|h|h|h
    · have eq : P.card=7 := h.1; omega
    · exact h.2
    all_goals have eq : P.card=_ := h.1; omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=10 := by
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
    have ind := independent_three_classes G sat B L lc sub only full (fun v vu => two v vu (fun m => empty ⟨v,m⟩))
      pc jc (repeated_class_size G P rfl)
    have ub := ind.card_le_indepNum.trans_eq (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad)
    change U.card≤8 at ub; omega
  obtain ⟨x,xm⟩ := existsM
  have pos := card_pos.mpr (show M.Nonempty from ⟨x,xm⟩)
  obtain ⟨t,pt,dt⟩ := (contacts x (mem_filter.mp xm).1).2.2 (mem_filter.mp xm).2
  have ec2 : e≠1 := by
    intro ec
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
    have small : (D.image row).card≤3 := by
      have eq : P.image row=(P.image (N G)).image (fun Y => Y\L) := by rw [image_image]; rfl
      exact (card_le_card codes).trans (eq ▸ card_image_le.trans_eq jc)
    have uniqW (v) (vw : v∈W) := only v (mem_sdiff.mp (mem_sdiff.mp vw).1).1
    have out (v) (vw : v∈W) : v∉L := (mem_sdiff.mp (mem_sdiff.mp vw).1).2
    have width := (common_width G W D L R uniqW out wr cover size small).1
    have dc : D.card≤12 := by
      have ub := card_union_le P M
      change D.card≤P.card+M.card at ub
      omega
    obtain ⟨c,d,cd,rdef⟩ := card_eq_two.mp rsz
    have cm : c∈R := rdef.symm ▸ mem_insert_self _ _
    have dm : d∈R := rdef.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have deg7 (v) (vm : v∈R) : G.degree v=7 := by
      obtain ⟨only5,zero6,_⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad
      have ne : v≠p := fun eq => (mem_sdiff.mp vm).2 (eq ▸ mem_insert_self _ _)
      have no5 : G.degree v≠5 := fun m => ne (only5 v m)
      have no6 : G.degree v≠6 := fun m => notMem_empty v
        (card_eq_zero.mp zero6 ▸ (mem_filter.mpr ⟨mem_univ v,m⟩ : v∈univ.filter fun i => G.degree i=6))
      have ub : G.degree v<8 := (mem_filter.mp (mem_sdiff.mp vm).1).2
      have lb := floor v; omega
    have existsZ : ∃ z∈P,∃ l∈R,z∈N G l := by
      by_contra! miss
      have inside (l) (lm : l∈R) : N G l⊆U := by
        intro v vm
        have vl : v∉L := fun h => (mem_sdiff.mp lm).2
          (ends l (mem_sdiff.mp lm).1 v h ((G.mem_neighborFinset _ _).mp vm))
        have vp : v∉P := fun h => miss v h l lm vm
        exact mem_sdiff.mpr ⟨notMem_compl.mp vp,vl⟩
      have common : N G c∩N G d⊆W := by
        intro v vm
        obtain ⟨vc,vd⟩ := mem_inter.mp vm
        have vu := inside c cm vc
        have inc : R⊆mask G L v := rdef.symm ▸ insert_subset
          (mem_inter.mpr ⟨symN G vc,(mem_sdiff.mp cm).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G vd,(mem_sdiff.mp dm).1⟩))
        have eq := eq_of_subset_of_card_le inc ((contacts v vu).2.1.trans_eq rsz.symm)
        have no (l) (lm : l∈E) (lv : v∈N G l) : False := by
          have lR : l∈R := eq.symm ▸ (mem_inter.mpr ⟨symN G lv,es lm⟩ : l∈mask G L v)
          exact (mem_sdiff.mp lR).2 lm
        exact mem_sdiff.mpr ⟨vu,fun vq => (mem_union.mp vq).elim (no p (mem_insert_self _ _))
          (no t (mem_insert_of_mem (mem_singleton_self _)))⟩
      have un := card_le_card (union_subset (inside c cm) (inside d dm))
      have both := card_le_card common
      have acc := card_union_add_card_inter (N G c) (N G d)
      rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,deg7 c cm,deg7 d dm] at acc
      omega
    obtain ⟨z,zp,l,lr,zl⟩ := existsZ
    have avoid (v) (vw : v∈W) : z∉N G v := by
      have lv : l∈N G v := (mem_inter.mp ((wr v vw).symm ▸ lr : l∈mask G L v)).1
      exact fun zv => neighbor_independent G sat.prop v z l zv lv ((G.mem_neighborFinset _ _).mp zl).symm
    have narrow := forbidden_row G W D L R dc uniqW out wr cover size small z (mem_union_left _ zp) avoid
    have balance := card_sdiff_add_card_inter U Q
    change W.card+(U∩Q).card=U.card at balance
    obtain ⟨i,il,k,kl,ik,_,T,tc,ts,rt⟩ := repl x xm
    have tq : T⊆Q := fun w wm => soleHit _ k (ends k kl i il ik.symm) (rt w wm).1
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
  have ec : e=2 := by by_cases h : e=0 <;> omega
  let n := ∑ v∈P,(mask G L v).card
  have vol := (EighteenCut85.seventeen_types_frontier_85 G sat order mass cap types p dp bad).2.2.1
  change n+2*e+10=2*P.card+M.card at vol
  have tight := NineteenPairs85.disjoint_replacement_budget_85 G sat order mass cap
    (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1 bad
  change 2*M.card≤A.card at tight
  let d := fun v => (mask G L v).card
  have single (v) (vm : v∈P) : d v≤1 := by
    by_contra! more
    have count := sum_le_sum (s:=P) (fun w (_ : w∈P) => show
      (if d w=1 then 1 else 0)+(if w=v then 2 else 0)≤d w by
        by_cases eq : w=v
        · subst w; simp [show d v≠1 by omega]; omega
        · simp [eq]; split <;> omega)
    rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_ite_eq',if_pos vm] at count
    change A.card+2≤n at count; omega
  have ac : A.card=n := by
    change (P.filter fun x => d x=1).card=∑ x∈P,d x
    have eq := sum_congr (s₁:=P) rfl (fun w (wm : w∈P) => show (if d w=1 then 1 else 0)=d w by
      have one := single w wm
      split <;> omega)
    simpa only [sum_boole,Nat.cast_id] using eq
  exact ⟨ec,⟨t,pt,dt⟩,single,by omega⟩

#print axioms three_class_frontier_85


/-- A four-point set closed under repeated rows splits into even neighbourhood
counts. Both the neighbours and their complement are unions of twin classes. -/
private theorem even_four (T : Finset V) (tc : T.card=4)
    (tw : ∀ t∈T,∃ u∈T,u≠t ∧ N G u=N G t) (v : V) : 2 ∣ (mask G T v).card := by
  classical
  let C := mask G T v
  have notOne (Z : Finset V) (rep : ∀ t∈Z,∃ u∈Z,u≠t) : Z.card≠1 := by
    intro h
    obtain ⟨t,eq⟩ := card_eq_one.mp h
    obtain ⟨u,um,ne⟩ := rep t (eq.symm ▸ mem_singleton_self _)
    exact ne (mem_singleton.mp (eq ▸ um))
  have agree (u t) (eq : N G u=N G t) : u∈N G v ↔ t∈N G v := by
    exact ⟨fun m => symN G (eq ▸ (symN G m : v∈N G u)),fun m => symN G (eq.symm ▸ (symN G m : v∈N G t))⟩
  have inside := notOne C (by
    intro t tm
    obtain ⟨u,um,ne,row⟩ := tw t (mem_inter.mp tm).2
    exact ⟨u,mem_inter.mpr ⟨(agree u t row).mpr (mem_inter.mp tm).1,um⟩,ne⟩)
  have outside := notOne (T\C) (by
    intro t tm
    obtain ⟨u,um,ne,row⟩ := tw t (mem_sdiff.mp tm).1
    exact ⟨u,mem_sdiff.mpr ⟨um,fun h => (mem_sdiff.mp tm).2 (mem_inter.mpr
      ⟨(agree u t row).mp (mem_inter.mp h).1,(mem_sdiff.mp tm).1⟩)⟩,ne⟩)
  have eq := card_sdiff_add_card_eq_card (inter_subset_right : C⊆T)
  change (T\C).card+C.card=T.card at eq
  change 2∣C.card
  omega

private theorem repeat_partner (v : V) (vp : v∈(S G)ᶜ) : ∃ u∈(S G)ᶜ,u≠v ∧ N G u=N G v := by
  classical
  have neg : ¬∀ u,N G u=N G v → u=v := fun h => mem_compl.mp vp (mem_filter.mpr ⟨mem_univ _,h⟩)
  push Not at neg
  obtain ⟨u,row,ne⟩ := neg
  exact ⟨u,mem_compl.mpr (fun m => ne ((mem_filter.mp m).2 v row.symm).symm),ne,row⟩

open private disjoint_replacements seven_hit pressure_clash from EighteenCut85

/-- Exactly one full singleton has a single low neighbour, and precisely three
repeated vertices have one, in any remaining eight-vertex obstruction. -/
theorem unique_single_contact_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun v => G.degree v<8
    let P := Bᶜ
    let M := (B\L).filter fun v => (G.neighborFinset v∩L).card=1
    let A := P.filter fun v => (G.neighborFinset v∩L).card=1
    M.card=1 ∧ A.card=3 := by
  classical
  intro B L P M A
  let U := B\L
  let O := U\M
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  change P.card=8 at pc
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=10 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  obtain ⟨edges,_,_,profiles⟩ := three_class_frontier_85 G sat order mass cap types p dp pc bad
  rcases profiles with done|⟨mc,ac⟩
  · exact done
  exfalso
  change M.card=2 at mc
  change A.card=4 at ac
  have mu : M⊆U := filter_subset _ _
  have oc : O.card=8 := by rw [show O=U\M from rfl,card_sdiff_of_subset mu,uc,mc]
  have ec : (G.induce (L : Set V)).edgeFinset.card≤2 := edges.le
  obtain ⟨x,y,xy,ms⟩ := card_eq_two.mp mc
  have xm : x∈M := ms.symm ▸ mem_insert_self _ _
  have ym : y∈M := ms.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have xu := mu xm; have yu := mu ym
  have ou : O⊆U := sdiff_subset
  have ob : O⊆B := ou.trans sdiff_subset
  have full (v) (vu : v∈U) : G.degree v=8 := by
    have h := cap v
    by_contra off
    exact (mem_sdiff.mp vu).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have only (v) (vb : v∈B) : ∀ u,N G u=N G v → u=v := (mem_filter.mp vb).2
  have lows (v) (vu : v∈U) : 1≤(mask G L v).card ∧ (mask G L v).card≤2 ∧
      ((mask G L v).card=1 → ∃ t,G.Adj p t ∧ G.degree t=7) := by
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp v
      (full v vu) (only v (mem_sdiff.mp vu).1) bad
    simpa only [show (N G v).filter (fun i => G.degree i<8)=mask G L v by ext i; simp [L,mask]] using h
  have two (v) (vo : v∈O) : (mask G L v).card=2 := by
    have h := lows v (ou vo)
    have off : (mask G L v).card≠1 := fun m => (mem_sdiff.mp vo).2 (mem_filter.mpr ⟨ou vo,m⟩)
    omega
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  obtain ⟨a,al,b,bl,ab,lx,X,xc,xs,rx⟩ := exchange G sat order mass cap floor bad L rfl x
    (full x xu) (only x (mem_sdiff.mp xu).1) (mem_filter.mp xm).2
  obtain ⟨c,cl,d,dl,cd,ly,Y,yc,ys,ry⟩ := exchange G sat order mass cap floor bad L rfl y
    (full y yu) (only y (mem_sdiff.mp yu).1) (mem_filter.mp ym).2
  change X⊆P at xs
  change Y⊆P at ys
  have separate := disjoint_replacements G sat.prop (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    L X Y x y a c b d xy (only y (mem_sdiff.mp yu).1) (full x xu) al cl ab cd lx ly rx ry
  have pl : Disjoint P L := Finset.disjoint_left.mpr fun v vp vl => mem_compl.mp vp (sub vl)
  have po : Disjoint P O := Finset.disjoint_left.mpr fun v vp vo => mem_compl.mp vp (ob vo)
  have ol : Disjoint O L := Finset.disjoint_left.mpr fun v vo => (mem_sdiff.mp (ou vo)).2
  have xp : x∉P := fun h => mem_compl.mp h (mem_sdiff.mp xu).1
  have yp : y∉P := fun h => mem_compl.mp h (mem_sdiff.mp yu).1
  have xo : x∉O := fun h => (mem_sdiff.mp h).2 xm
  have yo : y∉O := fun h => (mem_sdiff.mp h).2 ym
  have xnot : x∉X := fun h => xp (xs h)
  have ynot : y∉Y := fun h => yp (ys h)
  have cover (v) (vl : v∉L) (vo : v∉O) : v∈P∪{x,y} := by
    by_cases h : v∈P
    · exact mem_union_left _ h
    · have vb : v∈B := notMem_compl.mp h
      have vu : v∈U := mem_sdiff.mpr ⟨vb,vl⟩
      exact mem_union_right _ (ms ▸ (by by_contra off; exact vo (mem_sdiff.mpr ⟨vu,off⟩) : v∈M))
  let F := P\A
  have ap : A⊆P := filter_subset _ _
  have fc : F.card=4 := by rw [show F=P\A from rfl,card_sdiff_of_subset ap,pc,ac]
  have inA (u t) (up : u∈P) (tp : t∈P) (row : N G u=N G t) : u∈A ↔ t∈A := by
    change (u∈P.filter fun v => (N G v∩L).card=1) ↔ (t∈P.filter fun v => (N G v∩L).card=1)
    simp [up,tp,row]
  have twinA (t) (tm : t∈A) : ∃ u∈A,u≠t ∧ N G u=N G t := by
    obtain ⟨u,up,ne,row⟩ := repeat_partner G t (ap tm)
    exact ⟨u,(inA u t up (ap tm) row).mpr tm,ne,row⟩
  have twinF (t) (tm : t∈F) : ∃ u∈F,u≠t ∧ N G u=N G t := by
    obtain ⟨tp,ta⟩ := mem_sdiff.mp tm
    obtain ⟨u,up,ne,row⟩ := repeat_partner G t tp
    exact ⟨u,mem_sdiff.mpr ⟨up,fun h => ta ((inA u t up tp row).mp h)⟩,ne,row⟩
  have even (v) : 2∣(mask G P v).card := by
    have split := mask_add G v A F (show Disjoint A F from disjoint_sdiff)
    rw [show A∪F=P from union_sdiff_of_subset ap] at split
    rw [split]; exact dvd_add (even_four G A ac twinA v) (even_four G F fc twinF v)
  have hit := seven_hit G sat.prop L O P X Y x y lc oc pc xy xp yp (mem_sdiff.mp xu).2 (mem_sdiff.mp yu).2
    (fun _ m => (mem_sdiff.mp (ou m)).2) (fun v m => full v (ou m)) two (fun v m => only v (ob m)) cover pl
    even xc yc xs ys separate (fun v m => (rx v m).2) (fun v m => (ry v m).2)
  have reaches (v i : V) (trace : mask G L v={i}) : v∈N G i :=
    symN G (mem_inter.mp (trace.symm ▸ mem_singleton_self i : i∈mask G L v)).1
  have triple (v i j : V) (T : Finset V) (t : mask G L v={i})
      (rep : ∀ u∈T,mask G L u={j}) : insert v T⊆N G i∪N G j :=
    insert_subset (mem_union_left _ (reaches v i t)) (fun u um => mem_union_right _ (reaches u j (rep u um)))
  have grouped : Disjoint (insert x X) (insert y Y) := by
    apply disjoint_insert_left.mpr
    constructor
    · simpa [xy] using (show x∉Y from fun m => xp (ys m))
    · exact disjoint_insert_right.mpr ⟨fun m => yp (xs m),separate⟩
  obtain ⟨q,pq,dq⟩ := (lows x xu).2.2 (mem_filter.mp xm).2
  apply pressure_clash G sat.prop L O (insert x X) (insert y Y) a b c d p q lc oc two ol
    (by rw [card_insert_of_notMem xnot]; omega) (by rw [card_insert_of_notMem ynot]; omega) grouped
    (disjoint_insert_left.mpr ⟨(mem_sdiff.mp xu).2,pl.mono_left xs⟩)
    (disjoint_insert_left.mpr ⟨(mem_sdiff.mp yu).2,pl.mono_left ys⟩)
    (disjoint_insert_left.mpr ⟨xo,po.mono_left xs⟩) (disjoint_insert_left.mpr ⟨yo,po.mono_left ys⟩)
    (triple x a b X lx (fun v m => (rx v m).1)) (triple y c d Y ly (fun v m => (ry v m).1))
    al bl cl dl (mem_filter.mpr ⟨mem_univ _,by omega⟩) (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    ab cd pq dp (fun v m => by have h : G.degree v<8 := (mem_filter.mp m).2; omega) ec (fun i il j jl ij => hit i j il jl ij)


#print axioms unique_single_contact_85

omit [Fintype V] in
/-- A set of three vertices in which every row has a second representative
consists of a single class. -/
private theorem constant_three {ι : Type*} (f : V → ι) (T : Finset V) (tc : T.card=3)
    (tw : ∀ t∈T,∃ u∈T,u≠t ∧ f u=f t) (x) (xm : x∈T) (y) (ym : y∈T) : f x=f y := by
  classical
  by_contra ne
  obtain ⟨u,um,ux,fu⟩ := tw x xm
  obtain ⟨v,vm,vy,fv⟩ := tw y ym
  have dis : Disjoint ({u,x} : Finset V) {v,y} := by
    apply Finset.disjoint_left.mpr
    intro z zs zt; simp only [mem_insert,mem_singleton] at zs zt
    rcases zs with h|h <;> rcases zt with h'|h' <;> exact ne (by grind)
  have h := card_le_card (union_subset (insert_subset um (singleton_subset_iff.mpr xm))
    (insert_subset vm (singleton_subset_iff.mpr ym)))
  rw [card_union_of_disjoint dis,card_pair ux,card_pair vy,tc] at h
  omega

private theorem unique_six (W D L R H : Finset V) (dc : D.card=9) (hc : H.card=4) (hd : H⊆D)
    (unique : ∀ x∈W,∀ y,N G y=N G x → y=x) (outside : ∀ x∈W,x∉L)
    (lows : ∀ x∈W,mask G L x=R) (cover : ∀ x∈W,N G x⊆L∪D)
    (size : ∀ x∈W,(mask G D x).card=6)
    (tw : ∀ t∈D,∃ u∈D,u≠t ∧ N G u\L=N G t\L)
    (group : ∀ u∈H,∀ t∈H,N G u\L=N G t\L) : W.card≤1 := by
  classical
  let row := fun t => N G t\L
  let C (x : V) := D\(mask G D x)
  have nc (x) (xm : x∈W) : (C x).card=3 := by
    rw [show C x=D\(mask G D x) from rfl,card_sdiff_of_subset (show mask G D x⊆D from inter_subset_right),dc,size x xm]
  have same (x) (xm : x∈W) (t u) (tm : t∈C x) (ud : u∈D) (eq : row u=row t) : u∈C x := by
    apply mem_sdiff.mpr; refine ⟨ud,?_⟩
    intro seen
    have xu : x∈row u := mem_sdiff.mpr ⟨symN G (mem_inter.mp seen).1,outside x xm⟩
    exact (mem_sdiff.mp tm).2 (mem_inter.mpr ⟨symN G (mem_sdiff.mp (eq ▸ xu)).1,(mem_sdiff.mp tm).1⟩)
  have constant (x) (xm : x∈W) := constant_three row (C x) (nc x xm) (by
    intro t tm
    obtain ⟨u,ud,ne,eq⟩ := tw t (mem_sdiff.mp tm).1
    exact ⟨u,same x xm t u tm ud eq,ne,eq⟩)
  have inRest (x) (xm : x∈W) : C x⊆D\H := by
    intro t tm
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp tm).1,?_⟩
    intro th
    have inc : H⊆C x := fun u uh => same x xm t u tm (hd uh) (group u uh t th)
    have h := card_le_card inc; rw [hc,nc x xm] at h; omega
  apply card_le_one.mpr
  intro x xm y ym
  have intersect : ¬Disjoint (C x) (C y) := by
    intro dis
    have h := card_le_card (union_subset (inRest x xm) (inRest y ym))
    rw [card_union_of_disjoint dis,nc x xm,nc y ym,card_sdiff_of_subset hd,dc,hc] at h
    omega
  obtain ⟨t,tx,ty⟩ := Finset.not_disjoint_iff.mp intersect
  have inc : C x⊆C y := fun u ux => same y ym t u ty (mem_sdiff.mp ux).1 (constant x xm u ux t tx)
  have eq := eq_of_subset_of_card_le inc ((nc y ym).trans (nc x xm).symm).le
  have masks : mask G D x=mask G D y := by
    have complement (v) : D\C v=mask G D v := Finset.sdiff_sdiff_eq_self inter_subset_right
    rw [←complement x,←complement y,eq]
  have split (v) (vm : v∈W) : N G v=mask G L v∪mask G D v := by
    change N G v=N G v∩L∪(N G v∩D)
    rw [←inter_union_distrib_left,inter_eq_left.mpr (cover v vm)]
  exact unique y ym x (by rw [split x xm,split y ym,lows x xm,lows y ym,masks])

omit [Fintype V] in
private theorem second_edge (L : Finset V) (ec : (G.induce (L : Set V)).edgeFinset.card=2)
    (a b : V) (al : a∈L) (bl : b∈L) (ab : G.Adj a b) :
    ∃ i∈L,∃ j∈L,G.Adj i j ∧ ({i,j} : Finset V)≠{a,b} := by
  classical
  let H := G.induce (L : Set V)
  let A : (L : Set V) := ⟨a,al⟩
  let B : (L : Set V) := ⟨b,bl⟩
  have h : s(A,B)∈H.edgeFinset := H.mem_edgeFinset.mpr (show H.Adj A B from ab)
  obtain ⟨e,em⟩ := card_pos.mp (show 0<(H.edgeFinset.erase s(A,B)).card by rw [card_erase_of_mem h,ec]; decide)
  induction e using Sym2.inductionOn with
  | _ i j =>
    have ij : G.Adj i.val j.val := H.mem_edgeFinset.mp (mem_of_mem_erase em)
    refine ⟨i.val,i.property,j.val,j.property,ij,?_⟩
    intro eq
    have ie : i.val∈({a,b} : Finset V) := eq ▸ mem_insert_self _ _
    have je : j.val∈({a,b} : Finset V) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    apply (mem_erase.mp em).1
    apply Sym2.eq_iff.mpr
    simp only [mem_insert,mem_singleton] at ie je
    rcases ie with ia|ib <;> rcases je with ja|jb
    · exact False.elim (ij.ne (ia.trans ja.symm))
    · exact .inl ⟨Subtype.ext ia,Subtype.ext jb⟩
    · exact .inr ⟨Subtype.ext ib,Subtype.ext ja⟩
    · exact False.elim (ij.ne (ib.trans jb.symm))
/-- With seventeen distinct rows, eight vertices in repeated neighbourhood
classes suffice for the seventeen-edge cut. -/
theorem eight_repeated_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=8) :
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
  change P.card=8 at pc
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=10 := by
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
  let A := P.filter fun v => (mask G L v).card=1
  obtain ⟨mc,ac⟩ := unique_single_contact_85 G sat order mass cap types p dp pc bad
  change M.card=1 at mc
  change A.card=3 at ac
  obtain ⟨ec,_,_,_⟩ := three_class_frontier_85 G sat order mass cap types p dp pc bad
  change e=2 at ec
  obtain ⟨x,meq⟩ := card_eq_one.mp mc
  have xm : x∈M := meq.symm ▸ mem_singleton_self x
  have xu := (mem_filter.mp xm).1
  have xp : x∉P := fun m => mem_compl.mp m (mem_sdiff.mp xu).1
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  obtain ⟨i,il,z,zl,iz,lx,T,tc,ts,rt⟩ := exchange G sat order mass cap floor bad L rfl x
    (full x xu) (only x (mem_sdiff.mp xu).1) (mem_filter.mp xm).2
  obtain ⟨y,yt⟩ := card_pos.mp (show 0<T.card by omega)
  have ap : A⊆P := filter_subset _ _
  have ya : y∈A := mem_filter.mpr ⟨ts yt,by rw [(rt y yt).1,card_singleton]⟩
  have sameA := constant_three (N G) A ac (by
    intro v va
    obtain ⟨u,up,ne,row⟩ := repeat_partner G v (ap va)
    have low : (mask G L u).card=1 := by
      change (N G u∩L).card=1; rw [row]; exact (mem_filter.mp va).2
    exact ⟨u,mem_filter.mpr ⟨up,low⟩,ne,row⟩)
  let E : Finset V := {i,z}
  let Q := N G i∪N G z
  let W := U\Q
  let R := L\E
  let H := insert x A
  have es : E⊆L := insert_subset il (singleton_subset_iff.mpr zl)
  have esz : E.card=2 := card_pair iz.ne
  have rsz : R.card=2 := by rw [show R=L\E from rfl,card_sdiff_of_subset es,lc,esz]
  have xq : x∈Q := mem_union_left _ (symN G (mem_inter.mp (lx.symm ▸ mem_singleton_self i : i∈mask G L x)).1)
  have aq : A⊆Q := by
    intro v va
    have zy : z∈N G y := (mem_inter.mp ((rt y yt).1.symm ▸ mem_singleton_self z : z∈mask G L y)).1
    have eq := sameA y ya v va
    rw [eq] at zy; exact mem_union_right _ (symN G zy)
  have mq : M⊆Q := by rw [meq]; exact singleton_subset_iff.mpr xq
  have wr (v) (vw : v∈W) : mask G L v=R := by
    obtain ⟨vu,vq⟩ := mem_sdiff.mp vw
    have tv := two v vu (fun m => vq (mq m))
    apply eq_of_subset_of_card_le _ (rsz.trans tv.symm).le
    intro i im
    refine mem_sdiff.mpr ⟨(mem_inter.mp im).2,?_⟩
    have seen := symN G (mem_inter.mp im).1
    intro ie; rcases mem_insert.mp ie with h|h
    · exact vq (mem_union_left _ (h ▸ seen))
    · exact vq (mem_union_right _ (mem_singleton.mp h ▸ seen))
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
    have pn : i∈mask G L w := eq.symm ▸ mem_insert_self _ _
    have tn : z∈mask G L w := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact neighbor_independent G sat.prop w i z (mem_inter.mp pn).1 (mem_inter.mp tn).1 iz
  have disLD : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro v vl vd; rcases mem_union.mp vd with vp|vm
    · exact mem_compl.mp vp (sub vl)
    · exact (mem_sdiff.mp (mem_filter.mp vm).1).2 vl
  have size (v) (vw : v∈W) : (mask G D v).card=6 := by
    have acc := mask_add G v L D disLD
    have all : mask G (L∪D) v=N G v := inter_eq_left.mpr (cover v vw)
    rw [all,G.card_neighborFinset_eq_degree,full v (mem_sdiff.mp vw).1,wr v vw,rsz] at acc; omega
  have deq : D=insert x P := by simp [D,meq,union_comm]
  have dc : D.card=9 := by rw [deq,card_insert_of_notMem xp,pc]
  have hc : H.card=4 := by rw [show H=insert x A from rfl,card_insert_of_notMem (fun m => xp (ap m)),ac]
  have hd : H⊆D := deq.symm ▸ insert_subset_insert x ap
  let row := fun v => N G v\L
  have hx (v) (vh : v∈H) : row v=row x := by
    rcases mem_insert.mp vh with h|va
    · rw [h]
    · exact (congrArg (fun r : Finset V => r\L) (sameA v va y ya)).trans (rt y yt).2
  have tw (v) (vd : v∈D) : ∃ u∈D,u≠v ∧ row u=row v := by
    rcases mem_union.mp vd with vp|vm
    · obtain ⟨u,up,ne,eq⟩ := repeat_partner G v vp
      exact ⟨u,mem_union_left _ up,ne,congrArg (fun r : Finset V => r\L) eq⟩
    · have xv := mem_singleton.mp (meq ▸ vm)
      subst v
      exact ⟨y,mem_union_left _ (ts yt),fun h => xp (h ▸ ts yt),(rt y yt).2⟩
  have width := unique_six G W D L R H dc hc hd
    (fun v vw => only v (mem_sdiff.mp (mem_sdiff.mp vw).1).1)
    (fun v vw => (mem_sdiff.mp (mem_sdiff.mp vw).1).2) wr cover size tw
    (fun u uh v vh => (hx u uh).trans (hx v vh).symm)
  have balance := card_sdiff_add_card_inter U Q
  change W.card+(U∩Q).card=U.card at balance
  have eqs : E⊆Q := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr iz.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr iz)))
  have pack (K : Finset V) (kl : K⊆L) (kq : K⊆Q) : K.card+(U∩Q).card+A.card≤Q.card := by
    have ku : Disjoint K (U∩Q) := Finset.disjoint_left.mpr fun v vk vu => (mem_sdiff.mp (mem_inter.mp vu).1).2 (kl vk)
    have ka : Disjoint K A := Finset.disjoint_left.mpr fun v vk va => mem_compl.mp (ap va) (sub (kl vk))
    have ua : Disjoint (U∩Q) A := Finset.disjoint_left.mpr fun v vu va => mem_compl.mp (ap va) (mem_sdiff.mp (mem_inter.mp vu).1).1
    have h := card_le_card (union_subset (union_subset kq (inter_subset_right : U∩Q⊆Q)) aq)
    change ((K∪(U∩Q))∪A).card≤Q.card at h
    rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨ka,ua⟩),card_union_of_disjoint ku] at h
  have dis : Disjoint (N G i) (N G z) := Finset.disjoint_left.mpr fun v vi vz =>
    neighbor_independent G sat.prop v i z (symN G vi) (symN G vz) iz
  have qc : Q.card≤14 := by
    change (N G i∪N G z).card≤14
    rw [card_union_of_disjoint dis,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree]
    have di : G.degree i<8 := (mem_filter.mp il).2
    have dz : G.degree z<8 := (mem_filter.mp zl).2; omega
  have closed (v) (vl : v∈L) (vq : v∈Q) : v∈E := by
    by_contra off
    have h := pack (insert v E) (insert_subset vl es) (insert_subset vq eqs)
    rw [card_insert_of_notMem off,esz] at h; omega
  have near (v u) (vu : G.Adj v u) (ue : u∈E) : v∈Q := by
    rcases mem_insert.mp ue with h|h
    · exact mem_union_left _ (h ▸ (G.mem_neighborFinset _ _).mpr vu.symm)
    · exact mem_union_right _ (mem_singleton.mp h ▸ (G.mem_neighborFinset _ _).mpr vu.symm)
  obtain ⟨a,al,b,bl,ab,ne⟩ := second_edge G L ec i z il zl iz
  have na : a∉E := by
    intro ae
    have be := closed b bl (near b a ab.symm ae)
    exact ne (eq_of_subset_of_card_le (insert_subset ae (singleton_subset_iff.mpr be)) (by rw [card_pair ab.ne,esz]))
  have nb : b∉E := fun be => na (closed a al (near a b ab be))
  have empty : W=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v vw
    have ar : a∈R := mem_sdiff.mpr ⟨al,na⟩
    have br : b∈R := mem_sdiff.mpr ⟨bl,nb⟩
    exact neighbor_independent G sat.prop v a b (mem_inter.mp ((wr v vw).symm ▸ ar : a∈mask G L v)).1
      (mem_inter.mp ((wr v vw).symm ▸ br : b∈mask G L v)).1 ab
  have count := pack E es eqs
  rw [empty,card_empty] at balance; omega

#print axioms eight_repeated_cut_85

/-- Exactly seventeen types now leave only four repeated classes on nine
vertices or five pairs on ten vertices. -/
theorem seventeen_final_pairs_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let P := (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ
    let J := P.image (fun v => G.neighborFinset v)
    (P.card=9 ∧ J.card=4) ∨ (P.card=10 ∧ J.card=5) := by
  classical
  intro P J
  rcases TwoClasses17.seventeen_remaining_85 G sat order mass cap types p dp bad with h|h
  · exact (bad (eight_repeated_cut_85 G sat order mass cap types p dp h.1)).elim
  · exact h

#print axioms seventeen_final_pairs_85

end Erdos23AdjacentNine.ThreeClasses17
