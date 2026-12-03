import FourClasses17

/-! Four repeat classes of weights 3, 2, 2, 2. -/
open Finset
open scoped Classical
namespace Erdos23AdjacentNine.FourTraceGraph17
open private N S symN fiberSum from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private tag complementary same_traces from NineteenPairs85
open private tag_weight from TriplePairs18
open private repeated_class_size from ContactBudget85
open private common_of_nonedge from ThreeSevens85
open private pool need capacity from FourClasses17
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem triple_weight (P : Finset V) (pc : P.card=9)
    (jc : (P.image (N G)).card=4)
    (multiple : ∀ Y∈P.image (N G),2≤(P.filter fun x => N G x=Y).card) :
    ∃ T∈P.image (N G),∀ Y∈P.image (N G),
      (P.filter fun x => N G x=Y).card=2+(if Y=T then 1 else 0) := by
  classical
  let J := P.image (N G)
  let f := fun Y => (P.filter fun x => N G x=Y).card
  have sum := fiberSum G P
  change (∑ Y∈J,f Y)=P.card at sum
  change J.card=4 at jc
  change ∀ Y∈J,2≤f Y at multiple
  obtain ⟨T,tm,three⟩ : ∃ T∈J,3≤f T := by
    by_contra! h
    have z := sum_le_sum (s:=J) (fun y m => Nat.le_of_lt_succ (h y m))
    rw [sum_const,Nat.nsmul_eq_mul,jc,sum,pc] at z; omega
  have tail := sum_erase_add J f tm
  rw [sum,pc] at tail
  have lo (Y) (m : Y∈J.erase T) := multiple Y (mem_of_mem_erase m)
  have minSum := sum_le_sum lo
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem tm,jc] at minSum
  have eq3 : f T=3 := by omega
  have eqsum : (∑ _∈J.erase T,2)=∑ Y∈J.erase T,f Y := by
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem tm,jc]; omega
  refine ⟨T,tm,fun Y ym => ?_⟩
  change f Y=_
  by_cases eq : Y=T
  · subst Y; simpa using eq3
  · simpa [eq] using ((sum_eq_sum_iff_of_le lo).mp eqsum Y (mem_erase.mpr ⟨eq,ym⟩)).symm


/-- Across complementary low pairs, disjoint repeated-class traces force an edge.
Every other singleton has a low neighbour, ruling out a common witness there. -/
private theorem across (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (B L : Finset V) (positive : ∀ w∈B\L,(mask G L w).Nonempty)
    (x y : V) (nonempty : (mask G L x).Nonempty) (other : mask G L y=L\mask G L x)
    (dis : Disjoint (tag G Bᶜ x) (tag G Bᶜ y)) : G.Adj x y := by
  classical
  obtain ⟨i,im⟩ := nonempty
  have ne : x≠y := by
    intro eq
    have h : i∈mask G L y := eq ▸ im
    exact (mem_sdiff.mp (other ▸ h)).2 im
  by_contra no
  obtain ⟨w,xw,yw⟩ := common_of_nonedge G sat ne no
  have wx := (G.mem_neighborFinset _ _).mpr xw
  have wy := (G.mem_neighborFinset _ _).mpr yw
  by_cases wl : w∈L
  · have h : w∈mask G L y := mem_inter.mpr ⟨wy,wl⟩
    exact (mem_sdiff.mp (other ▸ h)).2 (mem_inter.mpr ⟨wx,wl⟩)
  by_cases wp : w∈Bᶜ
  · exact Finset.disjoint_left.mp dis
      (mem_image_of_mem (N G) (mem_inter.mpr ⟨wx,wp⟩)) (mem_image_of_mem (N G) (mem_inter.mpr ⟨wy,wp⟩))
  obtain ⟨l,lm⟩ := positive w (mem_sdiff.mpr ⟨notMem_compl.mp wp,wl⟩)
  have la := (G.mem_neighborFinset _ _).mp (mem_inter.mp lm).1
  have off : l∉mask G L x := fun h => neighbor_independent G sat.prop x w l wx (mem_inter.mp h).1 la
  have ly : l∈mask G L y := other.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp lm).2,off⟩
  exact neighbor_independent G sat.prop y w l wy (mem_inter.mp ly).1 la

/-- With nine repeated vertices in four classes, all double-contact singletons
would be independent. -/
theorem independent_four_classes (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (B L : Finset V) (lc : L.card=4) (sub : L⊆B) (uc : (B\L).card=9)
    (unique : ∀ x∈B,∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (full : ∀ x∉L,G.degree x=8) (two : ∀ x∈B\L,(G.neighborFinset x∩L).card=2)
    (pc : Bᶜ.card=9) (jc : (Bᶜ.image (fun v => G.neighborFinset v)).card=4)
    (multiple : ∀ Y∈Bᶜ.image (fun v => G.neighborFinset v),2≤(Bᶜ.filter fun x => G.neighborFinset x=Y).card) :
    G.IsIndepSet (↑(B\L) : Set V) := by
  classical
  let U := B\L
  let P := Bᶜ
  let J := P.image (N G)
  let H := mask G U
  let low := mask G L
  let raw := tag G P
  change J.card=4 at jc
  change U.card=9 at uc
  change ∀ v∈U,(low v).card=2 at two
  obtain ⟨big,bigJ,classes⟩ := triple_weight G P pc jc multiple
  let idx0 := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=4 by simpa using jc)
  let idx := idx0.trans (Equiv.swap (idx0 ⟨big,bigJ⟩) 0)
  let label (Y : Finset V) : Fin 4 := if h : Y∈J then idx ⟨Y,h⟩ else 0
  have big0 : label big=0 := by simp [label,idx]
  have inj : Set.InjOn label J := by
    intro a am b bm eq
    simp only [label,dif_pos (show a∈J from am),dif_pos (show b∈J from bm)] at eq
    exact congrArg Subtype.val (idx.injective eq)
  let Q := fun x => (raw x).image label
  have inJ (x) : raw x⊆J := image_subset_image inter_subset_right
  have recover (x y) (eq : Q x=Q y) : raw x=raw y := by
    have step (a b) (ab : Q a⊆Q b) : raw a⊆raw b := by
      intro v vm
      obtain ⟨w,wm,we⟩ := mem_image.mp (ab (mem_image_of_mem label vm))
      exact inj (inJ b wm) (inJ a vm) we ▸ wm
    exact Subset.antisymm (step x y eq.le) (step y x eq.ge)
  have degrees (x) (xm : x∈U) : (H x).card+(2*(Q x).card+if 0∈Q x then 1 else 0)=6 := by
    have part := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub,two x xm] at part
    have whole := mask_add G x B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],
      full x (mem_sdiff.mp xm).2,part,tag_weight G P big classes x] at whole
    have code : 0∈Q x ↔ big∈raw x := by
      constructor
      · intro m
        obtain ⟨w,wm,h⟩ := mem_image.mp m
        exact inj (inJ x wm) bigJ (h.trans big0.symm) ▸ wm
      · intro m; exact big0 ▸ (mem_image_of_mem label m : label big∈Q x)
    change 8=2+(H x).card+(2*(raw x).card+if big∈raw x then 1 else 0) at whole
    rw [if_congr code rfl rfl,show (Q x).card=(raw x).card from card_image_of_injOn (inj.mono (inJ x))]
    omega
  have dis (x y) (xy : G.Adj x y) : Disjoint (Q x) (Q y) := by
    apply Finset.disjoint_left.mpr
    intro t tx ty
    obtain ⟨a,am,at'⟩ := mem_image.mp tx
    obtain ⟨b,bm,bt⟩ := mem_image.mp ty
    have ab := inj (inJ x am) (inJ y bm) (at'.trans bt.symm)
    obtain ⟨v,vm,va⟩ := mem_image.mp am
    obtain ⟨w,wm,wb⟩ := mem_image.mp bm
    have xv := symN G (mem_inter.mp vm).1
    rw [va.trans (ab.trans wb.symm)] at xv
    exact neighbor_independent G sat.prop w x y xv (symN G (mem_inter.mp wm).1) xy
  intro x xu y yu _ xy
  let R := low x
  let other := L\R
  have flip : L\other=R := Finset.sdiff_sdiff_eq_self (inter_subset_right : R⊆L)
  let side := fun C : Finset V => U.filter fun v => low v=C ∧ 0<(H v).card
  let T := side R
  let Z := side other
  have members (C : Finset V) (v) (vm : v∈side C) : v∈U ∧ low v=C ∧ 0<(H v).card := mem_filter.mp vm
  have nonempty (a b) (am : a∈U) (bm : b∈U) (ab : G.Adj a b) :
      0<(H a).card := card_pos.mpr ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,bm⟩⟩
  have xt : x∈T := mem_filter.mpr ⟨xu,rfl,nonempty x y xu yu xy⟩
  have yz : y∈Z := mem_filter.mpr ⟨yu,complementary G sat.prop L lc xy (two x xu) (two y yu),nonempty y x yu xu xy.symm⟩
  have different : R≠other := by
    intro eq
    have d : Disjoint R other := disjoint_sdiff
    have em : other=∅ := disjoint_self.mp (eq ▸ d : Disjoint other other)
    have sz : R.card=2 := two x xu
    rw [eq,em,card_empty] at sz; omega
  have separate : Disjoint T Z := Finset.disjoint_left.mpr fun v vt vz =>
    different ((members R v vt).2.1.symm.trans (members other v vz).2.1)
  have inject (C : Finset V) : Set.InjOn Q (side C) := by
    intro a am b bm eq
    obtain ⟨au,al,_⟩ := members C a am
    obtain ⟨bu,bl,_⟩ := members C b bm
    exact same_traces G sat B L lc two unique au bu (al.trans bl.symm) (recover a b eq)
  have target (C : Finset V) (v) (vm : v∈side C) : H v⊆side (L\C) := by
    intro w wm
    obtain ⟨vu,vl,_⟩ := members C v vm
    obtain ⟨wv,wu⟩ := mem_inter.mp wm
    have vw := (G.mem_neighborFinset _ _).mp wv
    have wl := complementary G sat.prop L lc vw (two v vu) (two w wu)
    change low w=L\low v at wl
    exact mem_filter.mpr ⟨wu,vl ▸ wl,nonempty w v wu vu vw.symm⟩
  have tz (v) (vm : v∈T) : H v⊆Z := target R v vm
  have zt (v) (vm : v∈Z) : H v⊆T := by
    have h := target other v vm; rw [flip] at h; exact h
  let A := T.image Q
  let D := Z.image Q
  have aSize : A.card=T.card := card_image_of_injOn (inject R)
  have dSize : D.card=Z.card := card_image_of_injOn (inject other)
  have lives (C : Finset V) : (side C).image Q⊆pool := by
    intro t tm
    obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
    obtain ⟨vu,_,pos⟩ := members C v vm
    have eq := degrees v vu; exact mem_filter.mpr ⟨mem_univ _,by split at eq <;> omega⟩
  have exactFit (C F : Finset V) (comp : F=L\C) (neighbours : ∀ v∈side C,H v⊆side F)
      (t) (tm : t∈(side C).image Q) : need t=capacity ((side F).image Q) t := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
    have vu := (members C v vm).1
    have eq : (H v).image Q=((side F).image Q).filter fun k => Disjoint (Q v) k := by
      ext k
      constructor
      · intro km
        obtain ⟨w,wm,rfl⟩ := mem_image.mp km
        exact mem_filter.mpr ⟨mem_image_of_mem _ (neighbours v vm wm),dis v w ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1)⟩
      · intro km
        obtain ⟨m,sep⟩ := mem_filter.mp km
        obtain ⟨w,wm,rfl⟩ := mem_image.mp m
        have rawDis : Disjoint (raw v) (raw w) := Finset.disjoint_left.mpr fun z zv zw =>
          Finset.disjoint_left.mp sep (mem_image_of_mem label zv) (mem_image_of_mem label zw)
        have lowComp : low w=L\low v := by rw [(members F w wm).2.1,(members C v vm).2.1,comp]
        have adj := across G sat B L (fun u um => card_pos.mp (by rw [two u um]; decide)) v w
          (card_pos.mp (by rw [two v vu]; decide)) lowComp rawDis
        exact mem_image_of_mem Q (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,(members F w wm).1⟩)
    have h := congrArg Finset.card eq
    rw [card_image_of_injOn ((inject F).mono (neighbours v vm))] at h
    have d := degrees v vu
    change (H v).card=capacity ((side F).image Q) (Q v) at h
    rw [←h]; unfold need; omega
  have maxSize := card_le_card (union_subset (filter_subset _ _ : T⊆U) (filter_subset _ _ : Z⊆U))
  rw [card_union_of_disjoint separate,uc] at maxSize
  obtain ⟨j,seenT,seenZ,every,miss⟩ := FourClasses17.certificate A D
    (by rw [aSize]; exact card_pos.mpr ⟨x,xt⟩) (by rw [dSize]; exact card_pos.mpr ⟨y,yz⟩)
    (by rw [aSize,dSize]; exact maxSize) (lives R) (lives other) (exactFit R other rfl tz) (exactFit other R flip.symm zt)
  let row := idx.symm j
  obtain ⟨v,vp,vr⟩ := mem_image.mp (show row.val∈P.image (N G) from row.property)
  have vj : label (N G v)=j := by rw [vr]; simp [label,row]
  have sees (w u : V) (wp : w∈P) : label (N G w)∈Q u ↔ w∈N G u := by
    constructor
    · intro h
      obtain ⟨Y,ym,hY⟩ := mem_image.mp h
      obtain ⟨z,zm,rfl⟩ := mem_image.mp ym
      have equal := inj (mem_image_of_mem _ (mem_inter.mp zm).2) (mem_image_of_mem _ wp) hY
      have uz : u∈N G z := symN G (mem_inter.mp zm).1
      rw [equal] at uz; exact symN G uz
    · intro h
      exact mem_image_of_mem label (mem_image_of_mem (N G) (mem_inter.mpr ⟨h,wp⟩))
  have seesJ (u : V) : j∈Q u ↔ v∈N G u := vj ▸ sees v u vp
  have lowOff (C : Finset V) (m : ∃ t∈(side C).image Q,j∈t) : Disjoint (N G v) C := by
    obtain ⟨t,tm,jt⟩ := m
    obtain ⟨u,um,rfl⟩ := mem_image.mp tm
    have uv := (seesJ u).mp jt
    apply Finset.disjoint_left.mpr
    intro l lv lC
    have lu : l∈low u := (members C u um).2.1.symm ▸ lC
    exact neighbor_independent G sat.prop u v l uv (mem_inter.mp lu).1 ((G.mem_neighborFinset _ _).mp lv)
  have noT := lowOff R seenT
  have noZ := lowOff other seenZ
  have inside : N G v⊆U := by
    intro w wv
    have wl : w∉L := by
      intro h
      by_cases wr : w∈R
      · exact Finset.disjoint_left.mp noT wv wr
      · exact Finset.disjoint_left.mp noZ wv (mem_sdiff.mpr ⟨h,wr⟩)
    have wp : w∉P := by
      intro h
      obtain ⟨t,tm,vIn,wIn⟩ := every (label (N G w))
      have m : t∈(T∪Z).image Q := by rw [image_union]; exact tm
      obtain ⟨u,_,rfl⟩ := mem_image.mp m
      exact neighbor_independent G sat.prop u v w ((seesJ u).mp vIn) ((sees w u h).mp wIn)
        ((G.mem_neighborFinset _ _).mp wv)
    exact mem_sdiff.mpr ⟨notMem_compl.mp wp,wl⟩
  let holes (C : Finset V) := (side C).filter fun u => j∉Q u
  have count (C : Finset V) : (((side C).image Q).filter fun t => j∉t).card=(holes C).card := by
    have eq : ((side C).image Q).filter (fun t => j∉t)=(holes C).image Q := by
      ext t
      constructor
      · intro tm
        obtain ⟨sm,off⟩ := mem_filter.mp tm
        obtain ⟨u,um,rfl⟩ := mem_image.mp sm
        exact mem_image_of_mem Q (mem_filter.mpr ⟨um,off⟩)
      · intro tm
        obtain ⟨u,um,rfl⟩ := mem_image.mp tm
        exact mem_filter.mpr ⟨mem_image_of_mem Q (mem_filter.mp um).1,(mem_filter.mp um).2⟩
    rw [eq,card_image_of_injOn ((inject C).mono (filter_subset _ _))]
  change 2≤((T.image Q).filter fun t => j∉t).card+((Z.image Q).filter fun t => j∉t).card at miss
  rw [count R,count other] at miss
  have off (C : Finset V) : holes C⊆U\N G v := by
    intro u um
    obtain ⟨us,off⟩ := mem_filter.mp um
    exact mem_sdiff.mpr ⟨(members C u us).1,fun h => off ((seesJ u).mpr (symN G h))⟩
  have lim := card_le_card (union_subset (off R) (off other))
  rw [card_union_of_disjoint (separate.mono (filter_subset _ _) (filter_subset _ _)),
    card_sdiff_of_subset inside,uc,G.card_neighborFinset_eq_degree,full v (fun h => mem_compl.mp vp (sub h))] at lim
  change (holes R).card+(holes other).card≤9-8 at lim
  omega

#print axioms independent_four_classes

open private exchange from TriplePairs18
open private disjoint_replacements from EighteenCut85

/-- Distinct single-contact originals require distinct replacement neighbourhood
classes. This bounds their number even when a class has more than two vertices. -/
theorem exchange_class_bound (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,5≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun v => G.degree v<8
    let M := (B\L).filter fun v => (G.neighborFinset v∩L).card=1
    let A := Bᶜ.filter fun v => (G.neighborFinset v∩L).card=1
    M.card≤(A.image (fun v => G.neighborFinset v)).card := by
  classical
  intro B L M A
  have full (x) (xm : x∈M) : G.degree x=8 := by
    have hi := cap x
    by_contra off
    exact (mem_sdiff.mp (mem_filter.mp xm).1).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have uniq (x) (xm : x∈M) : ∀ y,N G y=N G x → y=x := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp xm).1).1).2
  have choice (x : V) : ∃ i z u,x∈M → i∈L ∧ G.Adj i z ∧ mask G L x={i} ∧
      u∈A ∧ mask G L u={z} ∧ N G u\L=N G x\L := by
    by_cases xm : x∈M
    · obtain ⟨i,il,z,_,iz,lx,T,tc,ts,rt⟩ := exchange G sat order mass cap floor bad L rfl x
        (full x xm) (uniq x xm) (mem_filter.mp xm).2
      obtain ⟨u,um⟩ := card_pos.mp (show 0<T.card by omega)
      have ua : u∈A := mem_filter.mpr ⟨ts um,by change (mask G L u).card=1; rw [(rt u um).1,card_singleton]⟩
      exact ⟨i,z,u,fun _ => ⟨il,iz,lx,ua,rt u um⟩⟩
    · exact ⟨x,x,x,fun h => (xm h).elim⟩
  choose i z u data using choice
  let code (x : V) := N G (u x)
  have inj : Set.InjOn code M := by
    intro x xm y ym eq
    by_contra ne
    obtain ⟨il,iz,lx,_,rx⟩ := data x xm
    obtain ⟨jl,jw,ly,_,ry⟩ := data y ym
    have rr : N G (u x)=N G (u y) := eq
    have sep := disjoint_replacements G sat.prop (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
      L {u x} {u x} x y (i x) (i y) (z x) (z y) ne (uniq y ym) (full x xm) il jl iz jw lx ly
      (by intro v vm; rw [mem_singleton.mp vm]; exact rx)
      (by intro v vm; rw [mem_singleton.mp vm]; change N G (u x)∩L={z y} ∧ N G (u x)\L=N G y\L; rw [rr]; exact ry)
    exact Finset.disjoint_left.mp sep (mem_singleton_self _) (mem_singleton_self _)
  have sub : M.image code⊆A.image (N G) := by
    intro s sm
    obtain ⟨v,vm,rfl⟩ := mem_image.mp sm
    exact mem_image_of_mem _ (data v vm).2.2.2.1
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card sub)

#print axioms exchange_class_bound

/-- A nine-repeated-vertex obstruction in the seventeen-type branch needs one
to three single-contact full singletons and one to three low edges. -/
theorem four_class_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun v => G.degree v<8
    let P := Bᶜ
    let M := (B\L).filter fun v => (G.neighborFinset v∩L).card=1
    let e := (G.induce (L : Set V)).edgeFinset.card
    let n := ∑ v∈P,(G.neighborFinset v∩L).card
    1≤M.card ∧ M.card≤3 ∧ 1≤e ∧ e≤3 ∧ 2*e+M.card≤8 ∧ n+2*e=8+M.card ∧
      (∃ t,G.Adj p t ∧ G.degree t=7) := by
  classical
  intro B L P M e n
  let U := B\L
  let A := P.filter fun v => (mask G L v).card=1
  change P.card=9 at pc
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨zero,budget,account,cases⟩ := EighteenCut85.seventeen_types_frontier_85 G sat order mass cap types p dp bad
  change e=0 → M.card=0 at zero
  change 2*e+M.card+10≤2*P.card at budget
  change n+2*e+10=2*P.card+M.card at account
  have jc : (P.image (N G)).card=4 := by
    rcases cases with h|h|h|h
    · have eq : P.card=7 := h.1; omega
    · have eq : P.card=8 := h.1; omega
    · exact h.2
    · have eq : P.card=10 := h.1; omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=9 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have only (v) (vb : v∈B) : ∀ u,N G u=N G v → u=v := (mem_filter.mp vb).2
  have full (v) (vl : v∉L) : G.degree v=8 := by
    have h := cap v; by_contra off
    exact vl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have contacts (v) (vu : v∈U) : 1≤(mask G L v).card ∧ (mask G L v).card≤2 ∧
      ((mask G L v).card=1 → ∃ t,G.Adj p t ∧ G.degree t=7) := by
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp v
      (full v (mem_sdiff.mp vu).2) (only v (mem_sdiff.mp vu).1) bad
    simpa only [show (N G v).filter (fun i => G.degree i<8)=mask G L v by ext i; simp [L,mask]] using h
  have existsM : M.Nonempty := by
    by_contra none
    have two (v) (vu : v∈U) : (mask G L v).card=2 := by
      have h := contacts v vu
      have off : (mask G L v).card≠1 := fun k => none ⟨v,mem_filter.mpr ⟨vu,k⟩⟩; omega
    have ind := independent_four_classes G sat B L lc sub uc only full two pc jc (repeated_class_size G P rfl)
    have ub := ind.card_le_indepNum.trans_eq (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad)
    change U.card≤8 at ub; omega
  have pos := card_pos.mpr existsM
  have lb : M.card≤(A.image (N G)).card := exchange_class_bound G sat order mass cap
    (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1 bad
  have aSub : A.image (N G)⊆P.image (N G) := image_subset_image (filter_subset _ _)
  have ub : M.card≤3 := by
    by_contra! more
    have same := eq_of_subset_of_card_le aSub (by omega)
    have ones (v) (vp : v∈P) : (mask G L v).card=1 := by
      have sm : N G v∈A.image (N G) := same.symm ▸ mem_image_of_mem _ vp
      obtain ⟨w,wm,eq⟩ := mem_image.mp sm
      have h : (N G w∩L).card=1 := (mem_filter.mp wm).2
      rw [eq] at h; exact h
    have sum := sum_congr (s₁:=P) rfl ones
    change (∑ v∈P,(mask G L v).card)=(∑ _∈P,1) at sum
    change (∑ v∈P,(mask G L v).card)+2*e+10=2*P.card+M.card at account
    rw [sum,sum_const,Nat.nsmul_eq_mul,pc] at account
    have hi := (card_le_card aSub).trans_eq jc
    omega
  obtain ⟨x,xm⟩ := existsM
  exact ⟨pos,ub,by by_cases h : e=0 <;> omega,by omega,by omega,by omega,
    (contacts x (mem_filter.mp xm).1).2.2 (mem_filter.mp xm).2⟩

#print axioms four_class_frontier_85

/-- In the nine-repeated-vertex branch, two low neighbours at every full
singleton already force the cut with at most seventeen monochromatic edges. -/
theorem double_contact_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=9)
    (two : ∀ x,G.degree x=8 → (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) →
      (G.neighborFinset x∩(univ.filter fun v => G.degree v<8)).card=2) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have pos := (four_class_frontier_85 G sat order mass cap types p dp pc bad).1
  obtain ⟨x,xm⟩ := card_pos.mp pos
  obtain ⟨xs,one⟩ := mem_filter.mp xm
  obtain ⟨unique,out⟩ := mem_sdiff.mp xs
  have deg : G.degree x=8 := by
    have h := cap x
    by_contra ne
    exact out (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have both := two x deg (mem_filter.mp unique).2
  omega

#print axioms double_contact_cut_85

end Erdos23AdjacentNine.FourTraceGraph17
