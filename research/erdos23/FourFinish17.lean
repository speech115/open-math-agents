import ExchangeTraceCert17

/-! The nine repeated vertices at seventeen neighbourhood types. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourFinish17
open private N S symN fiberSum from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private exchange tag_weight from TriplePairs18
open private disjoint_replacements from EighteenCut85
open private triple_weight from FourTraceGraph17
open private repeated_class_size from ContactBudget85
open private complementary tag same_traces from NineteenPairs85
open ExchangeTraceCert17
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Nine repeated vertices in the seventeen-type, degree-five branch suffice
for a cut with at most seventeen monochromatic edges. -/
theorem nine_repeated_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=9) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let B := S G
  let L := univ.filter fun v => G.degree v<8
  let U := B\L
  let M := U.filter fun v => (mask G L v).card=1
  let O := U\M
  let P := Bᶜ
  let J := P.image (N G)
  have mpos : 1≤M.card := (FourTraceGraph17.four_class_frontier_85 G sat order mass cap types p dp pc bad).1
  have hi : M.card≤2 := ThreeExchange17.at_most_two_originals_85 G sat order mass cap types p dp pc bad
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  change P.card=9 at pc
  have jc : J.card=4 := by
    rcases (EighteenCut85.seventeen_types_frontier_85 G sat order mass cap types p dp bad).2.2.2 with h|h|h|h
    · have eq : P.card=7 := h.1; omega
    · have eq : P.card=8 := h.1; omega
    · exact h.2
    · have eq : P.card=10 := h.1; omega
  have uc : U.card=9 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have mu : M⊆U := filter_subset _ _
  have oc : O.card=9-M.card := by rw [show O=U\M from rfl,card_sdiff_of_subset mu,uc]
  have only (v) (vb : v∈B) : ∀ u,N G u=N G v → u=v := (mem_filter.mp vb).2
  have full (v) (vu : v∈U) : G.degree v=8 := by
    have h := cap v
    by_contra off
    exact (mem_sdiff.mp vu).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have pick (x : V) : ∃ i z u,x∈M → i∈L ∧ z∈L ∧ G.Adj i z ∧ mask G L x={i} ∧
      u∈P ∧ mask G L u={z} ∧ N G u\L=N G x\L := by
    by_cases xm : x∈M
    · obtain ⟨i,il,z,zl,iz,lx,T,tc,ts,rt⟩ := exchange G sat order mass cap floor bad L rfl x
        (full x (mu xm)) (only x (mem_sdiff.mp (mu xm)).1) (mem_filter.mp xm).2
      obtain ⟨u,um⟩ := card_pos.mp (show 0<T.card by omega)
      exact ⟨i,z,u,fun _ => ⟨il,zl,iz,lx,ts um,rt u um⟩⟩
    · exact ⟨x,x,x,fun h => (xm h).elim⟩
  choose i z u data using pick
  let code := fun x => N G (u x)
  have rows (x) (xm : x∈M) (v) (eq : N G v=code x) :
      mask G L v={z x} ∧ N G v\L=N G x\L := by
    change N G v∩L={z x} ∧ N G v\L=N G x\L
    rw [eq]; exact (data x xm).2.2.2.2.2
  have cinj : Set.InjOn code M := by
    intro x xm y ym eq
    by_contra xy
    obtain ⟨xl,_,xz,lx,_⟩ := data x xm
    obtain ⟨yl,_,yw,ly,_⟩ := data y ym
    have sep := disjoint_replacements G sat.prop alpha L {u x} {u x} x y (i x) (i y) (z x) (z y) xy
      (only y (mem_sdiff.mp (mu ym)).1) (full x (mu xm)) xl yl xz yw lx ly
      (fun v vm => rows x xm v (mem_singleton.mp vm ▸ rfl))
      (fun v vm => rows y ym v (mem_singleton.mp vm ▸ eq))
    exact Finset.disjoint_left.mp sep (mem_singleton_self _) (mem_singleton_self _)
  have two (v) (vm : v∈O) : (mask G L v).card=2 := by
    obtain ⟨vu,off⟩ := mem_sdiff.mp vm
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp v
      (full v vu) (only v (mem_sdiff.mp vu).1) bad
    have eq : (N G v).filter (fun j => G.degree j<8)=mask G L v := by ext j; simp [L,mask]
    rw [eq] at h
    have ne : (mask G L v).card≠1 := fun k => off (mem_filter.mpr ⟨vu,k⟩)
    omega
  obtain ⟨big,bigJ,classes⟩ := triple_weight G P pc jc (repeated_class_size G P rfl)
  let idx0 := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=4 by simpa using jc)
  let idx := idx0.trans (Equiv.swap (idx0 ⟨big,bigJ⟩) 0)
  let label (Y : Finset V) : Fin 4 := if h : Y∈J then idx ⟨Y,h⟩ else 0
  have big0 : label big=0 := by simp [label,idx]
  have inj : Set.InjOn label J := by
    intro a am b bm eq
    simp only [label,dif_pos (show a∈J from am),dif_pos (show b∈J from bm)] at eq
    exact congrArg Subtype.val (idx.injective eq)
  let raw := tag G P
  let Q := fun x => (raw x).image label
  have inJ (x) : raw x⊆J := image_subset_image inter_subset_right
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
  let g (x : V) := label (code x)
  let A := M.image g
  have cj (x) (xm : x∈M) : code x∈J := mem_image_of_mem _ (data x xm).2.2.2.2.1
  have ginj : Set.InjOn g M := fun x xm y ym eq => cinj xm ym (inj (cj x xm) (cj y ym) eq)
  have ac : A.card=M.card := card_image_of_injOn ginj
  have sees (v x : V) (vp : v∈P) : label (N G v)∈Q x ↔ v∈N G x := by
    constructor
    · intro h
      obtain ⟨Y,ym,hY⟩ := mem_image.mp h
      obtain ⟨z,zm,rfl⟩ := mem_image.mp ym
      have equal := inj (mem_image_of_mem _ (mem_inter.mp zm).2) (mem_image_of_mem _ vp) hY
      have xz := symN G (mem_inter.mp zm).1
      rw [equal] at xz; exact symN G xz
    · intro h
      exact mem_image_of_mem label (mem_image_of_mem (N G) (mem_inter.mpr ⟨h,vp⟩))
  have seesM (v x) (vm : v∈M) (xl : x∉L) : g v∈Q x ↔ v∈N G x := by
    change label (N G (u v))∈Q x ↔ _
    rw [sees _ _ (data v vm).2.2.2.2.1]
    have row := (rows v vm (u v) rfl).2
    have eq : x∈N G (u v) ↔ x∈N G v := by
      have h := Finset.ext_iff.mp row x
      simpa [xl] using h
    exact ⟨fun h => symN G (eq.mp (symN G h)),fun h => symN G (eq.mpr (symN G h))⟩
  have vol (x) (xu : x∈U) : (mask G L x).card+(mask G O x).card+weight A (Q x)=8 := by
    have mEq : (mask G M x).image g=Q x∩A := by
      ext j
      constructor
      · intro jm
        obtain ⟨v,vm,rfl⟩ := mem_image.mp jm
        obtain ⟨vx,mm⟩ := mem_inter.mp vm
        exact mem_inter.mpr ⟨(seesM _ _ mm (mem_sdiff.mp xu).2).mpr vx,mem_image_of_mem g mm⟩
      · intro h
        obtain ⟨jq,ja⟩ := mem_inter.mp h
        obtain ⟨v,vm,rfl⟩ := mem_image.mp ja
        exact mem_image_of_mem g (mem_inter.mpr ⟨(seesM _ _ vm (mem_sdiff.mp xu).2).mp jq,vm⟩)
    have mm := congrArg Finset.card mEq
    rw [card_image_of_injOn (ginj.mono (show mask G M x⊆M from inter_subset_right))] at mm
    have bp : 0∈Q x ↔ big∈raw x := by
      constructor
      · intro m
        obtain ⟨w,wm,h⟩ := mem_image.mp m
        exact inj (inJ x wm) bigJ (h.trans big0.symm) ▸ wm
      · intro m; exact big0 ▸ (mem_image_of_mem label m : label big∈Q x)
    have pq := tag_weight G P big classes x
    have ms := mask_add G x M O (show Disjoint M O from disjoint_sdiff)
    rw [show M∪O=U from union_sdiff_of_subset mu] at ms
    have bs := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub] at bs
    have all := mask_add G x B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],full x xu,bs,ms,mm,pq] at all
    unfold weight
    rw [if_congr bp rfl rfl,show (Q x).card=(raw x).card from card_image_of_injOn (inj.mono (inJ x))]
    change 8=(mask G L x).card+((Q x∩A).card+(mask G O x).card)+
      (2*(raw x).card+if big∈raw x then 1 else 0) at all
    exact (by omega : (mask G L x).card+(mask G O x).card+
      (2*(raw x).card+(if big∈raw x then 1 else 0)+(Q x∩A).card)=8)
  have ou : O⊆U := sdiff_subset
  have inject (x y) (xo : x∈O) (yo : y∈O) (lows : mask G L x=mask G L y) (eq : Q x=Q y) : x=y := by
    let C := B\M
    have cl : C\L=O := by ext v; simp [C,O,U,and_assoc,and_comm]
    have out (v) (vc : v∈Cᶜ) : v∈P ∨ v∈M := by
      by_cases vm : v∈M
      · exact .inr vm
      · exact .inl (mem_compl.mpr (fun vb => mem_compl.mp vc (mem_sdiff.mpr ⟨vb,vm⟩)))
    have rep : mask G Cᶜ x=mask G Cᶜ y := by
      ext v
      simp only [mask,mem_inter]
      constructor <;> rintro ⟨vx,vc⟩ <;> refine ⟨?_,vc⟩
      · rcases out v vc with vp|vm
        · exact (sees v y vp).mp (eq ▸ (sees v x vp).mpr vx)
        · exact (seesM v y vm (mem_sdiff.mp (ou yo)).2).mp (eq ▸ (seesM v x vm (mem_sdiff.mp (ou xo)).2).mpr vx)
      · rcases out v vc with vp|vm
        · exact (sees v x vp).mp (eq.symm ▸ (sees v y vp).mpr vx)
        · exact (seesM v x vm (mem_sdiff.mp (ou xo)).2).mp (eq.symm ▸ (seesM v y vm (mem_sdiff.mp (ou yo)).2).mpr vx)
    exact same_traces G sat C L lc (cl ▸ two) (fun v vc => only v (mem_sdiff.mp vc).1)
      (cl.symm ▸ xo) (cl.symm ▸ yo) lows (congrArg (Finset.image (N G)) rep)
  have misses (x v) (xm : x∈M) (vo : v∈O) (vx : v∈N G x) :
      mask G L v=L\{i x,z x} := by
    obtain ⟨il,zl,iz,lx,_,lu,rr⟩ := data x xm
    have vu : v∈N G (u x) := (mem_sdiff.mp (rr.symm ▸ (mem_sdiff.mpr ⟨vx,(mem_sdiff.mp (ou vo)).2⟩ : v∈N G x\L))).1
    have off (w l) (wv : v∈N G w) (sole : mask G L w={l}) : l∉mask G L v := by
      intro lm
      have lw := (mem_inter.mp (sole.symm ▸ mem_singleton_self l : l∈mask G L w)).1
      exact neighbor_independent G sat.prop w v l wv lw ((G.mem_neighborFinset _ _).mp (mem_inter.mp lm).1)
    have el : ({i x,z x} : Finset V)⊆L := insert_subset il (singleton_subset_iff.mpr zl)
    apply eq_of_subset_of_card_le _ (by rw [card_sdiff_of_subset el,lc,card_pair iz.ne,two v vo])
    intro l lm
    refine mem_sdiff.mpr ⟨(mem_inter.mp lm).2,?_⟩
    intro h; rcases mem_insert.mp h with h|h
    · exact off x (i x) vx lx (h ▸ lm)
    · exact off (u x) (z x) vu lu (mem_singleton.mp h ▸ lm)
  let H := mask G O
  have active (v) (vo : v∈O) (pos : 0<(H v).card) : Disjoint (Q v) A := by
    obtain ⟨w,wm⟩ := card_pos.mp pos
    obtain ⟨wv,wo⟩ := mem_inter.mp wm
    have comp := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp wv) (two v vo) (two w wo)
    apply Finset.disjoint_left.mpr
    intro j jq ja
    obtain ⟨x,xm,rfl⟩ := mem_image.mp ja
    obtain ⟨il,zl,iz,_⟩ := data x xm
    have el : ({i x,z x} : Finset V)⊆L := insert_subset il (singleton_subset_iff.mpr zl)
    rw [misses x v xm vo (symN G ((seesM x v xm (mem_sdiff.mp (ou vo)).2).mp jq)),Finset.sdiff_sdiff_eq_self el] at comp
    have hit : ({i x,z x} : Finset V)⊆N G w := comp ▸ (inter_subset_left : mask G L w⊆N G w)
    exact neighbor_independent G sat.prop w _ _ (hit (mem_insert_self _ _)) (hit (mem_insert_of_mem (mem_singleton_self _))) iz
  have iso (v) (vo : v∈O) : (H v).card=0 := by
    by_contra nz
    let R := mask G L v
    let side (C : Finset V) := O.filter fun x => mask G L x=C ∧ 0<(H x).card
    have injSide (C) : Set.InjOn Q (side C) := fun x xm y ym eq => inject x y
      (mem_filter.mp xm).1 (mem_filter.mp ym).1 ((mem_filter.mp xm).2.1.trans (mem_filter.mp ym).2.1.symm) eq
    have flip : L\(L\R)=R := Finset.sdiff_sdiff_eq_self (inter_subset_right : R⊆L)
    have upper (C F : Finset V) (cf : L\C=F) (t) (tm : t∈(side C).image Q) :
        Disjoint t A ∧ weight A t<6 ∧ 6≤weight A t+(((side F).image Q).filter fun s => Disjoint t s).card := by
      obtain ⟨x,xs,rfl⟩ := mem_image.mp tm
      obtain ⟨xo,low,pos⟩ := mem_filter.mp xs
      have deg := vol x (ou xo)
      rw [two x xo] at deg
      change 2+(H x).card+_=8 at deg
      have dest (w) (wm : w∈H x) : w∈side F ∧ Disjoint (Q x) (Q w) := by
        obtain ⟨wx,wo⟩ := mem_inter.mp wm
        have adj := (G.mem_neighborFinset _ _).mp wx
        have comp := complementary G sat.prop L lc adj (two x xo) (two w wo)
        rw [low,cf] at comp
        exact ⟨mem_filter.mpr ⟨wo,comp,card_pos.mpr ⟨x,mem_inter.mpr ⟨symN G wx,xo⟩⟩⟩,dis x w adj⟩
      have inside : (H x).image Q⊆((side F).image Q).filter fun s => Disjoint (Q x) s := by
        intro y ym; obtain ⟨w,wm,rfl⟩ := mem_image.mp ym
        exact mem_filter.mpr ⟨mem_image_of_mem _ (dest w wm).1,(dest w wm).2⟩
      have b := card_le_card inside
      rw [card_image_of_injOn ((injSide F).mono (fun w wm => (dest w wm).1))] at b
      exact ⟨active x xo pos,by omega,by omega⟩
    have rd : R≠L\R := by
      intro eq
      have d : Disjoint R (L\R) := disjoint_sdiff
      have same : Disjoint R R := (congrArg (fun t => Disjoint R t) eq).mpr d
      have em : R=∅ := disjoint_self.mp same
      have h : R.card=2 := two v vo
      rw [em,card_empty] at h; omega
    have ds : Disjoint (side R) (side (L\R)) := Finset.disjoint_left.mpr fun w wm wn =>
      rd ((mem_filter.mp wm).2.1.symm.trans (mem_filter.mp wn).2.1)
    have sum := card_le_card (union_subset (filter_subset _ _ : side R⊆O) (filter_subset _ _ : side (L\R)⊆O))
    rw [card_union_of_disjoint ds] at sum
    have z := no_active A (card_pos.mp (by omega)) ((side R).image Q) ((side (L\R)).image Q)
      (by rw [card_image_of_injOn (injSide R),card_image_of_injOn (injSide _)]; omega)
      (upper _ _ rfl) (upper _ _ flip)
    exact notMem_empty _ (z ▸ mem_image_of_mem Q (mem_filter.mpr ⟨vo,rfl,by omega⟩ : v∈side R))
  have sixes (v) (vo : v∈O) : Q v∈six A := by
    have h := vol v (ou vo)
    rw [two v vo,show (mask G O v).card=0 from iso v vo] at h
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  let hits (j : Fin 4) := O.filter fun v => j∈Q v
  have hiO (j) : hits j⊆O := filter_subset _ _
  have det (j) (ja : j∈A) : Set.InjOn Q (hits j) := by
    obtain ⟨x,xm,rfl⟩ := mem_image.mp ja
    have fixed (v) (vm : v∈hits (g x)) := misses x v xm (hiO _ vm)
      (symN G ((seesM x v xm (mem_sdiff.mp (ou (hiO _ vm))).2).mp (mem_filter.mp vm).2))
    exact fun v vm w wm eq => inject v w (hiO _ vm) (hiO _ wm) ((fixed v vm).trans (fixed w wm).symm) eq
  have opt (j) : (hits j).image Q⊆options A j := by
    intro t tm
    obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
    exact mem_filter.mpr ⟨sixes v (hiO _ vm),(mem_filter.mp vm).2⟩
  rcases final_options A (by omega) (by omega) with ⟨allHit,small⟩|⟨zero,small⟩
  · have cover : O⊆A.biUnion hits := by
      intro v vo
      obtain ⟨j,jm⟩ := allHit _ (sixes v vo)
      exact mem_biUnion.mpr ⟨j,(mem_inter.mp jm).2,mem_filter.mpr ⟨vo,(mem_inter.mp jm).1⟩⟩
    have bound := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum (s:=A) (fun j ja =>
      (card_image_of_injOn (det j ja)).symm.le.trans (card_le_card (opt j)))))
    omega
  · obtain ⟨x,xm,x0⟩ := mem_image.mp zero
    let T := (hits 0).image Q
    have sz : T.card=(hits 0).card := card_image_of_injOn (det _ zero)
    have eq : hits 0=H x := by
      ext v
      constructor
      · intro m
        obtain ⟨vo,jq⟩ := mem_filter.mp m
        exact mem_inter.mpr ⟨symN G ((seesM x v xm (mem_sdiff.mp (ou vo)).2).mp (x0 ▸ jq)),vo⟩
      · intro m
        obtain ⟨vx,vo⟩ := mem_inter.mp m
        exact mem_filter.mpr ⟨vo,x0 ▸ (seesM x v xm (mem_sdiff.mp (ou vo)).2).mpr (symN G vx)⟩
    let free := (insert 0 (T.biUnion id))ᶜ
    have off : Q x⊆free := by
      intro j jq; apply mem_compl.mpr; intro jm
      rcases mem_insert.mp jm with j0|used
      · have self : x∈N G x := (seesM x x xm (mem_sdiff.mp (mu xm)).2).mp ((x0.trans j0.symm) ▸ jq)
        exact ((G.mem_neighborFinset _ _).mp self).ne rfl
      · obtain ⟨t,tm,jt⟩ := mem_biUnion.mp used
        obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
        have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq ▸ vm : v∈H x)).1
        exact Finset.disjoint_left.mp (dis x v adj) jq jt
    have mono : weight A (Q x)≤weight A free := by
      have h := card_le_card off
      have k := card_le_card (show Q x∩A⊆free∩A from fun v vm => mem_inter.mpr ⟨off (mem_inter.mp vm).1,(mem_inter.mp vm).2⟩)
      unfold weight
      by_cases z : 0∈Q x
      · simp [z,off z]; omega
      · simp [z]; split <;> omega
    have deg := vol x (mu xm)
    rw [show (mask G L x).card=1 from (mem_filter.mp xm).2] at deg
    change 1+(H x).card+weight A (Q x)=8 at deg
    have limit := small T (mem_powerset.mpr (opt 0))
    change T.card+weight A free<7 at limit
    rw [eq] at sz
    omega

#print axioms nine_repeated_cut_85

/-- At seventeen distinct neighbourhoods, any residual obstruction with a
degree-five vertex must have five pairs of identical neighbourhoods. -/
theorem five_pairs_required_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=17) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let P := (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ
    let J := P.image (fun v => G.neighborFinset v)
    P.card=10 ∧ J.card=5 ∧ ∀ Y∈J,(P.filter fun v => G.neighborFinset v=Y).card=2 := by
  classical
  intro P J
  rcases ThreeClasses17.seventeen_final_pairs_85 G sat order mass cap types p dp bad with h|h
  · exact (bad (nine_repeated_cut_85 G sat order mass cap types p dp h.1)).elim
  obtain ⟨pc,jc⟩ := h
  change P.card=10 at pc
  change J.card=5 at jc
  let f := fun Y => (P.filter fun v => N G v=Y).card
  have total := fiberSum G P
  change (∑ Y∈J,f Y)=P.card at total
  have lower (Y) (ym : Y∈J) : 2≤f Y := repeated_class_size G P rfl Y ym
  have eq : (∑ _∈J,2)=∑ Y∈J,f Y := by rw [total,sum_const,Nat.nsmul_eq_mul,jc,pc]
  exact ⟨pc,jc,fun Y ym => ((sum_eq_sum_iff_of_le lower).mp eq Y ym).symm⟩

#print axioms five_pairs_required_85
end Erdos23AdjacentNine.FourFinish17
