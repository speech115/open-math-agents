import PairSides17

/-! Exchange classes in the five-pair branch at seventeen neighbourhood types. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PairExchange17
open private N S symN fiberSum from Deficit85
open private mask mask_add internal_sum neighbor_independent from AdjacentNine
open private exchange from TriplePairs18
open private tag_size from FourPairLows85
open private disjoint_replacements from EighteenCut85
open private complementary tag same_traces from NineteenPairs85
open PairSides17
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In the five-pair branch of an obstruction, all eight full vertices with
unique neighbourhoods must have two low neighbours. -/
theorem no_single_contact_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun v => G.degree v<8
    ((B\L).filter fun v => (G.neighborFinset v∩L).card=1).card=0 := by
  classical
  intro B L
  let U := B\L
  let M := U.filter fun v => (mask G L v).card=1
  let O := U\M
  let P := Bᶜ
  let J := P.image (N G)
  change M.card=0
  by_contra nz
  obtain ⟨_,_,cases,_⟩ := PairCut17.five_pair_budget_85 G sat order mass cap types p dp bad
  change M.card=0 ∨ M.card=2 ∨ M.card=4 at cases
  have cases := cases.resolve_left nz
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  obtain ⟨pc,jc,classes⟩ := FourFinish17.five_pairs_required_85 G sat order mass cap types p dp bad
  change P.card=10 at pc
  change J.card=5 at jc
  change ∀ Y∈J,(P.filter fun v => N G v=Y).card=2 at classes
  have uc : U.card=8 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have mu : M⊆U := filter_subset _ _
  have oc : O.card=8-M.card := by rw [show O=U\M from rfl,card_sdiff_of_subset mu,uc]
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
  let idx := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=5 by simpa using jc)
  let label (Y : Finset V) : Fin 5 := if h : Y∈J then idx ⟨Y,h⟩ else 0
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
  have mCard (x) (xl : x∉L) : (mask G M x).card=(Q x∩A).card := by
    have mEq : (mask G M x).image g=Q x∩A := by
      ext j
      constructor
      · intro jm
        obtain ⟨v,vm,rfl⟩ := mem_image.mp jm
        obtain ⟨vx,mm⟩ := mem_inter.mp vm
        exact mem_inter.mpr ⟨(seesM _ _ mm xl).mpr vx,mem_image_of_mem g mm⟩
      · intro h
        obtain ⟨jq,ja⟩ := mem_inter.mp h
        obtain ⟨v,vm,rfl⟩ := mem_image.mp ja
        exact mem_image_of_mem g (mem_inter.mpr ⟨(seesM _ _ vm xl).mp jq,vm⟩)
    have mm := congrArg Finset.card mEq
    rw [card_image_of_injOn (ginj.mono (show mask G M x⊆M from inter_subset_right))] at mm
    exact mm
  have volume (x) (xl : x∉L) : (mask G L x).card+(mask G O x).card+weight A (Q x)=G.degree x := by
    have pq := tag_size G P x classes
    change (mask G P x).card=2*(raw x).card at pq
    have mm := mCard x xl
    have ms := mask_add G x M O (show Disjoint M O from disjoint_sdiff)
    rw [show M∪O=U from union_sdiff_of_subset mu] at ms
    have bs := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub] at bs
    have all := mask_add G x B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],bs,ms,mm,pq] at all
    unfold weight
    rw [show (Q x).card=(raw x).card from card_image_of_injOn (inj.mono (inJ x))]
    omega
  have vol (x) (xu : x∈U) := (volume x (mem_sdiff.mp xu).2).trans (full x xu)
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
    have z := no_active A (by omega) ((side R).image Q) ((side (L\R)).image Q)
      (by rw [card_image_of_injOn (injSide R),card_image_of_injOn (injSide _)]; omega)
      (upper _ _ rfl) (upper _ _ flip)
    exact notMem_empty _ (z ▸ mem_image_of_mem Q (mem_filter.mpr ⟨vo,rfl,by omega⟩ : v∈side R))
  have sixes (v) (vo : v∈O) : Q v∈six A := by
    have h := vol v (ou vo)
    rw [two v vo,show (mask G O v).card=0 from iso v vo] at h
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  let hits (j : Fin 5) := O.filter fun v => j∈Q v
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
  let a (x : V) := (Q x∩A).card
  let b (x : V) := (Q x\A).card
  let k (x : V) := (H x).card
  have split (x) : weight A (Q x)=3*a x+2*b x := by
    have h := card_sdiff_add_card_inter (Q x) A
    unfold weight a b
    omega
  have original (x) (xm : x∈M) : k x+3*a x+2*b x=7 := by
    have deg := vol x (mu xm)
    rw [show (mask G L x).card=1 from (mem_filter.mp xm).2,split] at deg
    change (mask G O x).card+3*a x+2*b x=7
    omega
  have other (x) (xo : x∈O) : 3*a x+2*b x=6 := (split x).symm.trans (mem_filter.mp (sixes x xo)).2
  have selfBound (x) (xm : x∈M) : a x<M.card := by
    have non : g x∉Q x := fun m => ((G.mem_neighborFinset _ _).mp
      ((seesM x x xm (mem_sdiff.mp (mu xm)).2).mp m)).ne rfl
    have sub' : Q x∩A⊆A.erase (g x) := fun j jm => mem_erase.mpr
      ⟨fun eq => non (eq ▸ (mem_inter.mp jm).1),(mem_inter.mp jm).2⟩
    have h := card_le_card sub'
    rw [card_erase_of_mem (mem_image_of_mem _ xm),ac] at h
    change (Q x∩A).card<M.card
    omega
  have kBound (x) (xm : x∈M) : (A.card=2 → k x≤1) ∧ (A.card=4 → k x≤3) := by
    have ja : g x∈A := mem_image_of_mem _ xm
    have eq : hits (g x)=H x := by
      ext v
      constructor
      · intro m
        obtain ⟨vo,jq⟩ := mem_filter.mp m
        exact mem_inter.mpr ⟨symN G ((seesM x v xm (mem_sdiff.mp (ou vo)).2).mp jq),vo⟩
      · intro m
        obtain ⟨vx,vo⟩ := mem_inter.mp m
        exact mem_filter.mpr ⟨vo,(seesM x v xm (mem_sdiff.mp (ou vo)).2).mpr (symN G vx)⟩
    have le := card_le_card (opt (g x))
    rw [card_image_of_injOn (det _ ja),eq] at le
    obtain ⟨l,r⟩ := options_bound A (g x) ja
    exact ⟨fun h => le.trans (l h),fun h => le.trans (r h)⟩
  have freeCount (X : Finset V) : (∑ j∈Aᶜ,(X.filter fun v => j∈Q v).card)=∑ v∈X,b v := by
    have sw := sum_comm (s:=Aᶜ) (t:=X) (f:=fun j v => if j∈Q v then (1 : ℕ) else 0)
    simp only [sum_boole,Nat.cast_id] at sw
    rw [sw]
    apply sum_congr rfl
    intro x _
    exact congrArg Finset.card (by ext j; simp [and_comm] : (Aᶜ.filter fun j => j∈Q x)=Q x\A)
  have capFree (j : Fin 5) :
      3*(M.filter fun x => j∈Q x).card+(O.filter fun x => j∈Q x).card≤8 := by
    let Y := idx.symm j
    have lj : label Y.val=j := by simp [label,Y]
    obtain ⟨y,yp,yr⟩ := mem_image.mp Y.property
    have yj : label (N G y)=j := yr ▸ lj
    have eq (X : Finset V) : (X.filter fun x => j∈Q x)=mask G X y := by
      ext x
      simp only [mem_filter,mask,mem_inter]
      rw [←yj,sees y x yp]
      exact ⟨fun m => ⟨symN G m.2,m.1⟩,fun m => ⟨m.2,symN G m.1⟩⟩
    have yl : y∉L := fun h => mem_compl.mp yp (sub h)
    have h := volume y yl
    rw [split] at h
    rw [eq,eq,mCard y yl]
    change 3*a y+(mask G O y).card≤8
    have c := cap y
    omega
  have free := sum_le_sum (s:=Aᶜ) (fun j _ => capFree j)
  rw [sum_add_distrib,←mul_sum,freeCount,freeCount,sum_const,Nat.nsmul_eq_mul] at free
  have total : (∑ x∈M,k x)=∑ x∈O,a x := by
    change (∑ x∈M,(mask G O x).card)=_
    rw [internal_sum G M O]
    exact sum_congr rfl (fun x xo => mCard x (mem_sdiff.mp (ou xo)).2)
  have allOther := sum_congr (s₁:=O) rfl (fun x xm => other x xm)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,Nat.nsmul_eq_mul,←total] at allOther
  have room := card_compl_add_card A
  change Aᶜ.card+A.card=5 at room
  have bBound (x) : b x≤Aᶜ.card := card_le_card (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2 : Q x\A⊆Aᶜ)
  rcases cases with twoM|fourM
  · have low := sum_le_sum (s:=M) (fun x xm => (kBound x xm).1 (ac.trans twoM))
    rw [sum_const,Nat.nsmul_eq_mul,twoM] at low
    have hi := sum_le_sum (s:=M) (fun x xm => show 2≤b x by
      have d := original x xm
      have h := selfBound x xm
      have k' := (kBound x xm).1 (ac.trans twoM)
      omega)
    rw [sum_const,Nat.nsmul_eq_mul,twoM] at hi
    omega
  · have one : Aᶜ.card=1 := by omega
    have kmax (x) (xm : x∈M) : k x≤2 := by
      have h := (kBound x xm).2 (ac.trans fourM)
      have d := original x xm
      have b1 := bBound x
      omega
    have on (x) (xo : x∈O) : a x=2 := by
      have h := other x xo
      have b1 := bBound x
      omega
    have sumOn := sum_congr (s₁:=O) rfl on
    rw [sum_const,Nat.nsmul_eq_mul,←total] at sumOn
    have tight : (∑ x∈M,k x)=∑ _∈M,2 := by rw [sum_const,Nat.nsmul_eq_mul]; omega
    have hit := (sum_eq_sum_iff_of_le kmax).mp tight
    have lower := sum_le_sum (s:=M) (fun x xm => show 1≤b x by
      have h := original x xm
      have h' := hit x xm
      omega)
    rw [sum_const,Nat.nsmul_eq_mul] at lower
    omega

#print axioms no_single_contact_85
/-- One low neighbour at a full vertex with a unique neighbourhood suffices
for the desired cut in this branch. -/
theorem single_contact_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (one : (G.neighborFinset x∩(univ.filter fun v => G.degree v<8)).card=1) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have zero := no_single_contact_85 G sat order mass cap types p dp bad
  let B := S G
  let L := univ.filter fun v => G.degree v<8
  let M := (B\L).filter fun v => (mask G L v).card=1
  change M.card=0 at zero
  have xm : x∈M := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,unique⟩,
    fun h => (Nat.ne_of_lt (mem_filter.mp h).2) dx⟩,one⟩
  exact notMem_empty _ (card_eq_zero.mp zero ▸ xm)

#print axioms single_contact_cut_85

/-- A residual graph must have an adjacent pair among its eight full
unique-neighbourhood vertices, and every one of the eight sees exactly two lows. -/
theorem active_double_contacts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let L := univ.filter fun v => G.degree v<8
    let U := univ.filter fun x => (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧ G.degree x=8
    U.card=8 ∧ (∀ x∈U,(G.neighborFinset x∩L).card=2) ∧ ∃ x∈U,∃ y∈U,G.Adj x y := by
  classical
  intro L U
  let B := S G
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have pc := (FourFinish17.five_pairs_required_85 G sat order mass cap types p dp bad).1
  change Bᶜ.card=10 at pc
  have eq : U=B\L := by
    ext x
    have h := cap x
    simp [U,B,L,S]; omega
  have uc : U.card=8 := by
    have h := card_compl_add_card B
    rw [eq,card_sdiff_of_subset sub]; omega
  refine ⟨uc,?_,?_⟩
  · intro x xu
    obtain ⟨ux,dx⟩ := (mem_filter.mp xu).2
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp x dx ux bad
    rw [show (N G x).filter (fun j => G.degree j<8)=G.neighborFinset x∩L by ext j; simp [L]] at h
    have ne : (G.neighborFinset x∩L).card≠1 := fun one => bad
      (single_contact_cut_85 G sat order mass cap types p dp x dx ux one)
    omega
  · by_contra! empty
    have quiet : G.IsIndepSet (↑U : Set V) := by
      intro x xm y ym _; exact empty x xm y ym
    exact bad (PairCut17.independent_singletons_cut_85 G sat order mass cap types p dp quiet)

#print axioms active_double_contacts_85
end Erdos23AdjacentNine.PairExchange17
