import FiveFinish17
/-! Weighted neighbourhood classes for the sixteen-type branch. Each label
represents two vertices, a third when the class is a triple, and an extra
original when a full singleton has that replacement class off the lows. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixteenExchange
open private N S symN fiberSum from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private avoids_edge from ThreeExchange17
open private exchange from TriplePairs18
open private disjoint_replacements from EighteenCut85
open private complementary tag same_traces from NineteenPairs85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
noncomputable abbrev lows := univ.filter (fun v => G.degree v<8)
noncomputable abbrev uniques := univ.filter (fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
noncomputable abbrev fullRows := uniques G\lows G
noncomputable abbrev originals := (fullRows G).filter fun x => (G.neighborFinset x∩lows G).card=1
noncomputable abbrev others := fullRows G\originals G
abbrev Trace (n : ℕ) := Finset (Fin n)
abbrev Side (n : ℕ) := Finset (Trace n)
def weight {n : ℕ} (T A t : Trace n) := 2*t.card+(t∩T).card+(t∩A).card
def demands {n : ℕ} (T A : Trace n) (X Y : Side n) :=
  ∀ t∈X,Disjoint t A ∧ weight T A t<6 ∧ 6≤weight T A t+(Y.filter fun s => Disjoint t s).card

structure Model (n : ℕ) where
  triples : Trace n
  assigned : Trace n
  trace : V → Trace n
  original : V → Fin n
  rep : Fin n → V
  triple_count : triples.card+n=6
  unique_count : (fullRows G).card+n=12
  assigned_eq : assigned=(originals G).image original
  assigned_count : assigned.card=(originals G).card
  other_count : (others G).card+assigned.card=(fullRows G).card
  two : ∀ x∈others G,(G.neighborFinset x∩lows G).card=2
  original_sees : ∀ x∈originals G,∀ y,y∉lows G → (original x∈trace y ↔ x∈G.neighborFinset y)
  representative : ∀ j,rep j∈(uniques G)ᶜ ∧ ∀ x,(j∈trace x ↔ rep j∈G.neighborFinset x)
  degree_eq : ∀ x,x∉lows G → (G.neighborFinset x∩lows G).card+
    (G.neighborFinset x∩others G).card+weight triples assigned (trace x)=G.degree x
  original_excludes : ∀ x∈originals G,0<(G.neighborFinset x∩others G).card → Disjoint (trace x) assigned
  distinct_hits : ∀ j∈assigned,Set.InjOn trace ((others G).filter fun x => j∈trace x)
  same_row : ∀ x∈others G,∀ y∈others G, G.neighborFinset x∩lows G=G.neighborFinset y∩lows G → trace x=trace y → x=y
  active_sides : ∀ x∈others G,0<(G.neighborFinset x∩others G).card →
    ∃ X Y : Side n,trace x∈X ∧ X.card+Y.card≤(others G).card ∧
      demands triples assigned X Y ∧ demands triples assigned Y X

set_option maxHeartbeats 900000 in
/-- Any hypothetical obstruction with sixteen distinct open neighbourhoods has
a weighted model on its repeated classes. -/
theorem exchange_model_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (n : ℕ)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=n) :
    Nonempty (Model G n) := by
  classical
  let B := S G
  let L := lows G
  let U := B\L
  let M := U.filter fun v => (mask G L v).card=1
  let O := U\M
  let P := Bᶜ
  let J := P.image (N G)
  change J.card=n at jc
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=16 at types; omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  let size (Y : Finset V) := (P.filter fun v => N G v=Y).card
  let big := J.filter fun Y => size Y=3
  obtain ⟨cls,lower,_,pc,bigc⟩ := FiveFinish17.sixteen_profiles_85 G sat.prop order mass cap types bad
  change ∀ Y∈J,size Y=2 ∨ size Y=3 at cls
  change 3≤J.card at lower
  change P.card=J.card+6 at pc
  change J.card+big.card=6 at bigc
  have uc : U.card+n=12 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have mu : M⊆U := filter_subset _ _
  have oc : O.card+M.card=U.card := by rw [show O=U\M from rfl,card_sdiff_of_subset mu]; have h := card_le_card mu; omega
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
  let idx := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=n by simpa using jc)
  let label (Y : Finset V) : Fin n := if h : Y∈J then idx ⟨Y,h⟩ else ⟨0,by omega⟩
  have inj : Set.InjOn label J := by
    intro a am b bm eq
    simp only [label,dif_pos (show a∈J from am),dif_pos (show b∈J from bm)] at eq
    exact congrArg Subtype.val (idx.injective eq)
  let raw := tag G P
  let Q := fun x => (raw x).image label
  have inJ (x) : raw x⊆J := image_subset_image inter_subset_right
  let T := big.image label
  have tc : T.card+n=6 := by
    rw [show T=big.image label from rfl,card_image_of_injOn (inj.mono (filter_subset _ _ : big⊆J))]
    change big.card+n=6
    rw [←jc,Nat.add_comm]; exact bigc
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
  have volume (x) (xl : x∉L) : (mask G L x).card+(mask G O x).card+weight T A (Q x)=G.degree x := by
    let D := mask G P x
    have each (Y) (ym : Y∈raw x) : (D.filter fun v => N G v=Y).card=2+(if label Y∈T then 1 else 0) := by
      obtain ⟨y,yt,rfl⟩ := mem_image.mp ym
      have yp := (mem_inter.mp yt).2
      have yj : N G y∈J := mem_image_of_mem _ yp
      have eq : D.filter (fun v => N G v=N G y)=P.filter (fun v => N G v=N G y) := by
        apply Subset.antisymm (filter_subset_filter _ inter_subset_right)
        intro v vm
        obtain ⟨vp,row⟩ := mem_filter.mp vm
        have xy := symN G (mem_inter.mp yt).1
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨symN G (row.symm ▸ xy),vp⟩,row⟩
      have isBig : label (N G y)∈T ↔ size (N G y)=3 := by
        constructor
        · intro h
          obtain ⟨Y,ym,eq⟩ := mem_image.mp h
          obtain ⟨yj',ys⟩ := mem_filter.mp ym
          exact inj yj' yj eq ▸ ys
        · intro h; exact mem_image_of_mem label (mem_filter.mpr ⟨yj,h⟩ : N G y∈big)
      rw [eq]; change size (N G y)=_
      rw [if_congr isBig rfl rfl]
      rcases cls _ yj with h|h <;> simp [h]
    have pq := fiberSum G D
    change (∑ Y∈raw x,(D.filter fun v => N G v=Y).card)=D.card at pq
    rw [sum_congr rfl each,sum_add_distrib,sum_boole,Nat.cast_id,sum_const,Nat.nsmul_eq_mul] at pq
    have eq : ((raw x).filter fun Y => label Y∈T).image label=Q x∩T := by
      ext j
      constructor
      · intro h
        obtain ⟨Y,ym,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ym).1,(mem_filter.mp ym).2⟩
      · intro h
        obtain ⟨jq,jt⟩ := mem_inter.mp h
        obtain ⟨Y,ym,rfl⟩ := mem_image.mp jq
        exact mem_image_of_mem _ (mem_filter.mpr ⟨ym,jt⟩)
    have extra := congrArg Finset.card eq
    rw [card_image_of_injOn (inj.mono (subset_trans (filter_subset _ _) (inJ x)))] at extra
    have qcard : (Q x).card=(raw x).card := card_image_of_injOn (inj.mono (inJ x))
    change (raw x).card*2+((raw x).filter fun Y => label Y∈T).card=(mask G P x).card at pq
    have mm := mCard x xl
    have ms := mask_add G x M O (show Disjoint M O from disjoint_sdiff)
    rw [show M∪O=U from union_sdiff_of_subset mu] at ms
    have bs := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub] at bs
    have all := mask_add G x B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],bs,ms,mm] at all
    unfold weight; omega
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
  have excludes (x) (xm : x∈M) (pos : 0<(mask G O x).card) : Disjoint (Q x) A := by
    obtain ⟨v,vm⟩ := card_pos.mp pos
    obtain ⟨vx,vo⟩ := mem_inter.mp vm
    have comp := misses x v xm vo vx
    obtain ⟨ix,zx,ex,lx,_,_⟩ := data x xm
    have away := avoids_edge G sat.prop L x (u x) (i x) (z x) lx (rows x xm _ rfl).1 (rows x xm _ rfl).2
    apply Finset.disjoint_left.mpr
    intro j jq ja
    obtain ⟨y,ym,rfl⟩ := mem_image.mp ja
    obtain ⟨iy,zy,ey,ly,yp,_⟩ := data y ym
    have xy := (seesM y x ym (mem_sdiff.mp (mu xm)).2).mp jq
    have uy := (sees _ x yp).mp jq
    have check (w l : V) (wx : w∈N G x) (wl : w∉L) (sole : mask G L w={l}) (lm : l∈L) : l∈mask G L v := by
      have lw := (mem_inter.mp (sole.symm ▸ mem_singleton_self l : l∈mask G L w)).1
      have miss := Finset.disjoint_left.mp away (mem_sdiff.mpr ⟨wx,wl⟩)
      rw [comp]
      refine mem_sdiff.mpr ⟨lm,?_⟩
      intro m
      rcases mem_insert.mp m with h|h
      · exact miss (mem_union_left _ (h ▸ symN G lw))
      · exact miss (mem_union_right _ (mem_singleton.mp h ▸ symN G lw))
    have hitI := check y (i y) xy (mem_sdiff.mp (mu ym)).2 ly iy
    have hitZ := check (u y) (z y) uy (fun h => mem_compl.mp yp (sub h)) (rows y ym _ rfl).1 zy
    exact neighbor_independent G sat.prop v _ _ (mem_inter.mp hitI).1 (mem_inter.mp hitZ).1 ey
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
  have activeSides (v) (vo : v∈O) (pos : 0<(H v).card) :
      ∃ X Y : Side n,Q v∈X ∧ X.card+Y.card≤O.card ∧ demands T A X Y ∧ demands T A Y X := by
    let R := mask G L v
    let side (C : Finset V) := O.filter fun x => mask G L x=C ∧ 0<(H x).card
    have injSide (C) : Set.InjOn Q (side C) := fun x xm y ym eq => inject x y
      (mem_filter.mp xm).1 (mem_filter.mp ym).1 ((mem_filter.mp xm).2.1.trans (mem_filter.mp ym).2.1.symm) eq
    have flip : L\(L\R)=R := Finset.sdiff_sdiff_eq_self (inter_subset_right : R⊆L)
    have upper (C F : Finset V) (cf : L\C=F) (t) (tm : t∈(side C).image Q) :
        Disjoint t A ∧ weight T A t<6 ∧ 6≤weight T A t+(((side F).image Q).filter fun s => Disjoint t s).card := by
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
    exact ⟨_,_,mem_image_of_mem Q (mem_filter.mpr ⟨vo,rfl,pos⟩ : v∈side R),
      by rwa [card_image_of_injOn (injSide R),card_image_of_injOn (injSide _)],
      upper _ _ rfl,upper _ _ flip⟩
  let hits (j : Fin n) := O.filter fun v => j∈Q v
  have hiO (j) : hits j⊆O := filter_subset _ _
  have det (j) (ja : j∈A) : Set.InjOn Q (hits j) := by
    obtain ⟨x,xm,rfl⟩ := mem_image.mp ja
    have fixed (v) (vm : v∈hits (g x)) := misses x v xm (hiO _ vm)
      (symN G ((seesM x v xm (mem_sdiff.mp (ou (hiO _ vm))).2).mp (mem_filter.mp vm).2))
    exact fun v vm w wm eq => inject v w (hiO _ vm) (hiO _ wm) ((fixed v vm).trans (fixed w wm).symm) eq
  have pickRep (j : Fin n) : ∃ v∈P,label (N G v)=j := by
    let Y := idx.symm j
    obtain ⟨v,vp,vr⟩ := mem_image.mp Y.property
    exact ⟨v,vp,by rw [vr]; simp [label,Y]⟩
  choose rep rp labelRep using pickRep
  refine ⟨⟨T,A,Q,g,rep,tc,uc,rfl,ac,by rw [ac]; exact oc,two,(fun x xm y yl => seesM x y xm yl),?_,volume,excludes,det,(fun x xm y ym => inject x y xm ym),activeSides⟩⟩
  intro j
  refine ⟨rp j,fun x => ?_⟩
  have h := sees (rep j) x (rp j)
  rwa [labelRep] at h

#print axioms exchange_model_85
end Erdos23AdjacentNine.SixteenExchange
