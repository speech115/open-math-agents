import ContactBudget85

/-! Complementary low pairs in a maximal triangle-free graph with three repeated row classes. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.NineteenPairs85
open private N S F symN fiberSum from Deficit85
open private Independent mask mask_add neighbor_independent from AdjacentNine
open private ind_union from FiveAvoid85
open private common_of_nonedge from ThreeSevens85
open private unique_uncovered repeated_rows repeated_class_size from ContactBudget85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev tag (P : Finset V) (x : V) := (mask G P x).image (N G)

private theorem same_tag_neighbours (P : Finset V) {x y : V}
    (eq : tag G P x=tag G P y) : mask G P x=mask G P y := by
  classical
  have sub (a b : V) (ab : tag G P a⊆tag G P b) : mask G P a⊆mask G P b := by
    intro t tm
    obtain ⟨s,sm,rows⟩ := mem_image.mp (ab (mem_image_of_mem _ tm))
    have bS : b∈N G s := symN G (mem_inter.mp sm).1
    exact mem_inter.mpr ⟨symN G (rows ▸ bS),(mem_inter.mp tm).2⟩
  exact Subset.antisymm (sub x y eq.le) (sub y x eq.ge)

/-- A repeated class absent from the trace is absent in its entirety. -/
private theorem missing_classes (P : Finset V) (x : V)
    (multiple : ∀ Y∈P.image (N G),2≤(P.filter fun v => N G v=Y).card) :
    let T := P\(mask G P x)
    let R := P.image (N G)\(tag G P x)
    T.image (N G)=R ∧ 2*R.card≤T.card := by
  classical
  intro T R
  have off (v) (vp : v∈P) : N G v∈tag G P x ↔ v∈N G x := by
    constructor
    · intro m
      obtain ⟨w,wm,eq⟩ := mem_image.mp m
      have h := symN G (mem_inter.mp wm).1
      rw [eq] at h; exact symN G h
    · intro m
      exact mem_image_of_mem _ (mem_inter.mpr ⟨m,vp⟩)
  have imageEq : T.image (N G)=R := by
    ext Y
    constructor
    · intro m
      obtain ⟨v,vm,rfl⟩ := mem_image.mp m
      obtain ⟨vp,vn⟩ := mem_sdiff.mp vm
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ vp,fun h => vn (mem_inter.mpr ⟨(off v vp).mp h,vp⟩)⟩
    · intro m
      obtain ⟨yp,yn⟩ := mem_sdiff.mp m
      obtain ⟨v,vp,rfl⟩ := mem_image.mp yp
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨vp,fun h => yn ((off v vp).mpr (mem_inter.mp h).1)⟩)
  have lower (Y) (ym : Y∈R) : 2≤(T.filter fun v => N G v=Y).card := by
    have eq : T.filter (fun v => N G v=Y)=P.filter (fun v => N G v=Y) := by
      apply Subset.antisymm (filter_subset_filter _ sdiff_subset)
      intro v vm
      obtain ⟨vp,row⟩ := mem_filter.mp vm
      apply mem_filter.mpr
      refine ⟨mem_sdiff.mpr ⟨vp,fun h => (mem_sdiff.mp ym).2 ?_⟩,row⟩
      rw [←row]; exact (off v vp).mpr (mem_inter.mp h).1
    rw [eq]; exact multiple _ (mem_sdiff.mp ym).1
  have count := fiberSum G T
  rw [imageEq] at count
  have h := sum_le_sum lower
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,count] at h
  exact ⟨imageEq,h⟩

private theorem complementary (tri : G.CliqueFree 3) (L : Finset V) (lc : L.card=4)
    {x y : V} (xy : G.Adj x y) (tx : (mask G L x).card=2) (ty : (mask G L y).card=2) :
    mask G L y=L\(mask G L x) := by
  classical
  have sub : mask G L x⊆L := inter_subset_right
  apply eq_of_subset_of_card_le _ (by rw [card_sdiff_of_subset sub,lc,tx,ty])
  intro v vm
  exact mem_sdiff.mpr ⟨(mem_inter.mp vm).2,fun m => neighbor_independent G tri x y v
    ((G.mem_neighborFinset _ _).mpr xy) (mem_inter.mp m).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1)⟩

/-- Saturation makes the low and repeated neighbours determine a full singleton row.
A possible common neighbour in the remaining set would need a low pair disjoint
from two complementary pairs. -/
private theorem same_traces (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (B L : Finset V) (lc : L.card=4)
    (two : ∀ x∈B\L,(mask G L x).card=2)
    (unique : ∀ x∈B,∀ y,N G y=N G x → y=x)
    {x y : V} (xm : x∈B\L) (ym : y∈B\L)
    (lows : mask G L x=mask G L y) (rep : tag G Bᶜ x=tag G Bᶜ y) : x=y := by
  classical
  have sameP := same_tag_neighbours G Bᶜ rep
  have sub (a b) (am : a∈B\L) (bm : b∈B\L) (low : mask G L a=mask G L b)
      (same : mask G Bᶜ a=mask G Bᶜ b) : N G a⊆N G b := by
    intro v va
    by_cases vl : v∈L
    · have m : v∈mask G L a := mem_inter.mpr ⟨va,vl⟩
      rw [low] at m; exact (mem_inter.mp m).1
    by_cases vr : v∈Bᶜ
    · have m : v∈mask G Bᶜ a := mem_inter.mpr ⟨va,vr⟩
      rw [same] at m; exact (mem_inter.mp m).1
    have vu : v∈B\L := mem_sdiff.mpr ⟨notMem_compl.mp vr,vl⟩
    have av := (G.mem_neighborFinset _ _).mp va
    have cv := complementary G sat.prop L lc av (two a am) (two v vu)
    have dis : Disjoint (mask G L b) (mask G L v) := by rw [←low,cv]; exact disjoint_sdiff
    have bv : b≠v := by
      rintro rfl
      have empty : mask G L b=∅ := disjoint_self.mp dis
      have h := two b bm; rw [empty,card_empty] at h; omega
    by_contra off
    obtain ⟨w,bw,vw⟩ := common_of_nonedge G sat bv (fun h => off ((G.mem_neighborFinset _ _).mpr h))
    have wb := (G.mem_neighborFinset _ _).mpr bw
    have wv := (G.mem_neighborFinset _ _).mpr vw
    by_cases wl : w∈L
    · exact disjoint_left.mp dis (mem_inter.mpr ⟨wb,wl⟩) (mem_inter.mpr ⟨wv,wl⟩)
    by_cases wr : w∈Bᶜ
    · have m : w∈mask G Bᶜ b := mem_inter.mpr ⟨wb,wr⟩
      rw [←same] at m
      have wa := (mem_inter.mp m).1
      exact neighbor_independent G sat.prop a v w va wa vw
    have wu : w∈B\L := mem_sdiff.mpr ⟨notMem_compl.mp wr,wl⟩
    have eq := complementary G sat.prop L lc bw (two b bm) (two w wu)
    have eq' : mask G L w=mask G L v := by rw [eq,←low,←cv]
    obtain ⟨t,tm⟩ := card_pos.mp (show 0<(mask G L w).card by rw [two w wu]; decide)
    exact neighbor_independent G sat.prop v w t wv (mem_inter.mp (eq' ▸ tm)).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1)
  exact unique y (mem_sdiff.mp ym).1 x (Subset.antisymm (sub x y xm ym lows sameP) (sub y x ym xm lows.symm sameP.symm))

/-- Six repeated vertices can have at most three classes. When every full singleton
meets two of four lows, all full singletons form an independent set. -/
theorem six_repeated_independent (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (B L : Finset V) (p : V) (lc : L.card=4) (sub : L⊆B) (pl : p∈L) (dp : G.degree p=5)
    (unique : ∀ x∈B,∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (dl : ∀ l∈L,G.degree l≤7) (full : ∀ x∈B\L,G.degree x=8)
    (two : ∀ x∈B\L,(G.neighborFinset x∩L).card=2)
    (pc : Bᶜ.card=6) (jc : (Bᶜ.image (fun v => G.neighborFinset v)).card≤3)
    (multiple : ∀ Y∈Bᶜ.image (fun v => G.neighborFinset v),2≤(Bᶜ.filter fun x => G.neighborFinset x=Y).card) :
    G.IsIndepSet (↑(B\L) : Set V) := by
  classical
  let P := Bᶜ
  let J := P.image (N G)
  let U := B\L
  let H := mask G U
  let Q := tag G P
  change J.card≤3 at jc
  change P.card=6 at pc
  change ∀ Y∈J,2≤(P.filter fun x => N G x=Y).card at multiple
  change ∀ x∈U,(mask G L x).card=2 at two
  let R := fun x => J\Q x
  have cap (x) (xm : x∈U) : (H x).card=(P\(mask G P x)).card := by
    have first := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub,two x xm] at first
    have second := mask_add G x B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],
        full x xm,first] at second
    change 8=2+(H x).card+(mask G P x).card at second
    rw [card_sdiff_of_subset (show mask G P x⊆P from inter_subset_right),pc]; omega
  have capacity (x) (xm : x∈U) : 2*(R x).card≤(H x).card :=
    (missing_classes G P x multiple).2.trans_eq (cap x xm).symm
  have hasMissing (x) (xm : x∈U) (has : (H x).Nonempty) : 0<(R x).card := by
    have pos := card_pos.mpr has
    rw [cap x xm] at pos
    obtain ⟨v,vm⟩ := card_pos.mp pos
    have eq := (missing_classes G P x multiple).1
    change (P\mask G P x).image (N G)=R x at eq
    rw [←eq]
    exact card_pos.mpr ⟨N G v,mem_image_of_mem (N G) vm⟩
  have inJ (x) : Q x⊆J := image_subset_image inter_subset_right
  have dis (x y) (xy : G.Adj x y) : Disjoint (Q x) (Q y) := by
    apply Finset.disjoint_left.mpr
    intro Y yx yy
    obtain ⟨a,am,ay⟩ := mem_image.mp yx
    obtain ⟨b,bm,by'⟩ := mem_image.mp yy
    have xa := symN G (mem_inter.mp am).1
    have rows := ay.trans by'.symm
    rw [rows] at xa
    exact neighbor_independent G sat.prop b x y xa (symN G (mem_inter.mp bm).1) xy
  have avoid (x) (xm : x∈U) (nonempty : Q x≠∅) (has : (H x).Nonempty) :
      ∃ y∈H x,Q y=∅ := by
    have budget := capacity x xm
    have pos := card_pos.mpr has
    have nq := card_pos.mpr (nonempty_iff_ne_empty.mpr nonempty)
    have small : (R x).card=J.card-(Q x).card := card_sdiff_of_subset (inJ x)
    have rp := hasMissing x xm has
    have counts : (R x).card=1 ∨ (R x).card=2 := by omega
    let options := (R x).powerset
    have subOpt : (H x).image Q⊆options := by
      intro R rm
      obtain ⟨v,vm,rfl⟩ := mem_image.mp rm
      exact mem_powerset.mpr (fun t tm => mem_sdiff.mpr ⟨inJ v tm,fun tx =>
        disjoint_left.mp (dis x v ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1)) tx tm⟩)
    have inj : Set.InjOn Q (H x) := by
      intro a am b bm eq
      obtain ⟨ax,au⟩ := mem_inter.mp am
      obtain ⟨bx,bu⟩ := mem_inter.mp bm
      have ar := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp ax) (two x xm) (two a au)
      have br := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp bx) (two x xm) (two b bu)
      exact same_traces G sat B L lc two unique au bu (ar.trans br.symm) eq
    have all : (H x).image Q=options := by
      apply eq_of_subset_of_card_le subOpt
      rw [card_image_of_injOn inj,show options=(R x).powerset from rfl,card_powerset]
      rcases counts with h|h <;> rw [h] at budget ⊢ <;> norm_num at budget ⊢ <;> omega
    have target : (∅ : Finset (Finset V))∈options := mem_powerset.mpr (empty_subset _)
    rw [←all] at target
    exact mem_image.mp target
  have only (x y) (xm : x∈U) (ym : y∈U) (xe : Q x=∅) (ye : Q y=∅) : x=y := by
    have misses (v) (empty : Q v=∅) : N G v⊆B := by
      intro w wm
      by_contra off
      have m : N G w∈Q v := mem_image_of_mem _ (mem_inter.mpr ⟨wm,mem_compl.mpr off⟩)
      rw [empty] at m; exact notMem_empty _ m
    exact unique_uncovered G sat.prop B L p lc sub pl dp unique dl full two x y xm ym (misses x xe) (misses y ye)
  have noBoth (x y) (xm : x∈U) (ym : y∈U) (xy : G.Adj x y) (xn : Q x≠∅) (yn : Q y≠∅) : False := by
    obtain ⟨a,am,ae⟩ := avoid x xm xn ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ym⟩⟩
    obtain ⟨b,bm,be⟩ := avoid y ym yn ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xm⟩⟩
    have same := only a b (mem_inter.mp am).2 (mem_inter.mp bm).2 ae be
    subst b
    exact neighbor_independent G sat.prop a x y (symN G (mem_inter.mp am).1) (symN G (mem_inter.mp bm).1) xy
  have noEdge (x) (xm : x∈U) (xn : Q x≠∅) (has : (H x).Nonempty) : False := by
    obtain ⟨w,wm,we⟩ := avoid x xm xn has
    have alone : H x⊆{w} := by
      intro y ym
      have yu := (mem_inter.mp ym).2
      have ye : Q y=∅ := by
        by_contra yn
        exact noBoth x y xm yu ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1) xn yn
      exact mem_singleton.mpr (only y w yu (mem_inter.mp wm).2 ye we)
    have small := (card_le_card alone).trans_eq (card_singleton w)
    have pos := card_pos.mpr has
    have b := capacity x xm
    have rp := hasMissing x xm has
    omega
  intro x xm y ym ne xy
  by_cases xe : Q x=∅
  · have yn : Q y≠∅ := fun e => ne (only x y xm ym xe e)
    exact noEdge y ym yn ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xm⟩⟩
  · exact noEdge x xm xe ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ym⟩⟩

#print axioms six_repeated_independent

/-- Distinct singletons with one low neighbour require disjoint repeated replacement
classes. Two originals competing for the same class would put nine vertices in
an independent set. -/
theorem disjoint_replacement_budget_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (floor : ∀ i,5≤G.degree i)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun x => G.degree x<8
    let M := (B\L).filter fun x => (G.neighborFinset x∩L).card=1
    let A := Bᶜ.filter fun x => (G.neighborFinset x∩L).card=1
    2*M.card≤A.card := by
  classical
  intro B L M A
  let C := fun x => N G x\L
  have full (x) (out : x∉L) : G.degree x=8 := by
    have h := cap x; by_contra no
    exact out (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have restore (x l) (sole : mask G L x={l}) : N G x=insert l (C x) := by
    ext v
    constructor
    · intro vx
      by_cases vl : v∈L
      · have m : v∈mask G L x := mem_inter.mpr ⟨vx,vl⟩
        exact mem_insert.mpr (.inl (mem_singleton.mp (sole ▸ m)))
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨vx,vl⟩)
    · intro m
      rcases mem_insert.mp m with rfl|m
      · have h : v∈mask G L x := sole.symm ▸ mem_singleton_self v
        exact (mem_inter.mp h).1
      · exact (mem_sdiff.mp m).1
  have data (x) (xm : x∈M) : ∃ l∈L,∃ z∈L,G.Adj l z ∧ N G x=insert l (C x) ∧
      (C x).card=7 ∧ 2≤(F G (insert z (C x))).card := by
    obtain ⟨xu,size⟩ := mem_filter.mp xm
    have dx := full x (mem_sdiff.mp xu).2
    obtain ⟨l,sole⟩ := card_eq_one.mp (show (mask G L x).card=1 from size)
    have lm : l∈mask G L x := sole.symm ▸ mem_singleton_self l
    obtain ⟨lx,ll⟩ := mem_inter.mp lm
    have notin : l∉C x := fun m => (mem_sdiff.mp m).2 ll
    have row := restore x l sole
    have erase : (N G x).erase l=C x := by rw [row,erase_insert notin]
    have csize : (C x).card=7 := by rw [←erase,card_erase_of_mem lx,G.card_neighborFinset_eq_degree,dx]
    have clean (v) (vm : v∈(N G x).erase l) : G.degree v=8 := by rw [erase] at vm; exact full v (mem_sdiff.mp vm).2
    obtain ⟨z,dz,lz,_,_,many⟩ := LowExchange85.deficient_replacement_85 G sat order mass cap x l dx
      (floor l) lx clean (mem_filter.mp (mem_sdiff.mp xu).1).2 bad
    rw [erase] at many
    exact ⟨l,ll,z,mem_filter.mpr ⟨mem_univ _,dz⟩,lz,row,csize,many⟩
  have choice (x : V) : ∃ l z, x∈M → l∈L ∧ z∈L ∧ G.Adj l z ∧ N G x=insert l (C x) ∧
      (C x).card=7 ∧ 2≤(F G (insert z (C x))).card := by
    by_cases m : x∈M
    · obtain ⟨l,ll,z,zl,h⟩ := data x m; exact ⟨l,z,fun _ => ⟨ll,zl,h⟩⟩
    · exact ⟨x,x,fun h => (m h).elim⟩
  choose l z spec using choice
  let T := fun x => F G (insert (z x) (C x))
  have recipient (x) (xm : x∈M) (y) (ym : y∈T x) :
      mask G L y={z x} ∧ C y=C x := by
    have row := (mem_filter.mp ym).2
    have zl := (spec x xm).2.1
    constructor
    · ext t
      change t∈N G y∩L ↔ t∈{z x}
      rw [row]; by_cases h : t=z x
      · subst t; simp [C,zl]
      · simp [C,h]
    · change N G y\L=C x
      rw [row]; ext t; by_cases h : t=z x
      · subst t; simp [C,zl]
      · simp [C,h]
  have sub (x) (xm : x∈M) : T x⊆A := by
    intro y ym
    apply mem_filter.mpr
    refine ⟨mem_compl.mpr ?_,by change (mask G L y).card=1; rw [(recipient x xm y ym).1,card_singleton]⟩
    intro single
    have small : T x⊆{y} := fun w wm => mem_singleton.mpr ((mem_filter.mp single).2 w
      ((mem_filter.mp wm).2.trans (mem_filter.mp ym).2.symm))
    have ub := (card_le_card small).trans_eq (card_singleton y)
    have lb : 2≤(T x).card := (spec x xm).2.2.2.2.2; omega
  have separate : (↑M : Set V).PairwiseDisjoint T := by
    intro x xm y ym ne
    apply Finset.disjoint_left.mpr
    intro v vx vy
    obtain ⟨rx,cx⟩ := recipient x xm v vx
    obtain ⟨ry,cy⟩ := recipient y ym v vy
    have ceq := cx.symm.trans cy
    have zeq := singleton_inj.mp (rx.symm.trans ry)
    obtain ⟨xl,_,xz,xrow,size,_⟩ := spec x xm
    obtain ⟨yl,_,yz,yrow,_,_⟩ := spec y ym
    have lne : l x≠l y := by
      intro eq
      exact ne ((mem_filter.mp (mem_sdiff.mp (mem_filter.mp ym).1).1).2 x
        (by change N G x=N G y; rw [xrow,yrow,eq,ceq]))
    rw [←zeq] at yz
    let K : Finset V := {l x,l y}
    have kz : K⊆N G (z x) := insert_subset ((G.mem_neighborFinset _ _).mpr xz.symm)
      (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr yz.symm))
    have smallInd : Independent G K := fun a am b bm =>
      neighbor_independent G sat.prop (z x) a b (kz am) (kz bm)
    have cn : C x⊆N G x := sdiff_subset
    have cy' : C x⊆N G y := ceq ▸ (sdiff_subset : C y⊆N G y)
    have lx : l x∈N G x := xrow.symm ▸ mem_insert_self _ _
    have ly : l y∈N G y := yrow.symm ▸ mem_insert_self _ _
    have ind := ind_union G K (C x) smallInd
      (fun a am b bm => neighbor_independent G sat.prop x a b (cn am) (cn bm)) (by
        intro a am b bm
        rcases mem_insert.mp am with rfl|one
        · exact neighbor_independent G sat.prop x _ _ lx (cn bm)
        · rw [mem_singleton.mp one]; exact neighbor_independent G sat.prop y _ _ ly (cy' bm))
    have limit := (show G.IsIndepSet (↑(K∪C x) : Set V) from fun _ a _ b _ => ind _ a _ b).card_le_indepNum.trans
      (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    have kl : K⊆L := insert_subset xl (singleton_subset_iff.mpr yl)
    have dis : Disjoint K (C x) := Finset.disjoint_left.mpr (fun _ m n => (mem_sdiff.mp n).2 (kl m))
    rw [card_union_of_disjoint dis,show K.card=2 from card_pair lne,size] at limit; omega
  have cover := card_le_card (biUnion_subset.mpr sub)
  rw [card_biUnion separate] at cover
  have lower := sum_le_sum (s:=M) (fun x xm => show 2≤(T x).card from (spec x xm).2.2.2.2.2)
  simpa [Nat.mul_comm] using lower.trans cover

#print axioms disjoint_replacement_budget_85

/-- In the degree-five branch, sixteen singleton neighbourhoods suffice for a cut
with at most seventeen monochromatic edges. -/
theorem sixteen_singletons_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (many : 16≤(univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let B := S G
  let L := univ.filter fun x => G.degree x<8
  let U := B\L
  let P := Bᶜ
  let d := fun x => (mask G L x).card
  let M := U.filter fun x => d x=1
  let A := P.filter fun x => d x=1
  let e := (G.induce (L : Set V)).edgeFinset.card
  let n := ∑ x∈P,d x
  change 16≤B.card at many
  have bc : B.card=16 := by
    by_contra no; exact bad (ContactBudget85.seventeen_singletons_cut_85 G sat order mass cap types p dp (show 17≤B.card by omega))
  have pc : P.card=6 := by rw [show P=Bᶜ from rfl,card_compl,order,bc]
  obtain ⟨lc,sub,pack,account⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap types p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  change 2*M.card≤min 3 e*A.card at pack
  change 2*e+2*U.card+n=26+M.card at account
  have uc : U.card=12 := by rw [show U=B\L from rfl,card_sdiff_of_subset sub,bc,lc]
  have aVol : A.card≤n := by
    have h := sum_le_sum (s:=P) (fun x (_ : x∈P) => show (if d x=1 then 1 else 0)≤d x by split <;> omega)
    simpa only [sum_boole,Nat.cast_id] using h
  have tight := disjoint_replacement_budget_85 G sat order mass cap
    (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1 bad
  change 2*M.card≤A.card at tight
  have none : M.card=0 := by
    by_cases hz : e=0
    · rw [hz] at pack; simp only [Nat.min_zero,Nat.zero_mul] at pack; omega
    omega
  have full (x) (xm : x∈U) : G.degree x=8 := by
    have h := cap x; by_contra off
    exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have two (x) (xm : x∈U) : (mask G L x).card=2 := by
    have unique := (mem_filter.mp (mem_sdiff.mp xm).1).2
    have rr := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap types p dp x (full x xm) unique bad
    change 1≤_ ∧ _≤2 ∧ _ at rr
    rw [show (N G x).filter (fun i => G.degree i<8)=mask G L x by ext i; simp [L,mask]] at rr
    have off : d x≠1 := fun one => notMem_empty x ((card_eq_zero.mp none) ▸ (mem_filter.mpr ⟨xm,one⟩ : x∈M))
    change 1≤d x ∧ d x≤2 ∧ _ at rr
    change d x=2; omega
  have rows := repeated_rows G P rfl
  have jc : (P.image (N G)).card≤3 := by omega
  have ind := six_repeated_independent G sat B L p lc sub (mem_filter.mpr ⟨mem_univ _,by omega⟩) dp
    (fun _ m => (mem_filter.mp m).2) (fun _ m => Nat.le_of_lt_succ (mem_filter.mp m).2) full two pc jc (repeated_class_size G P rfl)
  have ub := ind.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  change U.card≤8 at ub
  omega

#print axioms sixteen_singletons_cut_85

/-- Nineteen or more distinct open neighbourhoods always give the desired
colouring at 85 edges when the maximum degree is eight and degree five occurs. -/
theorem nineteen_types_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 19≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  apply sixteen_singletons_cut_85 G sat order mass cap (by omega) p dp
  let B := S G
  let P := Bᶜ
  have two := repeated_rows G P rfl
  have cover := card_union_le (B.image (N G)) (P.image (N G))
  rw [←image_union,show B∪P=univ from union_compl _] at cover
  have upper := card_image_le (s:=B) (f:=N G)
  have all : P.card+B.card=22 := by rw [show P=Bᶜ from rfl,card_compl_add_card,order]
  change 19≤(univ.image (N G)).card at types
  change 16≤B.card
  omega

#print axioms nineteen_types_cut_85

/-- At eighteen distinct rows, the repeated part has either three classes on
seven vertices or four on eight. Every low-low edge consumes two units of the
remaining low-degree budget, and every singleton with one low neighbour consumes one. -/
theorem eighteen_types_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=18) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun x => G.degree x<8
    let P := Bᶜ
    let J := P.image (fun v => G.neighborFinset v)
    let M := (B\L).filter fun x => (G.neighborFinset x∩L).card=1
    let e := (G.induce (L : Set V)).edgeFinset.card
    let n := ∑ x∈P,(G.neighborFinset x∩L).card
    (e=0 → M.card=0) ∧
      ((P.card=7 ∧ J.card=3 ∧ 2*e+M.card≤4 ∧ (e=2 → n=0)) ∨
       (P.card=8 ∧ J.card=4 ∧ 2*e+M.card≤6 ∧ (e=3 → n=0))) := by
  classical
  intro B L P J M e n
  let U := B\L
  let d := fun x => (mask G L x).card
  let A := P.filter fun x => d x=1
  change (univ.image (N G)).card=18 at types
  have ht : 14≤(univ.image (N G)).card := by omega
  have high : B.card≤15 := by
    by_contra! h
    exact bad (sixteen_singletons_cut_85 G sat order mass cap ht p dp h)
  have num := repeated_rows G P rfl
  change 2*J.card≤P.card at num
  have total : P.card+B.card=22 := by rw [show P=Bᶜ from rfl,card_compl_add_card,order]
  have inj : Set.InjOn (N G) B := fun _ _ _ ym eq => (mem_filter.mp ym).2 _ eq
  have dis : Disjoint (B.image (N G)) J := by
    apply Finset.disjoint_left.mpr
    intro Y yb yp
    obtain ⟨x,xm,rfl⟩ := mem_image.mp yb
    obtain ⟨v,vm,eq⟩ := mem_image.mp yp
    exact mem_compl.mp vm (((mem_filter.mp xm).2 v eq).symm ▸ xm)
  have parts : B.card+J.card=18 := by
    rw [←card_image_of_injOn inj,←card_union_of_disjoint dis,show J=P.image (N G) from rfl,←image_union,show B∪P=univ from union_compl _,types]
  obtain ⟨lc,sub,pack,vol⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  change 2*M.card≤min 3 e*A.card at pack
  change 2*e+2*U.card+n=26+M.card at vol
  have uc : U.card=B.card-4 := by rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]
  have tight := disjoint_replacement_budget_85 G sat order mass cap (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1 bad
  change 2*M.card≤A.card at tight
  have aVol : A.card≤n := by
    have h := sum_le_sum (s:=P) (fun x (_ : x∈P) => show (if d x=1 then 1 else 0)≤d x by split <;> omega)
    have sumD : (∑ x∈P,d x)=n := by dsimp only [n]; exact sum_congr rfl fun _ _ => rfl
    rw [←sumD]; change (P.filter (fun x => d x=1)).card≤_
    simpa only [sum_boole,Nat.cast_id] using h
  constructor
  · intro eq; rw [eq] at pack; simp only [Nat.min_zero,Nat.zero_mul] at pack; omega
  · by_cases seven : P.card=7
    · exact .inl ⟨seven,by omega,by omega,by intro h; omega⟩
    · exact .inr ⟨by omega,by omega,by omega,by intro h; omega⟩

#print axioms eighteen_types_frontier_85

end Erdos23AdjacentNine.NineteenPairs85
