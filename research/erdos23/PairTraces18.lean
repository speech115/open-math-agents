import FourPairLows85

/-! Active vertices on complementary low pairs in the four-pair branch. -/
open Finset
namespace Erdos23AdjacentNine.PairTraces18

private abbrev Trace := Finset (Fin 4)
private abbrev Side := Finset Trace
private def pool : Side := univ.filter fun t => t.card≤2
private def need (t : Trace) := 6-2*t.card
private def load (A : Side) := ∑ t∈A,need t
private def capacity (A : Side) (t : Trace) := (A.filter fun u => Disjoint t u).card
private def options (A : Side) := pool.filter fun t => need t≤capacity A t
private def profiles (A B : Side) : Prop :=
  (A.card=4 ∧ B.card=6 ∧ load A=16) ∨ (A.card=5 ∧ B.card=5 ∧ load A=14)
private instance (A B : Side) : Decidable (profiles A B) := by unfold profiles; infer_instance

private def OnSet {α : Type*} (s : Finset α) (p : α → Prop) := ∀ x∈s,p x
private instance {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    Decidable (OnSet s p) := Finset.decidableDforallFinset

private def valid (A B : Side) : Prop :=
  A.card≤B.card ∧ A.card+B.card≤10 ∧ load A=load B ∧ OnSet A (fun t => need t≤capacity B t)
private instance (A B : Side) : Decidable (valid A B) := by unfold valid; infer_instance
private def test (A : Side) : Prop :=
  (0<A.card ∧ A.card≤5) → OnSet (options A).powerset (fun B => valid A B → profiles A B)
private instance (A : Side) : Decidable (test A) := by unfold test; infer_instance

private def checkBlock (chosen free : Side) := OnSet free.powerset fun t => test (chosen∪t)
private instance (chosen free : Side) : Decidable (checkBlock chosen free) := by unfold checkBlock; infer_instance

private theorem splitBlock (chosen free : Side) (t : Trace)
    (absent : checkBlock chosen free) (present : checkBlock (insert t chosen) free) :
    checkBlock chosen (insert t free) := by
  intro a am
  have sub := mem_powerset.mp am
  by_cases yes : t∈a
  · have tail : a.erase t⊆free := by
      intro x xm
      exact (mem_insert.mp (sub (mem_of_mem_erase xm))).resolve_left (ne_of_mem_erase xm)
    have ans := present _ (mem_powerset.mpr tail)
    change test (insert t chosen ∪ a.erase t) at ans
    rw [insert_union,←union_insert,insert_erase yes] at ans
    exact ans
  · apply absent a (mem_powerset.mpr ?_)
    intro x xm
    exact (mem_insert.mp (sub xm)).resolve_left (fun eq => yes (eq ▸ xm))

private def poolList : List Trace :=
  [∅,{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]
private theorem pool_eq : pool=poolList.toFinset := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
private theorem checked : OnSet pool.powerset test := by
  have block : checkBlock ∅ poolList.toFinset := by
    unfold poolList
    simp only [List.toFinset_cons,List.toFinset_nil]
    iterate 6 (all_goals apply splitBlock)
    all_goals decide +kernel
  intro a am
  rw [pool_eq] at am
  simpa using block a am

open scoped Classical
open private N S symN from Deficit85
open private mask mask_add internal_sum neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private tag complementary same_traces from NineteenPairs85
open private tag_size disj_on from FourPairLows85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem classify (A B : Side) (ca : 0<A.card) (cb : 0<B.card)
    (size : A.card+B.card≤10) (aPool : A⊆pool) (bPool : B⊆pool)
    (ab : ∀ t∈A,need t≤capacity B t) (ba : ∀ t∈B,need t≤capacity A t)
    (eq : load A=load B) :
    A.card+B.card=10 ∧ ((load A=14 ∧ A.card=5 ∧ B.card=5) ∨
      (load A=16 ∧ ((A.card=4 ∧ B.card=6) ∨ (A.card=6 ∧ B.card=4)))) := by
  have run (X Y : Side) (positive : 0<X.card) (small : X.card≤Y.card) (lim : X.card+Y.card≤10)
      (xp : X⊆pool) (yp : Y⊆pool) (xy : ∀ t∈X,need t≤capacity Y t)
      (yx : ∀ t∈Y,need t≤capacity X t) (loads : load X=load Y) : profiles X Y := by
    have sub : Y⊆options X := fun t tm => mem_filter.mpr ⟨yp tm,yx t tm⟩
    exact checked X (mem_powerset.mpr xp) ⟨positive,by omega⟩ Y (mem_powerset.mpr sub) ⟨small,lim,loads,xy⟩
  by_cases le : A.card≤B.card
  · have h := run A B ca le size aPool bPool ab ba eq
    unfold profiles at h; omega
  · have h := run B A cb (by omega) (by omega) bPool aPool ba ab eq.symm
    unfold profiles at h; omega

/-- Ten full singletons with two low neighbours each have a rigid induced
edge count. In the sixteen-edge case each low meets four or six of them. -/
theorem double_contact_sides (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (B L : Finset V) (lc : L.card=4) (sub : L⊆B) (uc : (B\L).card=10)
    (unique : ∀ x∈B,∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (full : ∀ x∈B\L,G.degree x=8) (two : ∀ x∈B\L,(G.neighborFinset x∩L).card=2)
    (jc : (Bᶜ.image (fun v => G.neighborFinset v)).card=4)
    (pairs : ∀ Y∈Bᶜ.image (fun v => G.neighborFinset v),(Bᶜ.filter fun x => G.neighborFinset x=Y).card=2)
    (active : ¬G.IsIndepSet (↑(B\L) : Set V)) :
    let U := B\L
    let s := (G.induce (U : Set V)).edgeFinset.card
    (s=14 ∧ ∀ l∈L,(G.neighborFinset l∩U).card=5) ∨
      (s=16 ∧ ∀ l∈L,(G.neighborFinset l∩U).card=4 ∨ (G.neighborFinset l∩U).card=6) := by
  classical
  intro U s
  let P := Bᶜ
  let J := P.image (N G)
  let H := mask G U
  let low := mask G L
  let raw := tag G P
  change J.card=4 at jc
  change U.card=10 at uc
  change ∀ v∈U,(low v).card=2 at two
  let idx := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=4 by simpa using jc)
  let label (Y : Finset V) : Fin 4 := if h : Y∈J then idx ⟨Y,h⟩ else 0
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
  have degrees (x) (xm : x∈U) : (H x).card+2*(Q x).card=6 := by
    have part := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub,two x xm] at part
    have whole := mask_add G x B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],
      full x xm,part,tag_size G P x pairs] at whole
    change 8=2+(H x).card+2*(raw x).card at whole
    rw [show (Q x).card=(raw x).card from card_image_of_injOn (inj.mono (inJ x))]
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
  obtain ⟨x,xu,y,yu,xy⟩ : ∃ x∈U,∃ y∈U,G.Adj x y := by
    by_contra! no
    exact active fun x xm y ym _ => no x xm y ym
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
    have eq := degrees v vu; exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have fits (C F : Finset V) (neighbours : ∀ v∈side C,H v⊆side F) (t) (tm : t∈(side C).image Q) :
      need t≤capacity ((side F).image Q) t := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
    have incl : (H v).image Q⊆((side F).image Q).filter fun k => Disjoint (Q v) k := by
      intro k km
      obtain ⟨w,wm,rfl⟩ := mem_image.mp km
      exact mem_filter.mpr ⟨mem_image_of_mem _ (neighbours v vm wm),dis v w ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1)⟩
    have bound := card_le_card incl
    rw [card_image_of_injOn ((inject F).mono (neighbours v vm))] at bound
    have eq := degrees v (members C v vm).1
    have n : need (Q v)=(H v).card := by unfold need; omega
    exact n.le.trans bound
  have total (C : Finset V) : load ((side C).image Q)=∑ v∈side C,(H v).card := by
    rw [load,sum_image (inject C)]
    apply sum_congr rfl
    intro v vm; have eq := degrees v (members C v vm).1
    unfold need; omega
  have restrict (v) (C : Finset V) (cu : C⊆U) (incl : H v⊆C) : mask G C v=H v := by
    apply Subset.antisymm (inter_subset_inter_left cu)
    intro w wm; exact mem_inter.mpr ⟨(mem_inter.mp wm).1,incl wm⟩
  have tu : T⊆U := filter_subset _ _
  have zu : Z⊆U := filter_subset _ _
  have balance := internal_sum G T Z
  rw [sum_congr (s₁:=T) rfl (fun v vm => congrArg Finset.card (restrict v Z zu (tz v vm))),
      sum_congr (s₁:=Z) rfl (fun v vm => congrArg Finset.card (restrict v T tu (zt v vm)))] at balance
  have eqLoad : load A=load D := (total R).trans (balance.trans (total other).symm)
  have maxSize := card_le_card (union_subset tu zu)
  rw [card_union_of_disjoint separate,uc] at maxSize
  have classified := classify A D (by rw [aSize]; exact card_pos.mpr ⟨x,xt⟩) (by rw [dSize]; exact card_pos.mpr ⟨y,yz⟩)
    (by rw [aSize,dSize]; exact maxSize) (lives R) (lives other) (fits R other tz) (fits other R zt) eqLoad
  have all : T∪Z=U := eq_of_subset_of_card_le (union_subset tu zu) (by rw [card_union_of_disjoint separate,uc]; omega)
  have vol := FiveHighParts.induced_volume G U
  change (∑ v∈U,(H v).card)=2*s at vol
  rw [←all,sum_union separate,←total R,←total other] at vol
  change load A+load D=2*s at vol
  have lowSide (l) (lm : l∈L) : mask G U l=if l∈R then T else Z := by
    ext v
    have membership (C : Finset V) (m : v∈side C) : v∈mask G U l ↔ l∈C := by
      obtain ⟨vu,vl,_⟩ := members C v m
      rw [←vl]
      exact ⟨fun h => mem_inter.mpr ⟨symN G (mem_inter.mp h).1,lm⟩,
        fun h => mem_inter.mpr ⟨symN G (mem_inter.mp h).1,vu⟩⟩
    by_cases h : v∈U
    · rcases mem_union.mp (all.symm ▸ h) with vt|vz
      · rw [membership R vt]
        have off : v∉Z := Finset.disjoint_left.mp separate vt
        by_cases m : l∈R <;> simp [m,vt,off]
      · rw [membership other vz]
        have off : v∉T := fun m => Finset.disjoint_left.mp separate m vz
        by_cases m : l∈R <;> simp [other,lm,m,vz,off]
    · have ht : v∉T := fun m => h (tu m)
      have hz : v∉Z := fun m => h (zu m)
      have off : v∉mask G U l := fun m => h (mem_inter.mp m).2
      by_cases m : l∈R <;> simp [m,ht,hz,off]
  rcases classified.2 with ⟨val,ac,dc⟩|⟨val,sz⟩
  · refine .inl ⟨by omega,fun l lm => ?_⟩
    change (mask G U l).card=5
    rw [lowSide l lm]; split <;> omega
  · refine .inr ⟨by omega,fun l lm => ?_⟩
    change (mask G U l).card=4 ∨ (mask G U l).card=6
    rw [lowSide l lm]; split <;> omega

#print axioms double_contact_sides

/-- In the eighteen-type degree-five branch, two full singletons have exactly
one low neighbour. The low vertices have either one or two internal edges. -/
theorem two_single_contacts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=18) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun x => G.degree x<8
    let P := Bᶜ
    let U := B\L
    let M := U.filter fun x => (G.neighborFinset x∩L).card=1
    let e := (G.induce (L : Set V)).edgeFinset.card
    let n := ∑ x∈P,(G.neighborFinset x∩L).card
    M.card=2 ∧ ((e=1 ∧ n=6) ∨ (e=2 ∧ n=4)) := by
  classical
  intro B L P U M e n
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=18 at types; omega
  obtain ⟨pc,jc,pairs⟩ := TriplePairs18.eighteen_only_pairs_85 G sat order mass cap types p dp bad
  change P.card=8 at pc
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=10 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have profiles := FourPairLows85.four_pair_incidence_profiles_85 G sat order mass cap types p dp bad
  change (e=0 ∧ M.card=0 ∧ n=6) ∨ (e=1 ∧ M.card=0 ∧ n=4) ∨
    (e=1 ∧ M.card=2 ∧ n=6) ∨ (e=2 ∧ M.card=0 ∧ n=2) ∨ (e=2 ∧ M.card=2 ∧ n=4) at profiles
  have positive : M.card≠0 := by
    intro none
    let s := (G.induce (U : Set V)).edgeFinset.card
    let r := (G.induce (P : Set V)).edgeFinset.card
    obtain ⟨⟨k,scaled⟩,_,account,_⟩ := FourPairLows85.four_pair_internal_edges_85 G sat order mass cap types p dp bad
    change r=4*k at scaled
    change s+e=1+M.card+r at account
    have full (x) (xm : x∈U) : G.degree x=8 := by
      have h := cap x; by_contra off
      exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    have two (x) (xm : x∈U) : (mask G L x).card=2 := by
      have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp x (full x xm)
        (mem_filter.mp (mem_sdiff.mp xm).1).2 bad
      change 1≤_ ∧ _≤2 ∧ _ at h
      rw [show (N G x).filter (fun i => G.degree i<8)=mask G L x by ext i; simp [L,mask]] at h
      have off : (mask G L x).card≠1 := fun m => notMem_empty x (card_eq_zero.mp none ▸ (mem_filter.mpr ⟨xm,m⟩ : x∈M))
      omega
    have notInd : ¬G.IsIndepSet (↑U : Set V) := by
      intro h
      have m := h.card_le_indepNum.trans_eq (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad)
      change U.card≤8 at m; omega
    obtain ⟨D,_,_,twice⟩ := OneTriple85.pair_representatives G P pairs
    rcases double_contact_sides G sat B L lc sub uc (fun _ m => (mem_filter.mp m).2)
      full two jc pairs notInd with ⟨sc,_⟩|⟨sc,counts⟩
    · change s=14 at sc; omega
    · change s=16 at sc
      have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
      obtain ⟨_,noSix,_⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad
      have incident (l) (lm : l∈L) : 1≤(mask G L l).card := by
        have ub : G.degree l<8 := (mem_filter.mp lm).2
        have no6 : G.degree l≠6 := fun m => notMem_empty l
          (card_eq_zero.mp noSix ▸ (mem_filter.mpr ⟨mem_univ l,m⟩ : l∈univ.filter fun z => G.degree z=6))
        have lb := floor l
        have part := mask_add G l L U (show Disjoint L U from disjoint_sdiff)
        rw [show L∪U=B from union_sdiff_of_subset sub] at part
        have whole := mask_add G l B P disjoint_compl_right
        rw [show B∪P=univ from union_compl _,show (mask G univ l).card=G.degree l by simp [mask],part] at whole
        have rep := twice l
        change (mask G P l).card=2*(mask G D l).card at rep
        have u := counts l lm
        change (mask G U l).card=4 ∨ (mask G U l).card=6 at u
        omega
      have sum := sum_le_sum incident
      rw [sum_const,Nat.nsmul_eq_mul,lc] at sum
      have lv := FiveHighParts.induced_volume G L
      change (∑ i∈L,(mask G L i).card)=2*e at lv
      omega
  omega

#print axioms two_single_contacts_85

/-- In the eighteen-type branch a coloring with ordered loss at most 34 exists
whenever the number of full singletons with one low neighbour differs from two. -/
theorem contact_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=18) (p : V) (dp : G.degree p=5)
    (different : (univ.filter fun x => G.degree x=8 ∧ (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧
      ((G.neighborFinset x).filter fun l => G.degree l<8).card=1).card≠2) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have h := (two_single_contacts_85 G sat order mass cap types p dp bad).1
  let B := S G
  let L := univ.filter fun x => G.degree x<8
  change ((B\L).filter fun x => (mask G L x).card=1).card=2 at h
  apply different
  rw [←h]
  congr 1
  ext x
  have inter : (N G x).filter (fun l => G.degree l<8)=mask G L x := by ext l; simp [L,mask]
  have bound := cap x
  change (x∈univ.filter fun x => G.degree x=8 ∧ (∀ y,N G y=N G x → y=x) ∧
    ((N G x).filter fun l => G.degree l<8).card=1) ↔ _
  simp only [mem_filter,mem_univ,true_and,mem_sdiff,inter]
  have unique : x∈B ↔ ∀ y,N G y=N G x → y=x := by simp [B,S]
  have high : x∉L ↔ G.degree x=8 := by simp [L]; omega
  rw [unique,high]; tauto

#print axioms contact_cut_85

end Erdos23AdjacentNine.PairTraces18
