import FourTraceGraph17

/-! Three single-contact originals and the graph on the four low vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThreeExchange17
open private N S symN fiberSum from Deficit85
open private mask neighbor_independent from AdjacentNine
open private exchange from TriplePairs18
open private disjoint_replacements incident from EighteenCut85
open private repeated_class_size from ContactBudget85
open private second_edge from ThreeClasses17
open private single_edge_on from SixSingletons85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
/-- When every low vertex has a low neighbour and there are at most two low
edges, the low pair complementary to either edge is also an edge. -/
private theorem matching (L : Finset V) (lc : L.card=4)
    (edges : (G.induce (L : Set V)).edgeFinset.card=2)
    (active : ∀ v∈L,∃ u∈L,G.Adj v u) (i z : V) (il : i∈L) (zl : z∈L) (iz : G.Adj i z) :
    ∃ c d,G.Adj c d ∧ L\{i,z}={c,d} := by
  classical
  obtain ⟨c,cl,d,dl,cd,ne⟩ := second_edge G L edges i z il zl iz
  let E : Finset V := {i,z}
  let F : Finset V := {c,d}
  have el : E⊆L := insert_subset il (singleton_subset_iff.mpr zl)
  have fl : F⊆L := insert_subset cl (singleton_subset_iff.mpr dl)
  have cover : L⊆E∪F := by
    intro v vl
    obtain ⟨u,ul,vu⟩ := active v vl
    exact mem_union.mpr (incident G L i z c d v u il zl cl dl vl ul iz cd vu ne.symm edges.le)
  have rest : L\E⊆F := by
    intro v vm
    exact (mem_union.mp (cover (mem_sdiff.mp vm).1)).resolve_left (mem_sdiff.mp vm).2
  exact ⟨c,d,cd,eq_of_subset_of_card_le rest (by
    rw [show F.card=2 from card_pair cd.ne,card_sdiff_of_subset el,lc,show E.card=2 from card_pair iz.ne])⟩

/-- An original and a replacement agree away from the lows. Their seven
common full neighbours miss both ends of the exchange edge. -/
private theorem avoids_edge (tri : G.CliqueFree 3) (L : Finset V) (x v i z : V)
    (xs : mask G L x={i}) (vs : mask G L v={z}) (row : N G v\L=N G x\L) :
    Disjoint (N G x\L) (N G i∪N G z) := by
  classical
  have xi : i∈N G x := (mem_inter.mp (xs.symm ▸ mem_singleton_self i : i∈mask G L x)).1
  have vz : z∈N G v := (mem_inter.mp (vs.symm ▸ mem_singleton_self z : z∈mask G L v)).1
  apply Finset.disjoint_left.mpr
  intro w wm hit
  rcases mem_union.mp hit with wi|wz
  · exact neighbor_independent G tri x i w xi (mem_sdiff.mp wm).1 ((G.mem_neighborFinset _ _).mp wi)
  · exact neighbor_independent G tri v z w vz (mem_sdiff.mp (row.symm ▸ wm)).1 ((G.mem_neighborFinset _ _).mp wz)

/-- If the nine repeated vertices form four classes, at most two full
singletons in an obstruction have exactly one low neighbour. -/
theorem at_most_two_originals_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun v => G.degree v<8
    let M := (B\L).filter fun v => (G.neighborFinset v∩L).card=1
    M.card≤2 := by
  classical
  intro B L M
  let P := Bᶜ
  let U := B\L
  let O := U\M
  let J := P.image (N G)
  let e := (G.induce (L : Set V)).edgeFinset.card
  let n := ∑ v∈P,(mask G L v).card
  obtain ⟨_,hi,elo,_,budget,vol,t,pt,dt⟩ := FourTraceGraph17.four_class_frontier_85 G sat order mass cap types p dp pc bad
  change M.card≤3 at hi
  change 1≤e at elo
  change 2*e+M.card≤8 at budget
  change n+2*e=8+M.card at vol
  change P.card=9 at pc
  by_contra! more
  have mc : M.card=3 := by omega
  have eup : e≤2 := by omega
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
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
  have oc : O.card=6 := by rw [show O=U\M from rfl,card_sdiff_of_subset mu,uc,mc]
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
  let K := M.image code
  have rows (x) (xm : x∈M) (v) (eq : N G v=code x) :
      mask G L v={z x} ∧ N G v\L=N G x\L := by
    change N G v∩L={z x} ∧ N G v\L=N G x\L
    rw [eq]; exact (data x xm).2.2.2.2.2
  have inj : Set.InjOn code M := by
    intro x xm y ym eq
    by_contra xy
    obtain ⟨xl,_,xz,lx,_⟩ := data x xm
    obtain ⟨yl,_,yw,ly,_⟩ := data y ym
    have sep := disjoint_replacements G sat.prop alpha L {u x} {u x} x y (i x) (i y) (z x) (z y) xy
      (only y (mem_sdiff.mp (mu ym)).1) (full x (mu xm)) xl yl xz yw lx ly
      (fun v vm => rows x xm v (mem_singleton.mp vm ▸ rfl))
      (fun v vm => rows y ym v (mem_singleton.mp vm ▸ eq))
    exact Finset.disjoint_left.mp sep (mem_singleton_self _) (mem_singleton_self _)
  have kj : K⊆J := by
    intro Y ym
    obtain ⟨x,xm,rfl⟩ := mem_image.mp ym
    exact mem_image_of_mem _ (data x xm).2.2.2.2.1
  have kc : K.card=3 := (card_image_of_injOn inj).trans mc
  obtain ⟨Y,other⟩ := card_eq_one.mp (show (J\K).card=1 by rw [card_sdiff_of_subset kj,jc,kc])
  have offtype (v) (vp : v∈P) (off : N G v∉K) : N G v=Y :=
    mem_singleton.mp (other ▸ (mem_sdiff.mpr ⟨mem_image_of_mem _ vp,off⟩ : N G v∈J\K))
  have deg7 (c) (cl : c∈L) (iso : ∀ v∈L,¬G.Adj c v) : G.degree c=7 := by
    obtain ⟨only5,zero6,_⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad
    have no5 : G.degree c≠5 := fun h => iso t (mem_filter.mpr ⟨mem_univ _,by omega⟩) (only5 c h ▸ pt)
    have no6 : G.degree c≠6 := fun h => notMem_empty c (card_eq_zero.mp zero6 ▸
      (mem_filter.mpr ⟨mem_univ _,h⟩ : c∈univ.filter fun j => G.degree j=6))
    have ub : G.degree c<8 := (mem_filter.mp cl).2
    have lb := floor c; omega
  have sees (c) (cl : c∈L) (iso : ∀ v∈L,¬G.Adj c v) : c∈Y := by
    by_contra off
    have avoids (v r s) (rs : G.Adj r s) (sl : s∈L) (one : mask G L v={r}) (vc : v∈N G c) : False := by
      have cm : c∈mask G L v := mem_inter.mpr ⟨symN G vc,cl⟩
      rw [one,mem_singleton] at cm
      exact iso s sl (cm ▸ rs)
    have small : N G c⊆O := by
      intro v vc
      have vl : v∉L := fun h => iso v h ((G.mem_neighborFinset _ _).mp vc)
      by_cases vp : v∈P
      · by_cases hit : N G v∈K
        · obtain ⟨x,xm,eq⟩ := mem_image.mp hit
          obtain ⟨il,_,iz,_⟩ := data x xm
          exact (avoids v (z x) (i x) iz.symm il (rows x xm v eq.symm).1 vc).elim
        · exact (off (offtype v vp hit ▸ symN G vc)).elim
      · refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨notMem_compl.mp vp,vl⟩,?_⟩
        intro vm
        obtain ⟨_,zl,iz,lx,_⟩ := data v vm
        exact avoids v (i v) (z v) iz zl lx vc
    have h := card_le_card small
    rw [G.card_neighborFinset_eq_degree,deg7 c cl iso,oc] at h; omega
  have positive (c) (cl : c∈L) (cy : c∈Y) (v) (vp : v∈P) : 1≤(mask G L v).card := by
    by_cases hit : N G v∈K
    · obtain ⟨x,xm,eq⟩ := mem_image.mp hit
      rw [(rows x xm v eq.symm).1,card_singleton]
    · exact card_pos.mpr ⟨c,mem_inter.mpr ⟨(show c∈N G v from (offtype v vp hit).symm ▸ cy),cl⟩⟩
  have nlb (c) (cl : c∈L) (cy : c∈Y) : 9≤n := by
    have h := sum_le_sum (s:=P) (positive c cl cy)
    simpa [n,pc] using h
  have ec : e=2 := by
    by_contra ne
    have one : e=1 := by omega
    obtain ⟨a,al,b,bl,ab,edge⟩ := single_edge_on G L one
    let E : Finset V := {a,b}
    have el : E⊆L := insert_subset al (singleton_subset_iff.mpr bl)
    have iso (c) (cm : c∈L\E) (v) (vl : v∈L) (cv : G.Adj c v) : False := by
      obtain ⟨cl,off⟩ := mem_sdiff.mp cm
      rcases (edge c cl v vl).mp cv with h|h <;> simp_all [E]
    obtain ⟨c,d,cd,rem⟩ := card_eq_two.mp (show (L\E).card=2 by
      rw [card_sdiff_of_subset el,lc,show E.card=2 from card_pair ab])
    have cm : c∈L\E := rem.symm ▸ mem_insert_self _ _
    have dm : d∈L\E := rem.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have cl := (mem_sdiff.mp cm).1
    have dl := (mem_sdiff.mp dm).1
    have cy := sees c cl (iso c cm)
    have dy := sees d dl (iso d dm)
    have yj := (mem_sdiff.mp (other.symm ▸ mem_singleton_self Y : Y∈J\K)).1
    obtain ⟨w,wp,weq⟩ := mem_image.mp yj
    have large : 2≤(mask G L w).card := (card_pair cd).symm ▸ card_le_card
      (insert_subset (mem_inter.mpr ⟨(show c∈N G w from weq.symm ▸ cy),cl⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(show d∈N G w from weq.symm ▸ dy),dl⟩)) :
        ({c,d} : Finset V)⊆mask G L w)
    have extra := sum_le_sum (s:=P) (fun v hv => show 1+(if v=w then 1 else 0)≤(mask G L v).card by
      by_cases eq : v=w
      · simpa [eq] using large
      · simpa [eq] using positive c cl cy v hv)
    simp [sum_add_distrib,wp,pc] at extra
    change (∑ v∈P,(mask G L v).card)+2*e=8+M.card at vol
    omega
  have active (c) (cl : c∈L) : ∃ v∈L,G.Adj c v := by
    by_contra! iso
    have h := nlb c cl (sees c cl iso); omega
  have two (v) (vm : v∈O) : (mask G L v).card=2 := by
    obtain ⟨vu,off⟩ := mem_sdiff.mp vm
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp v
      (full v vu) (only v (mem_sdiff.mp vu).1) bad
    have eq : (N G v).filter (fun j => G.degree j<8)=mask G L v := by ext j; simp [L,mask]
    rw [eq] at h
    have ne : (mask G L v).card≠1 := fun k => off (mem_filter.mpr ⟨vu,k⟩)
    omega
  let Q (x : V) := N G (i x)∪N G (z x)
  let T (x : V) := P.filter fun v => N G v=code x
  let F (x : V) := insert x (T x)
  have ts (x) : T x⊆P := filter_subset _ _
  have tm (x) (xm : x∈M) : x∉P := notMem_compl.mpr (mem_sdiff.mp (mu xm)).1
  have big (x) (xm : x∈M) : 3≤(F x).card := by
    have h := repeated_class_size G P rfl (code x) (kj (mem_image_of_mem code xm))
    rw [show F x=insert x (T x) from rfl,card_insert_of_notMem (fun h => tm x xm (ts x h))]
    change 2≤(T x).card at h
    omega
  have disj (x y) (xm : x∈M) (ym : y∈M) (xy : x≠y) : Disjoint (F x) (F y) := by
    apply Finset.disjoint_left.mpr
    intro v vx vy
    rcases mem_insert.mp vx with ex|xx <;> rcases mem_insert.mp vy with ey|yy
    · exact xy (ex.symm.trans ey)
    · exact tm x xm (ex ▸ ts y yy)
    · exact tm y ym (ey ▸ ts x xx)
    · exact xy (inj xm ym ((mem_filter.mp xx).2.symm.trans (mem_filter.mp yy).2))
  have disO (x) (xm : x∈M) : Disjoint O (F x) := by
    apply Finset.disjoint_left.mpr
    intro v vo vf
    rcases mem_insert.mp vf with rfl|vt
    · exact (mem_sdiff.mp vo).2 xm
    · exact mem_compl.mp (ts x vt) (mem_sdiff.mp (mem_sdiff.mp vo).1).1
  have fsub (x) (xm : x∈M) : F x⊆Lᶜ := by
    intro v vm
    apply mem_compl.mpr
    rcases mem_insert.mp vm with rfl|vt
    · exact (mem_sdiff.mp (mu xm)).2
    · exact fun vl => mem_compl.mp (ts x vt) (sub vl)
  have hit (x) (xm : x∈M) : F x⊆Q x := by
    obtain ⟨_,_,_,lx,_⟩ := data x xm
    intro v vm
    rcases mem_insert.mp vm with vx|vt
    · subst v
      exact mem_union_left _ (symN G (mem_inter.mp (lx.symm ▸ mem_singleton_self _ : i x∈mask G L x)).1)
    · have sole := (rows x xm v (mem_filter.mp vt).2).1
      exact mem_union_right _ (symN G (mem_inter.mp (sole.symm ▸ mem_singleton_self _ : z x∈mask G L v)).1)
  have allHit (x) (xm : x∈M) : O⊆Q x := by
    obtain ⟨il,zl,iz,_⟩ := data x xm
    obtain ⟨c,d,cd,rem⟩ := matching G L lc ec active _ _ il zl iz
    intro v vm
    by_contra off
    have avoid : mask G L v⊆L\{i x,z x} := by
      intro w wm
      obtain ⟨wv,wl⟩ := mem_inter.mp wm
      refine mem_sdiff.mpr ⟨wl,?_⟩
      intro h
      rcases mem_insert.mp h with rfl|h
      · exact off (mem_union_left _ (symN G wv))
      · exact off (mem_union_right _ (mem_singleton.mp h ▸ symN G wv))
    rw [rem] at avoid
    have eq := eq_of_subset_of_card_le avoid (by rw [two v vm,card_pair cd.ne])
    have cn : c∈mask G L v := eq.symm ▸ mem_insert_self _ _
    have dn : d∈mask G L v := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact neighbor_independent G sat.prop v c d (mem_inter.mp cn).1 (mem_inter.mp dn).1 cd
  let edge (x : V) : Sym2 V := s(i x,z x)
  have einj : Set.InjOn edge M := by
    intro x xm y ym eq
    by_contra xy
    have same : Q y=Q x := by
      rcases Sym2.eq_iff.mp eq with ⟨h,k⟩|⟨h,k⟩ <;> simp [Q,h,k,union_comm]
    let A := O∪(F x∪F y)
    let C := N G x\L
    have aq : A⊆Q x := union_subset (allHit x xm) (union_subset (hit x xm) (same ▸ hit y ym))
    have al : A⊆Lᶜ := union_subset (fun v vm => mem_compl.mpr (mem_sdiff.mp (mem_sdiff.mp vm).1).2)
      (union_subset (fsub x xm) (fsub y ym))
    have cl : C⊆Lᶜ := fun v vm => mem_compl.mpr (mem_sdiff.mp vm).2
    obtain ⟨_,_,_,lx,_,lu,rr⟩ := data x xm
    have sep : Disjoint C A := (avoids_edge G sat.prop L x (u x) (i x) (z x) lx lu rr).mono_right aq
    have size := card_sdiff_add_card_inter (N G x) L
    change C.card+(mask G L x).card=(N G x).card at size
    rw [lx,card_singleton,G.card_neighborFinset_eq_degree,full x (mu xm)] at size
    have count := card_le_card (union_subset cl al)
    change (C∪A).card≤Lᶜ.card at count
    rw [card_union_of_disjoint sep,show A=O∪(F x∪F y) from rfl,
      card_union_of_disjoint (disjoint_union_right.mpr ⟨disO x xm,disO y ym⟩),
      card_union_of_disjoint (disj x y xm ym xy),oc,card_compl,order,lc] at count
    have bx := big x xm; have by' := big y ym; omega
  let H := G.induce (L : Set V)
  have small : M.image edge⊆H.edgeFinset.image (Sym2.map Subtype.val) := by
    intro s sm
    obtain ⟨x,xm,rfl⟩ := mem_image.mp sm
    obtain ⟨il,zl,iz,_⟩ := data x xm
    let a : (L : Set V) := ⟨i x,il⟩
    let b : (L : Set V) := ⟨z x,zl⟩
    exact mem_image.mpr ⟨s(a,b),H.mem_edgeFinset.mpr (show H.Adj a b from iz),rfl⟩
  have bound := (card_le_card small).trans card_image_le
  rw [card_image_of_injOn einj,mc] at bound
  change 3≤e at bound
  omega

#print axioms at_most_two_originals_85

/-- Three or more full singletons with a single low contact suffice for a
cut leaving at most seventeen monochromatic edges in the four-class case. -/
theorem three_originals_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=9)
    (many : 3≤(univ.filter fun x => G.degree x=8 ∧
      (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧
      (G.neighborFinset x∩(univ.filter fun v => G.degree v<8)).card=1).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
  let L := univ.filter fun x => G.degree x<8
  let M := (B\L).filter fun x => (G.neighborFinset x∩L).card=1
  have hi : M.card≤2 := at_most_two_originals_85 G sat order mass cap types p dp pc bad
  have sub : (univ.filter fun x => G.degree x=8 ∧
      (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧ (G.neighborFinset x∩L).card=1)⊆M := by
    intro v vm
    obtain ⟨_,deg,unique,one⟩ := mem_filter.mp vm
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,unique⟩,by simp [L,deg]⟩,one⟩
  exact (by decide : ¬3≤2) (many.trans ((card_le_card sub).trans hi))

#print axioms three_originals_cut_85

/-- With three low edges, the repeated vertices touching a low form a
single triple class or two pair classes, respectively. -/
theorem three_edge_profiles_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=17) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=9)
    (edges : (G.induce ((univ.filter fun x => G.degree x<8) : Set V)).edgeFinset.card=3)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun v => G.degree v<8
    let M := (B\L).filter fun v => (G.neighborFinset v∩L).card=1
    let P := Bᶜ
    let A := P.filter fun v => (G.neighborFinset v∩L).card=1
    (∀ v∈P,(G.neighborFinset v∩L).card≤1) ∧
      ((M.card=1 ∧ A.card=3 ∧ (A.image (fun v => G.neighborFinset v)).card=1) ∨
       (M.card=2 ∧ A.card=4 ∧ (A.image (fun v => G.neighborFinset v)).card=2)) := by
  classical
  intro B L M P A
  let e := (G.induce (L : Set V)).edgeFinset.card
  let n := ∑ v∈P,(mask G L v).card
  change e=3 at edges
  obtain ⟨pos,_,_,_,_,vol,_⟩ := FourTraceGraph17.four_class_frontier_85 G sat order mass cap types p dp pc bad
  change 1≤M.card at pos
  change n+2*e=8+M.card at vol
  have hi : M.card≤2 := at_most_two_originals_85 G sat order mass cap types p dp pc bad
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  have tight : 2*M.card≤A.card := NineteenPairs85.disjoint_replacement_budget_85 G sat order mass cap floor bad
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
  let labels := A.image (N G)
  have lo : M.card≤labels.card := FourTraceGraph17.exchange_class_bound G sat order mass cap floor bad
  have lower := sum_le_sum (s:=labels) (fun Y (ym : Y∈labels) => show 2≤(A.filter fun v => N G v=Y).card by
    obtain ⟨x,xa,rfl⟩ := mem_image.mp ym
    have eq : A.filter (fun v => N G v=N G x)=P.filter (fun v => N G v=N G x) := by
      ext v
      constructor
      · intro h
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      · intro h
        obtain ⟨vp,row⟩ := mem_filter.mp h
        have one : (N G v∩L).card=1 := by rw [row]; exact (mem_filter.mp xa).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨vp,one⟩,row⟩
    rw [eq]
    exact repeated_class_size G P rfl _ (mem_image_of_mem _ (mem_filter.mp xa).1))
  have sum := fiberSum G A
  change (∑ Y∈labels,(A.filter fun v => N G v=Y).card)=A.card at sum
  rw [sum,sum_const,Nat.nsmul_eq_mul] at lower
  change (∀ v∈P,d v≤1) ∧ ((M.card=1 ∧ A.card=3 ∧ labels.card=1) ∨
    (M.card=2 ∧ A.card=4 ∧ labels.card=2))
  exact ⟨single,by omega⟩

#print axioms three_edge_profiles_85

end Erdos23AdjacentNine.ThreeExchange17
