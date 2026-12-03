import SixBipartition16

/-! Two full singleton vertices with a single low neighbour cannot coexist
in the six-pair branch. Replacements act as copies away from the four lows. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixOriginalCut16
open SixteenExchange (lows uniques fullRows originals others)
open FiveTotals16 (edgesOn)
open private mask mask_add internal_sum Independent neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private N from Deficit85
open private exchange from TriplePairs18
open private disjoint_replacements from EighteenCut85
open private full_budget outside_degree from SixEdgeCounts16

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem row_agrees (L : Finset V) {u x v : V} (row : N G u\L=N G x\L) (vl : v∉L) :
    G.Adj u v ↔ G.Adj x v := by
  have m : v∈N G u\L ↔ v∈N G x\L := row ▸ Iff.rfl
  simpa [vl,N] using m

private theorem among_copies (L : Finset V) (u x v y : V)
    (ur : N G u\L=N G x\L) (vr : N G v\L=N G y\L) (vl : v∉L) (xl : x∉L) :
    G.Adj u v ↔ G.Adj x y :=
  (row_agrees G L ur vl).trans ((G.adj_comm x v).trans ((row_agrees G L vr xl).trans (G.adj_comm y x)))

private theorem independent_nonedge (L H K W : Finset V) (x y : V) (no : ¬G.Adj x y)
    (hl : ∀ v∈H,v∉L) (kl : ∀ v∈K,v∉L) (wl : ∀ v∈W,v∉L)
    (xh : x∈H) (yk : y∈K)
    (hr : ∀ v∈H,N G v\L=N G x\L) (kr : ∀ v∈K,N G v\L=N G y\L)
    (wi : Independent G W) (wx : ∀ v∈W,¬G.Adj x v) (wy : ∀ v∈W,¬G.Adj y v)
    (hk : Disjoint H K) (hw : Disjoint H W) (kw : Disjoint K W) :
    H.card+K.card+W.card≤G.indepNum := by
  classical
  have ih {v u} (vm : v∈H) (um : u∈H) : ¬G.Adj v u :=
    fun adj => ((among_copies G L v x u x (hr v vm) (hr u um) (hl u um) (hl x xh)).mp adj).ne rfl
  have ik {v u} (vm : v∈K) (um : u∈K) : ¬G.Adj v u :=
    fun adj => ((among_copies G L v y u y (kr v vm) (kr u um) (kl u um) (kl y yk)).mp adj).ne rfl
  have cross {v u} (vm : v∈H) (um : u∈K) : ¬G.Adj v u :=
    fun adj => no ((among_copies G L v x u y (hr v vm) (kr u um) (kl u um) (hl x xh)).mp adj)
  have hW {v u} (vm : v∈H) (um : u∈W) : ¬G.Adj v u :=
    fun adj => wx _ um ((row_agrees G L (hr v vm) (wl u um)).mp adj)
  have kW {v u} (vm : v∈K) (um : u∈W) : ¬G.Adj v u :=
    fun adj => wy _ um ((row_agrees G L (kr v vm) (wl u um)).mp adj)
  have ind : G.IsIndepSet ((H∪K∪W : Finset V) : Set V) := by
    intro v vm u um _ adj
    simp only [Finset.mem_coe,mem_union] at vm um
    rcases vm with (vh|vk)|vw <;> rcases um with (uh|uk)|uw
    · exact ih vh uh adj
    · exact cross vh uk adj
    · exact hW vh uw adj
    · exact cross uh vk adj.symm
    · exact ik vk uk adj
    · exact kW vk uw adj
    · exact hW uh vw adj.symm
    · exact kW uk vw adj.symm
    · exact wi v vw u uw adj
  have bound := ind.card_le_indepNum
  change (H∪K∪W).card≤_ at bound
  rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨hw,kw⟩),card_union_of_disjoint hk] at bound

private theorem same_hits (U M O : Finset V) (x y : V)
    (members : M={x,y}) (un : M∪O=U) (dis : Disjoint M O) (ind : Independent G O)
    (even : ∀ v∈O,2 ∣ (mask G U v).card) (v : V) (vo : v∈O) :
    G.Adj y v → G.Adj x v := by
  intro yv
  have zero : mask G O v=∅ := eq_empty_iff_forall_notMem.mpr (fun u m =>
    ind v vo u (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
  have part := mask_add G v M O dis
  rw [un,zero,card_empty,add_zero] at part
  have parity := even v vo
  rw [part] at parity
  by_contra no
  have one : mask G M v={y} := by
    ext u
    constructor
    · intro um
      obtain ⟨vu,mu⟩ := mem_inter.mp um
      rw [members,mem_insert,mem_singleton] at mu
      rcases mu with rfl|rfl
      · exact (no ((G.mem_neighborFinset _ _).mp vu).symm).elim
      · exact mem_singleton_self _
    · rintro h
      obtain rfl := mem_singleton.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yv.symm,members ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  rw [one,card_singleton] at parity; omega

private theorem matching_degrees (L A B : Finset V) (a b c d : V) (ab : G.Adj a b) (cd : G.Adj c d)
    (ha : A={a,b}) (hb : B={c,d}) (cover : A∪B=L) (lc : L.card=4) (ec : edgesOn G L≤2) :
    ∀ v∈L,(mask G L v).card=1 := by
  classical
  have subA : A⊆L := cover ▸ subset_union_left
  have subB : B⊆L := cover ▸ subset_union_right
  have positive (x y : V) (edge : G.Adj x y) (s : ({x,y} : Finset V)⊆L) (v : V) (m : v∈({x,y} : Finset V)) :
      1≤(mask G L v).card := by
    rw [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,s (mem_insert_of_mem (mem_singleton_self _))⟩⟩
    · exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,s (mem_insert_self ..)⟩⟩
  have unit (v) (m : v∈L) : 1≤(mask G L v).card := by
    rw [←cover,mem_union] at m
    exact m.elim (fun h => positive a b ab (ha ▸ subA) v (ha ▸ h)) (fun h => positive c d cd (hb ▸ subB) v (hb ▸ h))
  have vol : (∑ v∈L,(mask G L v).card)=2*edgesOn G L := FiveHighParts.induced_volume G L
  have lower := sum_le_sum unit
  have four : (∑ _v∈L,(1:ℕ))=4 := by simp [lc]
  have eq : (∑ _v∈L,(1:ℕ))=∑ v∈L,(mask G L v).card := by omega
  exact fun v vm => ((sum_eq_sum_iff_of_le unit).mp eq v vm).symm

private theorem edge_cap (K : Finset V) (a b v : V) (eq : K={a,b}) (ab : G.Adj a b) (tri : G.CliqueFree 3) :
    (mask G K v).card≤1 := by
  have sub : mask G K v⊆K := inter_subset_right
  by_contra! large
  have kc : K.card=2 := eq ▸ card_pair ab.ne
  have same := eq_of_subset_of_card_le sub (show K.card≤(mask G K v).card by omega)
  have see (u) (um : u∈K) : u∈N G v := (mem_inter.mp (same.symm ▸ um : u∈mask G K v)).1
  exact neighbor_independent G tri v a b (see a (eq ▸ mem_insert_self ..))
    (see b (eq ▸ mem_insert_of_mem (mem_singleton_self _))) ab

private theorem matching_parity (L U M O : Finset V) (x y a b c d : V)
    (members : M={x,y}) (xy : x≠y) (split : M∪O=U) (mo : Disjoint M O) (oc : O.card=4)
    (al : a∈L) (bl : b∈L) (cl : c∈L) (dl : d∈L) (ab : G.Adj a b) (cd : G.Adj c d)
    (apart : Disjoint ({a,b} : Finset V) {c,d}) (lc : L.card=4) (ec : edgesOn G L≤2) (tri : G.CliqueFree 3)
    (lx : mask G L x={a}) (ly : mask G L y={c}) (two : ∀ v∈O,(mask G L v).card=2)
    (odd : ∀ i∈L,¬2 ∣ G.degree i)
    (row : ∀ i,∃ k,G.degree i=(mask G L i).card+(mask G U i).card+2*k) : False := by
  classical
  let A : Finset V := {a,b}
  let B : Finset V := {c,d}
  have asub : A⊆L := insert_subset al (singleton_subset_iff.mpr bl)
  have bsub : B⊆L := insert_subset cl (singleton_subset_iff.mpr dl)
  have size : (A∪B).card=4 := by rw [card_union_of_disjoint apart,show A.card=2 from card_pair ab.ne,
    show B.card=2 from card_pair cd.ne]
  have cover : A∪B=L := eq_of_subset_of_card_le (union_subset asub bsub) (by omega)
  have deg := matching_degrees G L A B a b c d ab cd rfl rfl cover lc ec
  have even (i) (im : i∈A) : 2 ∣ (mask G U i).card := by
    obtain ⟨k,eq⟩ := row i
    rw [deg i (asub im)] at eq; have h := odd i (asub im); omega
  have par := Finset.dvd_sum even
  rw [internal_sum G A U] at par
  have one (v) (vm : v∈O) : (mask G A v).card=1 := by
    have eq := mask_add G v A B apart
    rw [cover,two v vm] at eq
    have l := edge_cap G A a b v rfl ab tri; have r := edge_cap G B c d v rfl cd tri
    omega
  have restrict (v) : mask G A v=mask G L v∩A := by
    simp only [mask,inter_assoc,inter_eq_right.mpr asub]
  have rx : (mask G A x).card=1 := by
    rw [restrict,lx,inter_eq_left.mpr (singleton_subset_iff.mpr (show a∈A from mem_insert_self ..)),card_singleton]
  have rc : c∉A := fun m => Finset.disjoint_left.mp apart m (mem_insert_self ..)
  have ry : (mask G A y).card=0 := by rw [restrict,ly,Finset.disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr rc),card_empty]
  rw [←split,sum_union mo,sum_congr (s₁:=O) rfl one,sum_const,Nat.nsmul_eq_mul,oc,
    members,sum_insert (by simpa using xy),sum_singleton,rx,ry] at par
  omega

/-- Two full singletons with exactly one low neighbour always give the
required cut in the sixteen-neighbourhood branch. -/
theorem two_originals_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (count : (originals G).card=2) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let L := lows G
  let U := fullRows G
  let M := originals G
  let O := others G
  let P := (uniques G)ᶜ
  have ht : 14≤(univ.image (fun v => G.neighborFinset v)).card := by omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆uniques G at sub
  obtain ⟨jc,_,uc,classes,_⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  obtain ⟨F⟩ := SixteenExchange.exchange_model_85 G sat order mass cap types p dp bad 6 jc
  obtain ⟨D,_,_,double⟩ := OneTriple85.pair_representatives G P classes
  change ∀ v,(mask G P v).card=2*(mask G D v).card at double
  have mu : M⊆U := filter_subset _ _
  have ou : O⊆U := sdiff_subset
  have split : M∪O=U := union_sdiff_of_subset mu
  have mo : Disjoint M O := disjoint_sdiff
  have oc : O.card=4 := by rw [show O=U\M from rfl,card_sdiff_of_subset mu,uc,count]
  obtain ⟨x,y,xy,ms⟩ := card_eq_two.mp count
  change M={x,y} at ms
  have xm : x∈M := ms.symm ▸ mem_insert_self ..
  have ym : y∈M := ms.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have full (v) (vm : v∈U) := outside_degree G cap v (mem_sdiff.mp vm).2
  have only (v) (vm : v∈U) : ∀ u,N G u=N G v → u=v := (mem_filter.mp (mem_sdiff.mp vm).1).2
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  have alpha := Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad
  obtain ⟨a,al,b,bl,ab,lx,X,xc,xs,rx⟩ := exchange G sat order mass cap floor bad L rfl x
    (full x (mu xm)) (only x (mu xm)) (mem_filter.mp xm).2
  obtain ⟨c,cl,d,dl,cd,ly,Y,yc,ys,ry⟩ := exchange G sat order mass cap floor bad L rfl y
    (full y (mu ym)) (only y (mu ym)) (mem_filter.mp ym).2
  change X⊆P at xs; change Y⊆P at ys
  have pl (v) (vm : v∈P) : v∉L := fun vl => mem_compl.mp vm (sub vl)
  have off (v) (vm : v∈U) : v∉L := (mem_sdiff.mp vm).2
  have fresh (v) (vm : v∈U) : v∉P := fun vp => mem_compl.mp vp (mem_sdiff.mp vm).1
  let H := insert x X
  let K := insert y Y
  have xh : x∈H := mem_insert_self ..
  have yk : y∈K := mem_insert_self ..
  have hl (v) (vm : v∈H) : v∉L := (mem_insert.mp vm).elim (fun eq => eq ▸ off x (mu xm)) (fun m => pl v (xs m))
  have kl (v) (vm : v∈K) : v∉L := (mem_insert.mp vm).elim (fun eq => eq ▸ off y (mu ym)) (fun m => pl v (ys m))
  have hr (v) (vm : v∈H) : N G v\L=N G x\L := (mem_insert.mp vm).elim (fun eq => eq ▸ rfl) (fun m => (rx v m).2)
  have kr (v) (vm : v∈K) : N G v\L=N G y\L := (mem_insert.mp vm).elim (fun eq => eq ▸ rfl) (fun m => (ry v m).2)
  by_cases adj : G.Adj x y
  · have contact (q r i : V) (T : Finset V) (first : mask G L i={q})
        (second : ∀ v∈T,mask G L v={r}) (nonempty : T.Nonempty) :
        ∀ t∈({q,r} : Finset V),∃ v∈insert i T,G.Adj v t := by
      intro t tm; rw [mem_insert,mem_singleton] at tm
      have hits (v z : V) (eq : mask G L v={z}) : G.Adj v z :=
        (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ mem_singleton_self z : z∈mask G L v)).1
      rcases tm with rfl|rfl
      · exact ⟨i,mem_insert_self ..,hits _ _ first⟩
      · obtain ⟨v,m⟩ := nonempty; exact ⟨v,mem_insert_of_mem m,hits _ _ (second v m)⟩
    have left := contact a b x X lx (fun v vm => (rx v vm).1) (card_pos.mp (by omega))
    have right := contact c d y Y ly (fun v vm => (ry v vm).1) (card_pos.mp (by omega))
    have apart : Disjoint ({a,b} : Finset V) {c,d} := by
      apply Finset.disjoint_left.mpr; intro t tl tr
      obtain ⟨v,vm,vt⟩ := left t tl
      obtain ⟨u,um,ut⟩ := right t tr
      have vu := (among_copies G L v x u y (hr v vm) (kr u um) (kl u um) (hl x xh)).mpr adj
      exact neighbor_independent G sat.prop t v u ((G.mem_neighborFinset _ _).mpr vt.symm)
        ((G.mem_neighborFinset _ _).mpr ut.symm) vu
    have bound : edgesOn G L≤2 := by
      have h := SixBipartition16.remaining_edge_counts_85 G sat order mass cap types p dp bad
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
      rcases h with ⟨_,e,_,_⟩|⟨_,e,_,_⟩|⟨_,e,_,_⟩|⟨_,e,_,_⟩ <;> change edgesOn G L=_ at e <;> omega
    have no6 := (TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad).2.1
    have odd (i) (il : i∈L) : ¬2 ∣ G.degree i := by
      have lt : G.degree i<8 := (mem_filter.mp il).2
      have lower := floor i
      have ne : G.degree i≠6 := fun h => notMem_empty i
        (card_eq_zero.mp no6 ▸ (mem_filter.mpr ⟨mem_univ i,h⟩ : i∈univ.filter fun v => G.degree v=6))
      omega
    apply matching_parity G L U M O x y a b c d ms xy split mo oc al bl cl dl ab cd apart lc bound sat.prop lx ly F.two odd
    intro i; refine ⟨(mask G D i).card,?_⟩
    have h := mask_add G i (uniques G) P (show Disjoint (uniques G) P from disjoint_compl_right)
    have k := mask_add G i L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=uniques G from union_sdiff_of_subset sub] at k
    rw [show uniques G∪P=univ from union_compl _,show mask G univ i=G.neighborFinset i by simp [mask],
      G.card_neighborFinset_eq_degree,k,double] at h
    exact h
  · have sep := disjoint_replacements G sat.prop alpha.le L X Y x y a c b d xy (only y (mu ym)) (full x (mu xm))
      al cl ab cd lx ly rx ry
    let W := O\N G x
    have wo : W⊆O := sdiff_subset
    have woff (v) (vm : v∈W) := off v (ou (wo vm))
    have ind := AssignedSides16.independent_others_85 G sat order mass cap types p dp bad ⟨x,xm⟩
    have wi : Independent G W := fun v vm u um => ind v (wo vm) u (wo um)
    have wx (v) (vm : v∈W) : ¬G.Adj x v := fun h => (mem_sdiff.mp vm).2 ((G.mem_neighborFinset _ _).mpr h)
    have even (v) (vm : v∈O) : 2 ∣ (mask G U v).card := by
      have h := full_budget G cap sub D double v (ou vm)
      change (N G v∩L).card+(mask G U v).card+_=8 at h
      rw [F.two v vm] at h; omega
    have wy (v) (vm : v∈W) : ¬G.Adj y v :=
      fun h => wx v vm (same_hits G U M O x y ms split mo ind even v (wo vm) h)
    have hk : Disjoint H K := disjoint_insert_left.mpr ⟨fun m => (mem_insert.mp m).elim xy (fun h => fresh x (mu xm) (ys h)),
      disjoint_insert_right.mpr ⟨fun h => fresh y (mu ym) (xs h),sep⟩⟩
    have hw : Disjoint H W := disjoint_left.mpr (fun v vh vw => (mem_insert.mp vh).elim
      (fun eq => (mem_sdiff.mp (wo vw)).2 (eq ▸ xm)) (fun m => fresh v (ou (wo vw)) (xs m)))
    have kw : Disjoint K W := disjoint_left.mpr (fun v vk vw => (mem_insert.mp vk).elim
      (fun eq => (mem_sdiff.mp (wo vw)).2 (eq ▸ ym)) (fun m => fresh v (ou (wo vw)) (ys m)))
    have size := independent_nonedge G L H K W x y adj hl kl woff xh yk hr kr wi wx wy hk hw kw
    have hc : H.card=X.card+1 := card_insert_of_notMem (fun m => fresh x (mu xm) (xs m))
    have kc : K.card=Y.card+1 := card_insert_of_notMem (fun m => fresh y (mu ym) (ys m))
    have thin := AssignedRows16.at_most_one_double_neighbour_85 G sat order mass cap types p dp bad x xm
    have wc := card_sdiff_add_card_inter O (N G x)
    rw [inter_comm] at wc
    change W.card+(N G x∩O).card=O.card at wc
    change (N G x∩O).card≤1 at thin
    omega

#print axioms two_originals_cut_85

/-- Every full singleton in a remaining obstruction meets two lows. The
four lows span one edge, and the full singletons span zero or four. -/
theorem remaining_double_contacts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    originals G=∅ ∧ (∀ x∈fullRows G,(G.neighborFinset x∩lows G).card=2) ∧ edgesOn G (lows G)=1 ∧
      ((edgesOn G (fullRows G)=0 ∧ edgesOn G (uniques G)ᶜ=24) ∨
       (edgesOn G (fullRows G)=4 ∧ edgesOn G (uniques G)ᶜ=28)) := by
  obtain ⟨jc,_,_,_,counts⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  have none := counts.resolve_right (fun two => bad (two_originals_cut_85 G sat order mass cap types p dp two))
  have em := card_eq_zero.mp none
  obtain ⟨F⟩ := SixteenExchange.exchange_model_85 G sat order mass cap types p dp bad 6 jc
  have two := F.two
  rw [show others G=fullRows G by unfold others; rw [em,sdiff_empty]] at two
  exact ⟨em,two,SixBipartition16.zero_contact_counts_85 G sat order mass cap types p dp bad none⟩

#print axioms remaining_double_contacts_85
end Erdos23AdjacentNine.SixOriginalCut16
