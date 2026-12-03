import PairHigh85

/-! Twin multiplicities and full-degree singleton neighbourhoods in the 85-edge branch. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.RowBound85
open private mono loss_on_union complete_to_independent Independent mask mask_add neighbor_independent maximum_family internal_sum
  equal_of_neighbor_subset transfer volume_peel independent_zero loss_by_sides from AdjacentNine
open private ind_union from FiveAvoid85
open private six_low symm_mem from FivePair85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Removing a twin family and its common neighbourhood bounds the internal degree
of each remaining vertex by the independence number minus the family size. -/
theorem twin_budget_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (D : Finset V) (same : ∀ d∈D,G.neighborFinset d=G.neighborFinset x) :
    170 ≤ 2*(∑ a∈G.neighborFinset x,G.degree a)+(22-G.degree x-D.card)*(8-D.card) := by
  classical
  let A := G.neighborFinset x
  let R := Aᶜ\D
  have ac : A.card=G.degree x := G.card_neighborFinset_eq_degree x
  have alpha := (Nine85.independence_in_obstruction_85 G tri order mass cap bad).le
  have bound (I : Finset V) (ii : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet I from fun _ hm _ hn _ => ii _ hm _ hn).card_le_indepNum.trans alpha
  change ∀ d∈D,G.neighborFinset d=A at same
  have ds : D⊆Aᶜ := by
    intro d dm; apply mem_compl.mpr
    intro dA
    have self : d∈G.neighborFinset d := (same d dm).symm ▸ dA
    exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp self)
  have id' : Independent G D := fun d dm e em h => mem_compl.mp (ds em) (same d dm ▸ (G.mem_neighborFinset _ _).mpr h)
  have ia : Independent G A := fun a ha b hb => neighbor_independent G tri x a b ha hb
  have rc : R.card=22-G.degree x-D.card := by
    change (Aᶜ\D).card=_
    rw [card_sdiff_of_subset ds,card_compl,order,ac]
  have rr (v) : (mask G R v).card≤8-D.card := by
    have clear : Disjoint D (mask G R v) := Finset.disjoint_left.mpr fun t td m => (mem_sdiff.mp (mem_inter.mp m).2).2 td
    have ii : Independent G (mask G R v) := fun a ha b hb => neighbor_independent G tri v a b (mem_inter.mp ha).1 (mem_inter.mp hb).1
    have h := bound _ (ind_union G _ _ id' ii (fun d dm t tm e => mem_compl.mp (mem_sdiff.mp (mem_inter.mp tm).2).1
      (same d dm ▸ (G.mem_neighborFinset _ _).mpr e)))
    rw [card_union_of_disjoint clear] at h; omega
  have vol := volume_peel G R D (show Disjoint R D from sdiff_disjoint)
  have zero (d) (dm : d∈D) : (mask G Aᶜ d).card=0 := by
    change (G.neighborFinset d∩Aᶜ).card=0
    rw [show G.neighborFinset d=A from same d dm,inter_compl]; rfl
  rw [show R∪D=Aᶜ from sdiff_union_of_subset ds,independent_zero G D id',sum_eq_zero zero] at vol
  have cut := loss_by_sides G A
  rw [independent_zero G A ia] at cut
  have exactCut := independent_identity G A ia
  rw [mass] at exactCut
  have b := sum_le_sum (s:=R) (fun v _ => rr v)
  rw [sum_const,Nat.nsmul_eq_mul,rc] at b
  change 170≤2*(∑ a∈A,G.degree a)+_
  omega

#print axioms twin_budget_85

/-- No open neighbourhood occurs four times in an obstruction. -/
theorem twin_cap_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (D : Finset V) (same : ∀ d∈D,G.neighborFinset d=G.neighborFinset x) : D.card≤3 := by
  classical
  by_contra! four
  obtain ⟨T,td,tc⟩ := exists_subset_card_eq four
  have h := twin_budget_85 G tri order mass cap bad x T (fun d m => same d (td m))
  have b := sum_le_sum (s:=G.neighborFinset x) (fun a _ => cap a)
  rw [sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree] at b
  rw [tc] at h
  change 170≤2*_+(22-G.degree x-4)*4 at h
  have := cap x; omega

#print axioms twin_cap_85

/-- A triple of twins of degree seven has at most one degree-seven neighbour. -/
theorem low_triple_row_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (dx : G.degree x=7) (D : Finset V) (three : D.card=3)
    (same : ∀ d∈D,G.neighborFinset d=G.neighborFinset x) :
    ((G.neighborFinset x).filter fun v => G.degree v=7).card≤1 := by
  classical
  let A := G.neighborFinset x
  let L := A.filter fun v => G.degree v=7
  have sub : L⊆A := filter_subset _ _
  have ac : A.card=7 := (G.card_neighborFinset_eq_degree x).trans dx
  have h := twin_budget_85 G tri order mass cap bad x D same
  rw [dx,three] at h
  change 170≤2*(∑ a∈A,G.degree a)+60 at h
  have g := sum_sdiff sub (f:=fun a => G.degree a)
  rw [sum_congr (s₁:=L) rfl (fun v m => show G.degree v=7 from (mem_filter.mp m).2),sum_const,Nat.nsmul_eq_mul] at g
  have b := sum_le_sum (s:=A\L) (fun v _ => cap v)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset sub,ac] at b
  have lim := (card_le_card sub).trans_eq ac
  change L.card≤1
  omega

#print axioms low_triple_row_85

/-- An independent eight-set of full vertices sends at least 34 edges to
full-degree vertices. All these edges leave the set. -/
theorem eight_full_incidence_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8) (floor : ∀ v,7≤G.degree v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (A : Finset V) (eight : A.card=8) (ia : ∀ a∈A,∀ b∈A,¬G.Adj a b)
    (full : ∀ a∈A,G.degree a=8) :
    34≤∑ a∈A,((G.neighborFinset a).filter fun v => G.degree v=8).card := by
  classical
  let N (v : V) := G.neighborFinset v
  let F := univ.filter fun v => ∀ a∈A,v∈N a
  let H := Aᶜ.filter fun v => G.degree v=8
  have alpha := (Nine85.independence_in_obstruction_85 G tri order mass cap bad).le
  have bound (I : Finset V) (ii : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet I from fun _ m _ n _ => ii _ m _ n).card_le_indepNum.trans alpha
  have non := card_pos.mp (show 0<A.card by omega)
  have haj := maximum_family G N A 8 (fun a m => (G.card_neighborFinset_eq_degree _).trans (full a m))
    (fun a _ b mb d md => neighbor_independent G tri a b d mb md) bound non
  change 16≤(A.biUnion N).card+F.card at haj
  have outside : A.biUnion N⊆Aᶜ := by
    intro x xm; obtain ⟨a,am,xa⟩ := mem_biUnion.mp xm
    exact mem_compl.mpr fun h => ia a am x h ((G.mem_neighborFinset _ _).mp xa)
  have cc : Aᶜ.card=14 := by rw [card_compl,order,eight]
  have two : 2≤F.card := by have := (card_le_card outside).trans_eq cc; omega
  have included (v) (vm : v∈F) : A⊆N v := fun a am => symm_mem G ((mem_filter.mp vm).2 a am)
  have fh : F⊆H := by
    intro v vm
    obtain ⟨a,am⟩ := non
    have dv := card_le_card (included v vm)
    change A.card≤(G.neighborFinset v).card at dv
    rw [eight,G.card_neighborFinset_eq_degree] at dv
    exact mem_filter.mpr ⟨mem_compl.mpr fun va => ia v va a am ((G.mem_neighborFinset _ _).mp (included v vm am)),le_antisymm (cap v) dv⟩
  have hh : 8≤H.card := by
    have sub : H⊆Aᶜ := filter_subset _ _
    have h := six_low G order mass cap (Aᶜ\H) (fun v m => by
      have ne : G.degree v≠8 := fun e => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,e⟩)
      have := cap v; have := floor v; omega)
    rw [card_sdiff_of_subset sub,cc] at h; omega
  have total : (∑ a∈A,G.degree a)=64 := by rw [sum_congr rfl full,sum_const,Nat.nsmul_eq_mul,eight]
  have degree3 (v) (vm : v∈H) : 3≤(mask G A v).card := by
    have dis : Disjoint A {v} := Finset.disjoint_left.mpr fun a am av => mem_compl.mp (mem_filter.mp vm).1 (mem_singleton.mp av ▸ am)
    have single : Independent G {v} := by intro a am b bm; rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl _
    have h := transfer G A {v} dis ia single
    rw [total,mass,sum_singleton,sum_singleton,(mem_filter.mp vm).2] at h
    have gt : ¬lossOn G univ (fun t => decide (t∈A∪{v}))≤34 := fun le => bad ⟨_,le⟩
    omega
  have count := sum_sdiff fh (f:=fun v => (mask G A v).card)
  have b := sum_le_sum (s:=H\F) (fun v m => degree3 v (mem_sdiff.mp m).1)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset fh] at b
  have allF (v) (vm : v∈F) : (mask G A v).card=8 := by
    change (N v∩A).card=8; rw [inter_eq_right.mpr (included v vm),eight]
  rw [sum_congr (s₁:=F) rfl allF,sum_const,Nat.nsmul_eq_mul] at count
  have row (a) (am : a∈A) : mask G H a=(N a).filter fun v => G.degree v=8 := by
    ext v
    simp only [mask,mem_inter,mem_filter]
    constructor
    · rintro ⟨va,h⟩; exact ⟨va,(mem_filter.mp h).2⟩
    · rintro ⟨va,dv⟩; exact ⟨va,mem_filter.mpr ⟨mem_compl.mpr (fun m => ia a am v m ((G.mem_neighborFinset _ _).mp va)),dv⟩⟩
  have exchange := internal_sum G A H
  rw [sum_congr (s₁:=A) rfl (fun a am => congrArg card (row a am))] at exchange
  have := card_le_card fh
  change 34≤∑ a∈A,((N a).filter fun v => G.degree v=8).card
  omega

#print axioms eight_full_incidence_85

/-- At most seven full-degree vertices have a unique open neighbourhood. -/
theorem seven_full_singletons_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (A : Finset V) (full : ∀ a∈A,G.degree a=8)
    (unique : ∀ a∈A,∀ v,G.neighborFinset v=G.neighborFinset a → v=a) : A.card≤7 := by
  classical
  have ia : Independent G A := fun a am b bm => (PairHigh85.singleton_low_overlap_85 G sat order mass cap floor
    a b (full a am) (full b bm) (unique a am) (unique b bm) bad).2
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have ac := (show G.IsIndepSet A from fun _ m _ n _ => ia _ m _ n).card_le_indepNum.trans alpha
  by_contra! many
  have count := eight_full_incidence_85 G sat.prop order mass cap floor bad A (by omega) ia full
  have row (a) (am : a∈A) : ((G.neighborFinset a).filter fun v => G.degree v=8).card≤4 := by
    let N := G.neighborFinset a
    let L := N.filter fun v => G.degree v=7
    let H := N.filter fun v => G.degree v=8
    have dis : Disjoint L H := Finset.disjoint_left.mpr fun v m n => by have := (mem_filter.mp m).2; have := (mem_filter.mp n).2; omega
    have lim := card_le_card (union_subset (show L⊆N from filter_subset _ _) (show H⊆N from filter_subset _ _))
    rw [card_union_of_disjoint dis,show N.card=8 from (G.card_neighborFinset_eq_degree _).trans (full a am)] at lim
    have l : 4≤L.card := PairHigh85.singleton_four_seven_85 G sat order mass cap floor a (full a am) (unique a am) bad
    change H.card≤4; omega
  have ub := sum_le_sum row
  rw [sum_const,Nat.nsmul_eq_mul] at ub; omega

#print axioms seven_full_singletons_85

/-- The high neighbours of a unique full-degree vertex form one pair, one
triple, or two complete twin pairs. The class sizes refer to the whole graph. -/
theorem singleton_high_classes_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x) :
    let Q := (G.neighborFinset x).filter fun v => G.degree v=8
    let D (q : V) := univ.filter fun v => G.neighborFinset v=G.neighborFinset q
    (∃ q∈Q,Q=D q ∧ (Q.card=2 ∨ Q.card=3)) ∨
    (∃ q∈Q,∃ r∈Q,G.neighborFinset q≠G.neighborFinset r ∧
      (D q).card=2 ∧ (D r).card=2 ∧ Disjoint (D q) (D r) ∧ D q∪D r=Q) := by
  classical
  intro Q D
  let A := G.neighborFinset x
  let L := A.filter fun v => G.degree v=7
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have dis : Disjoint L Q := Finset.disjoint_left.mpr fun v lv qv => by have := (mem_filter.mp lv).2; have := (mem_filter.mp qv).2; omega
  have join : L∪Q=A := by
    apply Subset.antisymm (union_subset (show L⊆A from filter_subset _ _) (show Q⊆A from filter_subset _ _))
    intro v vm
    have c := cap v; have f := floor v
    by_cases d : G.degree v=7
    · exact mem_union_left _ (mem_filter.mpr ⟨vm,d⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨vm,by omega⟩)
  have card := card_union_of_disjoint dis
  rw [join,ac] at card
  have l4 : 4≤L.card := PairHigh85.singleton_four_seven_85 G sat order mass cap floor x dx unique bad
  have l6 := six_low G order mass cap L (fun v m => (mem_filter.mp m).2)
  have contain (q) (qm : q∈Q) : D q⊆Q := by
    intro r rm
    have eq := (mem_filter.mp rm).2
    have qr := symm_mem G (mem_filter.mp qm).1
    exact mem_filter.mpr ⟨symm_mem G (eq.symm ▸ qr), (G.card_neighborFinset_eq_degree _).symm.trans
      ((congrArg Finset.card eq).trans ((G.card_neighborFinset_eq_degree _).trans (mem_filter.mp qm).2))⟩
  have bounds (q) (qm : q∈Q) : 2≤(D q).card ∧ (D q).card≤3 := by
    refine ⟨?_,twin_cap_85 G sat.prop order mass cap bad q (D q) (fun v vm => (mem_filter.mp vm).2)⟩
    by_contra! one
    have uq (v) (eq : G.neighborFinset v=G.neighborFinset q) : v=q :=
      card_le_one.mp (by omega : (D q).card≤1) v (mem_filter.mpr ⟨mem_univ _,eq⟩) q (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    exact (PairHigh85.singleton_low_overlap_85 G sat order mass cap floor x q dx (mem_filter.mp qm).2 unique uq bad).2
      ((G.mem_neighborFinset _ _).mp (mem_filter.mp qm).1)
  obtain ⟨q,qm⟩ := card_pos.mp (show 0<Q.card by omega)
  obtain ⟨minq,maxq⟩ := bounds q qm
  by_cases one : Q⊆D q
  · have eq := Subset.antisymm one (contain q qm)
    exact Or.inl ⟨q,qm,eq,by rw [eq]; omega⟩
  obtain ⟨r,rm,nr⟩ := not_subset.mp one
  have diff : G.neighborFinset q≠G.neighborFinset r := fun e => nr (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
  have no : Disjoint (D q) (D r) := Finset.disjoint_left.mpr fun v vq vr => diff ((mem_filter.mp vq).2.symm.trans (mem_filter.mp vr).2)
  have inc := union_subset (contain q qm) (contain r rm)
  have c := card_union_of_disjoint no
  have lim := card_le_card inc
  have br := (bounds r rm).1
  exact Or.inr ⟨q,qm,r,rm,diff,by omega,by omega,no,eq_of_subset_of_card_le inc (by omega)⟩

#print axioms singleton_high_classes_85

/-- With four high neighbours in two twin pairs, the representative rows
intersect in three to seven places and leave exactly two fewer exterior vertices. -/
theorem two_pair_intersection_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (q r : V) (qx : q∈G.neighborFinset x) (rx : r∈G.neighborFinset x)
    (dq : G.degree q=8) (dr : G.degree r=8) (diff : G.neighborFinset q≠G.neighborFinset r) :
    let A := G.neighborFinset x
    let F := G.neighborFinset q∩G.neighborFinset r
    let E := Aᶜ\(G.neighborFinset q∪G.neighborFinset r)
    3≤F.card ∧ F.card≤7 ∧ E.card+2=F.card ∧
    (∀ f∈F,G.neighborFinset f⊆A∪E) := by
  classical
  intro A F E
  let B := G.neighborFinset q∪G.neighborFinset r
  have qc := (G.card_neighborFinset_eq_degree q).trans dq
  have rc := (G.card_neighborFinset_eq_degree r).trans dr
  have ia : Independent G A := fun a am b bm => neighbor_independent G sat.prop x a b am bm
  have out : B⊆Aᶜ := by
    intro t tm; apply mem_compl.mpr; intro ta
    exact (mem_union.mp tm).elim (fun m => ia q qx t ta ((G.mem_neighborFinset _ _).mp m)) (fun m => ia r rx t ta ((G.mem_neighborFinset _ _).mp m))
  have eq := card_union_add_card_inter (G.neighborFinset q) (G.neighborFinset r)
  change B.card+F.card=_ at eq; rw [qc,rc] at eq
  have cc : Aᶜ.card=14 := by rw [card_compl,order,show A.card=8 from (G.card_neighborFinset_eq_degree _).trans dx]
  have ec : E.card=14-B.card := by change (Aᶜ\B).card=_; rw [card_sdiff_of_subset out,cc]
  have bc := (card_le_card out).trans_eq cc
  have env (f) (fm : f∈F) : G.neighborFinset f⊆A∪E := by
    intro t tm; by_cases ta : t∈A
    · exact mem_union_left _ ta
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ta,fun tb => (mem_union.mp tb).elim
        (fun qt => neighbor_independent G sat.prop q f t (mem_inter.mp fm).1 qt ((G.mem_neighborFinset _ _).mp tm))
        (fun rt => neighbor_independent G sat.prop r f t (mem_inter.mp fm).2 rt ((G.mem_neighborFinset _ _).mp tm))⟩)
  have lb : 3≤F.card := by
    by_contra! no
    have ee : E=∅ := card_eq_zero.mp (by omega)
    obtain ⟨f,fm,ne⟩ := exists_mem_ne (s:=F) (by omega) x
    have sub := env f fm; rw [ee,union_empty] at sub
    exact ne (unique f (equal_of_neighbor_subset G sat sub))
  have ub : F.card≤7 := by
    by_contra! no
    have qeq : F=G.neighborFinset q := eq_of_subset_of_card_le inter_subset_left (by omega)
    have req : F=G.neighborFinset r := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact diff (qeq.symm.trans req)
  exact ⟨lb,ub,by omega,env⟩

#print axioms two_pair_intersection_85

/-- Orient a bipartite block against an existing colouring, losing at most
half the edges across the interface, rounded down. -/
private theorem append_block (S T : Finset V) (dis : Disjoint S T) (c d : V → Bool)
    (proper : ∀ v∈T,∀ w∈T,G.Adj v w → d v≠d w) :
    ∃ k : V → Bool,lossOn G (S∪T) k ≤ lossOn G S c+2*((∑ v∈T,(mask G S v).card)/2) := by
  classical
  let color (b : Bool) (v : V) := if v∈T then (if b then !(d v) else d v) else c v
  let cross (b : Bool) := ∑ v∈T,∑ w∈S,mono G (color b) v w
  have value (b) : lossOn G (S∪T) (color b)=lossOn G S c+2*cross b := by
    have sc : lossOn G S (color b)=lossOn G S c := sum_congr rfl fun v vm => sum_congr rfl fun w wm => by
      simp only [mono,color,if_neg (Finset.disjoint_left.mp dis vm),if_neg (Finset.disjoint_left.mp dis wm)]
    have tc : lossOn G T (color b)=0 := sum_eq_zero fun v vm => sum_eq_zero fun w wm => by
      by_cases e : G.Adj v w
      · have ne := proper v vm w wm e
        cases b <;> simp [mono,color,vm,wm,ne]
      · simp [mono,e]
    rw [loss_on_union G S T dis,sc,tc,add_zero]
  have both : cross false+cross true=∑ v∈T,(mask G S v).card := by
    unfold cross; rw [←sum_add_distrib]
    apply sum_congr rfl; intro v vm
    rw [←sum_add_distrib]
    have row : mask G S v=S.filter (G.Adj v) := by ext w; simp [mask,and_comm]
    rw [row,card_filter]
    apply sum_congr rfl; intro w wm
    have out := Finset.disjoint_left.mp dis wm
    by_cases e : G.Adj v w <;> cases dv : d v <;> cases cw : c w <;> simp [mono,color,vm,out,e,dv,cw]
  by_cases le : cross false≤cross true
  · exact ⟨_,(value false).trans_le (by omega)⟩
  · exact ⟨_,(value true).trans_le (by omega)⟩

/-- At the smallest overlap the sole exterior vertex has degree seven and
meets exactly one low root neighbour. The other two common neighbours are twins. -/
theorem three_overlap_exchange_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (sub : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (q r : V) (qx : q∈G.neighborFinset x) (rx : r∈G.neighborFinset x) (dq : G.degree q=8) (dr : G.degree r=8)
    (diff : G.neighborFinset q≠G.neighborFinset r)
    (rows : ∀ v∈G.neighborFinset x\P,G.neighborFinset v=G.neighborFinset q ∨ G.neighborFinset v=G.neighborFinset r)
    (three : (G.neighborFinset q∩G.neighborFinset r).card=3) :
    let A := G.neighborFinset x
    let F := G.neighborFinset q∩G.neighborFinset r
    ∃ z p,z∉A ∧ z≠x ∧ z∉G.neighborFinset q∪G.neighborFinset r ∧
      Aᶜ\(G.neighborFinset q∪G.neighborFinset r)={z} ∧ G.degree z=7 ∧ p∈P ∧
      G.neighborFinset z∩A={p} ∧ (∀ f∈F.erase x,G.neighborFinset f=insert z (A.erase p)) := by
  classical
  intro A F
  let N (v : V) := G.neighborFinset v
  let B := N q∪N r
  let E := Aᶜ\B
  let Y := F.erase x
  have sym {t w} (h : t∈N w) : w∈N t := symm_mem G h
  have size (v) : (N v).card=G.degree v := G.card_neighborFinset_eq_degree _
  have ac : A.card=8 := (size x).trans dx
  have xm : x∈F := mem_inter.mpr ⟨sym qx,sym rx⟩
  have xb : x∈B := mem_union_left _ (sym qx)
  change F.card=3 at three
  have yc : Y.card=2 := by change (F.erase x).card=2; rw [card_erase_of_mem xm,three]
  obtain ⟨_,_,count,env⟩ := two_pair_intersection_85 G sat order x dx unique q r qx rx dq dr diff
  change E.card+2=F.card at count
  change ∀ f∈F,N f⊆A∪E at env
  obtain ⟨z,ez⟩ := card_eq_one.mp (show E.card=1 by omega)
  have zm : z∈E := ez.symm ▸ mem_singleton_self _
  have za := mem_compl.mp (mem_sdiff.mp zm).1
  have zb := (mem_sdiff.mp zm).2
  have zx : z≠x := fun eq => zb (eq.symm ▸ xb)
  let I := N z∩A
  have ia : Independent G A := fun a am b bm => neighbor_independent G sat.prop x a b am bm
  change ∀ v∈A\P,N v=N q ∨ N v=N r at rows
  have ip : I⊆P := by
    intro v vm; by_contra np
    have vz := sym (mem_inter.mp vm).1
    rcases rows v (mem_sdiff.mpr ⟨(mem_inter.mp vm).2,np⟩) with h|h
    · exact zb (mem_union_left _ (h ▸ vz))
    · exact zb (mem_union_right _ (h ▸ vz))
  have cut : Independent G (insert z (A\I)) := by
    intro u um v vm
    rcases mem_insert.mp um with e|a <;> rcases mem_insert.mp vm with e'|b
    · rw [e,e']; exact G.loopless.irrefl _
    · rw [e]; exact fun h => (mem_sdiff.mp b).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,(mem_sdiff.mp b).1⟩)
    · rw [e']; exact fun h => (mem_sdiff.mp a).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,(mem_sdiff.mp a).1⟩)
    · exact ia _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1
  have row (y) (ym : y∈Y) : N y=insert z (A\I) := by
    have n := env y (mem_of_mem_erase ym)
    obtain ⟨w,wy,wa⟩ := not_subset.mp (show ¬N y⊆A from fun h => ne_of_mem_erase ym (unique y (equal_of_neighbor_subset G sat h)))
    have wz := mem_singleton.mp (ez ▸ ((mem_union.mp (n wy)).resolve_left wa))
    have zy : z∈N y := wz ▸ wy
    apply complete_to_independent G sat cut
    · exact fun m => cut y m z (mem_insert_self _ _) ((G.mem_neighborFinset _ _).mp zy)
    · intro v vm
      rcases mem_union.mp (n vm) with va|ve
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨va,fun vi => neighbor_independent G sat.prop y z v zy vm
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp vi).1)⟩)
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (ez ▸ ve)))
  have iz : z∉A\I := fun m => za (mem_sdiff.mp m).1
  have inc : I⊆A := inter_subset_right
  have degY (y) (ym : y∈Y) : G.degree y=1+(8-I.card) := by
    rw [←size,row y ym,card_insert_of_notMem iz,card_sdiff_of_subset inc,ac]; omega
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<Y.card by omega)
  have d := degY y ym
  have bound := (card_le_card ip).trans_eq four
  have casesI : I.card=1 ∨ I.card=2 := by have := floor y; have := cap y; omega
  have outside (v) (vf : v∈F) : v∉A := fun va => ia q qx v va ((G.mem_neighborFinset _ _).mp (mem_inter.mp vf).1)
  have zp : z∉P := fun h => za (sub h)
  have zy : z∉Y := fun m => zb (mem_union_left _ (mem_inter.mp (mem_of_mem_erase m)).1)
  have py : Disjoint P Y := Finset.disjoint_left.mpr fun v vp vy => outside v (mem_of_mem_erase vy) (sub vp)
  have onlyOne : I.card=1 := by
    rcases casesI with one|two
    · exact one
    · have y7 (v) (vm : v∈Y) : G.degree v=7 := by rw [degY v vm,two]
      have dz : G.degree z=8 := by
        by_contra no
        have seven : G.degree z=7 := by have := floor z; have := cap z; omega
        have b := six_low G order mass cap (insert z (P∪Y)) (fun v m => (mem_insert.mp m).elim
          (fun e => e ▸ seven) (fun h => (mem_union.mp h).elim (low v) (y7 v)))
        rw [card_insert_of_notMem (fun m => (mem_union.mp m).elim zp zy),card_union_of_disjoint py,four,yc] at b
        omega
      have many : Y⊆univ.filter fun v => G.neighborFinset v=insert z (A\I) := fun v vm => mem_filter.mpr ⟨mem_univ _,row v vm⟩
      exact False.elim (bad (Singleton85.high_double_attachment_cut_85 G sat.prop order mass cap floor dx dz zx.symm za I
        (inter_comm _ _) two (fun v vm => low v (ip vm)) (yc ▸ card_le_card many)))
  obtain ⟨p,one⟩ := card_eq_one.mp onlyOne
  have pm : p∈I := one.symm ▸ mem_singleton_self _
  have zp' := (mem_inter.mp pm).1
  have zu (v) (eq : N v=N z) : v=z := by
    have pv : p∈N v := eq.symm ▸ zp'
    have va : v∉A := fun vm => ia v vm p (mem_inter.mp pm).2 ((G.mem_neighborFinset _ _).mp pv)
    have vb : v∉B := fun h => (mem_union.mp h).elim
      (fun vq => zb (mem_union_left _ (sym (eq ▸ sym vq)))) (fun vr => zb (mem_union_right _ (sym (eq ▸ sym vr))))
    exact mem_singleton.mp (ez ▸ (show v∈E from mem_sdiff.mpr ⟨mem_compl.mpr va,vb⟩))
  have z7 : G.degree z=7 := by
    by_contra no
    have dz : G.degree z=8 := by have := floor z; have := cap z; omega
    let L := (N z).filter fun v => G.degree v=7
    have l4 : 4≤L.card := PairHigh85.singleton_four_seven_85 G sat order mass cap floor z dz zu bad
    have b := six_low G order mass cap (P∪L) (fun v m => (mem_union.mp m).elim (low v) (fun h => (mem_filter.mp h).2))
    have meet : P∩L⊆I := fun v m => mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp m).2).1,sub (mem_inter.mp m).1⟩
    have := card_le_card meet
    have := card_union_add_card_inter P L
    omega
  refine ⟨z,p,za,zx,zb,ez,z7,ip pm,one,?_⟩
  intro f fm
  have h := row f fm
  rwa [one,sdiff_singleton_eq_erase] at h

#print axioms three_overlap_exchange_85

/-- The three common neighbours of the two high neighbour types in the four-low case give a cut. -/
theorem three_overlap_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (sub : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (q r : V) (qx : q∈G.neighborFinset x) (rx : r∈G.neighborFinset x) (dq : G.degree q=8) (dr : G.degree r=8)
    (diff : G.neighborFinset q≠G.neighborFinset r)
    (rows : ∀ v∈G.neighborFinset x\P,G.neighborFinset v=G.neighborFinset q ∨ G.neighborFinset v=G.neighborFinset r)
    (three : (G.neighborFinset q∩G.neighborFinset r).card=3)
    : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let F := N q∩N r
  obtain ⟨z,p,za,zx,zb,ext,z7,pm,common,exchange⟩ :=
    three_overlap_exchange_85 G sat order mass cap floor bad x dx unique P sub four low q r qx rx dq dr diff rows three
  change ∀ v∈A\P,N v=N q ∨ N v=N r at rows
  change Aᶜ\(N q∪N r)={z} at ext
  change N z∩A={p} at common; change ∀ f∈F.erase x,N f=insert z (A.erase p) at exchange
  change F.card=3 at three
  let J := P.erase p
  let M : Finset V := {p,z}
  let K := F∪J
  let W := Kᶜ
  let C := W\M
  have sym {v u} (h : u∈N v) : v∈N u := symm_mem G h
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have xm : x∈F := mem_inter.mpr ⟨sym qx,sym rx⟩
  have zf : z∉F := fun m => zb (mem_union_left _ (mem_inter.mp m).1)
  have jc : J.card=3 := by change (P.erase p).card=3; rw [card_erase_of_mem pm,four]
  have yc : (F.erase x).card=2 := by rw [card_erase_of_mem xm,three]
  have ja : J⊆A := fun v m => sub (mem_of_mem_erase m)
  have ia : Independent G A := fun u um v vm => neighbor_independent G sat.prop x u v um vm
  have if' : Independent G F := fun u um v vm => neighbor_independent G sat.prop q u v (mem_inter.mp um).1 (mem_inter.mp vm).1
  have outside (f) (fm : f∈F) : f∉A := fun fa => ia q qx f fa ((G.mem_neighborFinset _ _).mp (mem_inter.mp fm).1)
  have fj : Disjoint F J := Finset.disjoint_left.mpr fun u uf uj => outside u uf (ja uj)
  have jf (f) (fm : f∈F) : J⊆N f := by
    by_cases e : f=x
    · exact e ▸ ja
    · intro u um
      rw [exchange f (mem_erase.mpr ⟨e,fm⟩)]
      exact mem_insert_of_mem (mem_erase.mpr ⟨ne_of_mem_erase um,ja um⟩)
  have f8 (f) (fm : f∈F) : G.degree f=8 := by
    by_cases e : f=x
    · exact e ▸ dx
    · rw [←G.card_neighborFinset_eq_degree]
      change (N f).card=8
      rw [exchange f (mem_erase.mpr ⟨e,fm⟩),card_insert_of_notMem (fun h => za (mem_of_mem_erase h)),card_erase_of_mem (sub pm),ac]
  have pz : p≠z := fun e => za (e ▸ sub pm)
  have mW : M⊆W := by
    intro v vm; apply mem_compl.mpr
    rcases mem_insert.mp vm with e|e
    · rw [e]; exact fun h => (mem_union.mp h).elim (fun f => outside p f (sub pm)) (fun j => ne_of_mem_erase j rfl)
    · rw [mem_singleton.mp e]; exact fun h => (mem_union.mp h).elim zf (fun j => za (ja j))
  have cw : C∪M=W := sdiff_union_of_subset mW
  have cs : Disjoint C M := sdiff_disjoint
  have coutside (v) (vm : v∈C) (va : v∉A) : v∈N q ∨ v∈N r := by
    by_contra! no
    have m : v∈Aᶜ\(N q∪N r) := mem_sdiff.mpr ⟨mem_compl.mpr va,fun h => (mem_union.mp h).elim no.1 no.2⟩
    have e := mem_singleton.mp (ext ▸ m)
    exact (mem_sdiff.mp vm).2 (mem_insert_of_mem (mem_singleton.mpr e))
  have notBoth (v) (vm : v∈C) (qv : v∈N q) (rv : v∈N r) : False :=
    mem_compl.mp (mem_sdiff.mp vm).1 (mem_union_left _ (show v∈F from mem_inter.mpr ⟨qv,rv⟩))
  have cq (v) (vm : v∈C) (va : v∈A) : N v=N q ∨ N v=N r := by
    apply rows v (mem_sdiff.mpr ⟨va,?_⟩)
    intro vp
    by_cases e : v=p
    · exact (mem_sdiff.mp vm).2 (mem_insert.mpr (Or.inl e))
    · exact mem_compl.mp (mem_sdiff.mp vm).1 (mem_union_right _ (show v∈J from mem_erase.mpr ⟨e,vp⟩))
  let c (v : V) := decide (if v∈A then N v=N r else v∈N q)
  have mixed (a) (am : a∈C) (aa : a∈A) (v) (vm : v∈C) (va : v∉A) (e : G.Adj a v) : c a≠c v := by
    have m : v∈N a := (G.mem_neighborFinset _ _).mpr e
    rcases cq a am aa with eq|eq
    · have nq : v∈N q := eq ▸ m
      have ar : N a≠N r := fun h => diff (eq.symm.trans h)
      simp [c,aa,va,ar,nq]
    · have nr : v∈N r := eq ▸ m
      have nq : v∉N q := fun h => notBoth v vm h nr
      simp [c,aa,va,eq,nq]
  have clean : lossOn G C c=0 := by
    apply sum_eq_zero; intro u um; apply sum_eq_zero; intro v vm
    simp only [mono,ite_eq_right_iff,Nat.one_ne_zero,imp_false]
    rintro ⟨e,eq⟩
    by_cases ua : u∈A <;> by_cases va : v∈A
    · exact ia u ua v va e
    · exact mixed u um ua v vm va e eq
    · exact mixed v vm va u um ua e.symm eq.symm
    · have colors : (u∈N q)=(v∈N q) := by simpa [c,ua,va] using eq
      by_cases uq : u∈N q
      · exact neighbor_independent G sat.prop q u v uq (colors ▸ uq) e
      · exact neighbor_independent G sat.prop r u v ((coutside u um ua).resolve_left uq)
          ((coutside v vm va).resolve_left (fun m => uq (colors.symm ▸ m))) e
  have deg (v) : (mask G W v).card+(mask G K v).card=G.degree v := by
    have h := mask_add G v W K (show Disjoint W K from disjoint_compl_left)
    rw [show W∪K=univ by change Kᶜ∪K=univ; rw [union_comm,union_compl],show (mask G univ v).card=G.degree v by simp [mask]] at h
    exact h.symm
  have kF (f) (fm : f∈F) : mask G K f=J := by
    apply Subset.antisymm
    · intro u um
      exact (mem_union.mp (mem_inter.mp um).2).resolve_left (fun uf => if' f fm u uf ((G.mem_neighborFinset _ _).mp (mem_inter.mp um).1))
    · exact fun u um => mem_inter.mpr ⟨jf f fm um,mem_union_right _ um⟩
  have kJ (u) (um : u∈J) : mask G K u=F := by
    apply Subset.antisymm
    · intro v vm; exact (mem_union.mp (mem_inter.mp vm).2).resolve_right (fun vj => ia u (ja um) v (ja vj) ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1))
    · exact fun v vf => mem_inter.mpr ⟨sym (jf v vf um),mem_union_left _ vf⟩
  have wk : (∑ v∈K,(mask G W v).card)=27 := by
    have onF (f) (fm : f∈F) : (mask G W f).card=5 := by have h := deg f; rw [kF f fm,jc,f8 f fm] at h; omega
    have onJ (u) (um : u∈J) : (mask G W u).card=4 := by have h := deg u; rw [kJ u um,three,low u (mem_of_mem_erase um)] at h; omega
    change (∑ v∈F∪J,_)=27
    rw [sum_union fj,sum_congr rfl onF,sum_congr rfl onJ,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,three,jc]
  have kp : mask G K p={x} := by
    apply Subset.antisymm
    · intro v vm
      have vf := (mem_union.mp (mem_inter.mp vm).2).resolve_right (fun j => ia p (sub pm) v (ja j) ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1))
      by_contra no
      have pv : p∈N v := sym (mem_inter.mp vm).1
      rw [exchange v (mem_erase.mpr ⟨fun e => no (mem_singleton.mpr e),vf⟩)] at pv
      exact (mem_insert.mp pv).elim pz (fun m => ne_of_mem_erase m rfl)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨sym (sub pm),mem_union_left _ xm⟩)
  have kz : mask G K z=F.erase x := by
    apply Subset.antisymm
    · intro v vm
      have vf := (mem_union.mp (mem_inter.mp vm).2).resolve_right (fun j => ne_of_mem_erase j
        (mem_singleton.mp (common ▸ (show v∈N z∩A from mem_inter.mpr ⟨(mem_inter.mp vm).1,ja j⟩))))
      exact mem_erase.mpr ⟨fun e => za (sym (e ▸ (mem_inter.mp vm).1)),vf⟩
    · intro v vm
      have zv : z∈N v := (exchange v vm).symm ▸ mem_insert_self _ _
      exact mem_inter.mpr ⟨sym zv,mem_union_left _ (mem_of_mem_erase vm)⟩
  have pn : p∈N z := (mem_inter.mp (common.symm ▸ mem_singleton_self p)).1
  have mp : mask G M p={z} := by ext v; simp [mask,M,mem_singleton,show G.Adj p z from ((G.mem_neighborFinset _ _).mp pn).symm]
  have mz : mask G M z={p} := by ext v; simp [mask,M,mem_singleton,show G.Adj z p from (G.mem_neighborFinset _ _).mp pn]
  have small : (∑ v∈M,(mask G C v).card)=9 := by
    have part (v) := mask_add G v C M cs
    have hp := part p; have hz := part z
    rw [cw,mp,card_singleton] at hp; rw [cw,mz,card_singleton] at hz
    have dp := deg p; have dz := deg z
    rw [kp,card_singleton,low p pm] at dp; rw [kz,yc,z7] at dz
    change (∑ v∈{p,z},_)=9; rw [sum_pair pz]; omega
  have pmix : ∀ u∈M,∀ v∈M,G.Adj u v → decide (u=p)≠decide (v=p) := by
    intro u um v vm e
    have hu : u=p ∨ u=z := (mem_insert.mp um).imp_right mem_singleton.mp
    have hv : v=p ∨ v=z := (mem_insert.mp vm).imp_right mem_singleton.mp
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all <;> grind
  obtain ⟨c1,b1⟩ := append_block G C M cs c (fun v => decide (v=p)) pmix
  rw [cw,small,clean] at b1
  have kmix : ∀ u∈K,∀ v∈K,G.Adj u v → decide (u∈F)≠decide (v∈F) := by
    intro u um v vm e eq
    by_cases uf : u∈F
    · have vf : v∈F := by simpa [uf] using eq
      exact if' u uf v vf e
    · have vf : v∉F := by simpa [uf] using eq
      exact ia u (ja ((mem_union.mp um).resolve_left uf)) v (ja ((mem_union.mp vm).resolve_left vf)) e
  obtain ⟨c2,b2⟩ := append_block G W K disjoint_compl_left c1 (fun v => decide (v∈F)) kmix
  rw [show W∪K=univ by change Kᶜ∪K=univ; rw [union_comm,union_compl],wk] at b2
  exact bad ⟨c2,by omega⟩

#print axioms three_overlap_cut_85

/-- Four low neighbours force two twin pairs of high neighbours whose
representative rows have four to seven common neighbours. -/
theorem four_low_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (sub : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (full : ∀ v∈G.neighborFinset x\P,G.degree v=8) :
    let A := G.neighborFinset x
    let Q := A\P
    ∃ q∈Q,∃ r∈Q,G.neighborFinset q≠G.neighborFinset r ∧
      (∀ v∈Q,G.neighborFinset v=G.neighborFinset q ∨ G.neighborFinset v=G.neighborFinset r) ∧
      (Q.filter fun v => G.neighborFinset v=G.neighborFinset q).card=2 ∧
      (Q.filter fun v => G.neighborFinset v=G.neighborFinset r).card=2 ∧
      4≤(G.neighborFinset q∩G.neighborFinset r).card ∧ (G.neighborFinset q∩G.neighborFinset r).card≤7 ∧
      (Aᶜ\(G.neighborFinset q∪G.neighborFinset r)).card+2=(G.neighborFinset q∩G.neighborFinset r).card := by
  classical
  intro A Q
  let H := A.filter fun v => G.degree v=8
  let D (v : V) := univ.filter fun w => G.neighborFinset w=G.neighborFinset v
  have eq : H=Q := by
    ext v
    constructor
    · intro m; exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,fun vp => by have := low v vp; have := (mem_filter.mp m).2; omega⟩
    · intro m; exact mem_filter.mpr ⟨(mem_sdiff.mp m).1,full v m⟩
  have qc : Q.card=4 := by change (A\P).card=4; rw [card_sdiff_of_subset sub,show A.card=8 from (G.card_neighborFinset_eq_degree _).trans dx,four]
  have profile := singleton_high_classes_85 G sat order mass cap floor bad x dx unique
  change (∃ q∈H,H=D q ∧ (H.card=2 ∨ H.card=3)) ∨
    (∃ q∈H,∃ r∈H,G.neighborFinset q≠G.neighborFinset r ∧ (D q).card=2 ∧ (D r).card=2 ∧ Disjoint (D q) (D r) ∧ D q∪D r=H) at profile
  rw [eq] at profile
  rcases profile with ⟨_,_,_,small⟩|⟨q,qm,r,rm,diff,dc,rc,_,cover⟩
  · omega
  have trace (v) (vm : v∈Q) : G.neighborFinset v=G.neighborFinset q ∨ G.neighborFinset v=G.neighborFinset r := by
    have member : v∈D q∪D r := cover.symm ▸ vm
    rcases mem_union.mp member with m|m
    · exact Or.inl (mem_filter.mp m).2
    · exact Or.inr (mem_filter.mp m).2
  have cardRow (a) (inc : D a⊆Q) : (Q.filter fun v => G.neighborFinset v=G.neighborFinset a)=D a := by
    apply Subset.antisymm
    · exact fun v vm => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp vm).2⟩
    · exact fun v vm => mem_filter.mpr ⟨inc vm,(mem_filter.mp vm).2⟩
  obtain ⟨lb,ub,card,_⟩ := two_pair_intersection_85 G sat order x dx unique q r
    (mem_sdiff.mp qm).1 (mem_sdiff.mp rm).1 (full q qm) (full r rm) diff
  have large : 4≤(G.neighborFinset q∩G.neighborFinset r).card := by
    by_contra! no
    exact bad (three_overlap_cut_85 G sat order mass cap floor x dx unique P sub four low q r (mem_sdiff.mp qm).1
      (mem_sdiff.mp rm).1 (full q qm) (full r rm) diff trace (by omega))
  exact ⟨q,qm,r,rm,diff,trace,(congrArg Finset.card (cardRow q (cover ▸ subset_union_left))).trans dc,
    (congrArg Finset.card (cardRow r (cover ▸ subset_union_right))).trans rc,large,ub,card⟩

#print axioms four_low_frontier_85
end Erdos23AdjacentNine.RowBound85
