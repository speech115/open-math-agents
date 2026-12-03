import LargeRows85

/-! Cuts obtained by separating the unique full rows from the repeated ones. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwinRest85
open private mask mask_add mask_disjoint neighbor_independent Independent volume_union independent_zero
  mono loss_on_union internal_sum FiveHighParts.induced_volume from AdjacentNine
open private ind_union from FiveAvoid85
open private append_block from RowBound85
open private even_loss from Singleton85
open private six_sevens from LargeRows85
open private fiberSum from Deficit85
open private symm_mem from FivePair85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Degree-square counting finds an edge with large total degree inside a set. -/
theorem large_degree_sum_edge (T : Finset V) (k : ℕ)
    (dense : T.card*k<2*∑ z∈T,(G.neighborFinset z∩T).card) :
    ∃ x∈T,∃ y∈T,G.Adj x y ∧ k<(G.neighborFinset x∩T).card+(G.neighborFinset y∩T).card := by
  classical
  let N := mask G T
  let d (v : V) := (N v).card
  let vol := ∑ v∈T,d v
  change T.card*k<2*vol at dense
  by_contra! none
  have filt (x) : N x=T.filter (G.Adj x) := by ext; simp [N,mask,and_comm]
  have exchange : (∑ x∈T, ∑ y∈N x,d y)=∑ x∈T,d x*d x := by
    simp only [filt,sum_filter]; rw [sum_comm]
    apply sum_congr rfl; intro y _
    simp_rw [G.adj_comm _ y]; rw [←sum_filter,←filt,sum_const,Nat.nsmul_eq_mul]
  have upper (x) (xm : x∈T) : d x*d x+(∑ y∈N x,d y)≤d x*k := by
    have bound := sum_le_sum (s:=N x) (fun y ym => none x xm y (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
    change (∑ y∈N x,(d x+d y))≤∑ _∈N x,k at bound
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using bound
  have h := sum_le_sum upper
  rw [sum_add_distrib,exchange,←sum_mul] at h
  let sq := ∑ x∈T,d x*d x
  change sq+sq≤vol*k at h
  by_cases zero : k=0
  · have one (n : ℕ) : n≤n*n := by cases n <;> nlinarith
    have pos := sum_le_sum (s:=T) (fun t _ => one (d t))
    change vol≤sq at pos; rw [zero,mul_zero] at h; omega
  · have point (a : ℕ) : 4*k*a≤4*(a*a)+k*k := by
      zify; nlinarith [sq_nonneg ((2:ℤ)*a-k)]
    have tang := sum_le_sum (s:=T) (fun t _ => point (d t))
    rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,Nat.nsmul_eq_mul] at tang
    change 4*k*vol≤4*sq+T.card*(k*k) at tang
    have strict := Nat.mul_lt_mul_of_pos_right dense (Nat.pos_of_ne_zero zero)
    nlinarith

#print axioms large_degree_sum_edge

omit [Fintype V] in
private theorem colour_parts (T X Y : Finset V) (cover : X∪Y=T)
    (ix : Independent G X) (iy : Independent G Y) :
    ∃ c : V → Bool,∀ v∈T,∀ w∈T,G.Adj v w → c v≠c w := by
  classical
  refine ⟨fun v => decide (v∈X),?_⟩
  intro v vm w wm e
  by_cases vX : v∈X
  · have wX : w∉X := fun h => ix v vX w h e
    simp [vX,wX]
  · have vY := (mem_union.mp (cover.symm ▸ vm)).resolve_left vX
    have wX := (mem_union.mp (cover.symm ▸ wm)).resolve_right (fun h => iy v vY w h e)
    simp [vX,wX]

/-- At density above the indicated threshold an edge dominates the whole
    induced graph if each vertex has another representative of its row. -/
theorem repeated_dominating_edge (tri : G.CliqueFree 3) (T : Finset V)
    (twins : ∀ w∈T,∃ z∈T,z≠w ∧ G.neighborFinset z=G.neighborFinset w)
    (dense : T.card*(T.card-2)<2*∑ v∈T,(G.neighborFinset v∩T).card) :
    ∃ x∈T,∃ y∈T,G.Adj x y ∧ (G.neighborFinset x∩T)∪(G.neighborFinset y∩T)=T := by
  classical
  obtain ⟨x,xm,y,ym,xy,high⟩ := large_degree_sum_edge G T (T.card-2) dense
  let B := mask G T x∪mask G T y
  have sub : B⊆T := union_subset inter_subset_right inter_subset_right
  have cardB : B.card=(mask G T x).card+(mask G T y).card := card_union_of_disjoint (mask_disjoint G tri T xy)
  change T.card-2<(mask G T x).card+(mask G T y).card at high
  refine ⟨x,xm,y,ym,xy,Subset.antisymm sub ?_⟩
  intro w wm
  by_contra no
  obtain ⟨z,zm,ne,eq⟩ := twins w wm
  have iffRow (v) : z∈mask G T v → w∈mask G T v := fun h => mem_inter.mpr ⟨symm_mem G
    (eq ▸ (symm_mem G (mem_inter.mp h).1) : v∈G.neighborFinset w),wm⟩
  have zn : z∉B := fun m => no ((mem_union.mp m).elim (fun h => mem_union_left _ (iffRow x h))
    (fun h => mem_union_right _ (iffRow y h)))
  have both : ({z,w}:Finset V)⊆T\B := insert_subset (mem_sdiff.mpr ⟨zm,zn⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨wm,no⟩))
  have n := card_le_card both
  rw [card_pair ne,card_sdiff_of_subset sub] at n; omega

#print axioms repeated_dominating_edge

/-- Exact degree accounting for independent full roots U and the six low
    vertices L. Internal volume counts each undirected edge twice. -/
theorem residual_account_85 (mass : G.edgeFinset.card=85) (U L : Finset V) (lc : L.card=6)
    (full : ∀ u∈U,G.degree u=8) (low : ∀ l∈L,G.degree l=7) (iu : ∀ a∈U,∀ b∈U,¬G.Adj a b) :
    let D := L∪U
    let R := Dᶜ
    let e := ∑ u∈U,(G.neighborFinset u∩L).card
    let t := ∑ l∈L,(G.neighborFinset l∩L).card
    (∑ v∈R,(G.neighborFinset v∩R).card)+16*U.card=86+t+2*e ∧
      (∑ v∈R,(G.neighborFinset v∩D).card)+t+2*e=42+8*U.card := by
  classical
  intro D R e t
  let vol (T : Finset V) := ∑ v∈T,(mask G T v).card
  have lu : Disjoint L U := Finset.disjoint_left.mpr fun v l u => by have := low v l; have := full v u; omega
  have vd := volume_union G L U lu
  rw [independent_zero G U iu] at vd
  change vol D=vol L+0+2*(∑ u∈U,(mask G L u).card) at vd
  have allv : D∪R=univ := union_compl _
  have sep : Disjoint D R := disjoint_compl_right
  have tot := volume_union G D R sep
  rw [allv] at tot
  have each (t) : (mask G univ t).card=G.degree t := by simp [mask]
  rw [sum_congr rfl (fun t _ => each t),G.sum_degrees_eq_twice_card_edges,mass] at tot
  change 2*85=vol D+vol R+2*(∑ t∈R,(mask G D t).card) at tot
  have cross := internal_sum G R D
  have wd : (∑ a∈D,G.degree a)=42+8*U.card := by
    change (∑ a∈L∪U,G.degree a)=42+8*U.card
    rw [sum_union lu,sum_congr (s₁:=L) rfl low,sum_congr (s₁:=U) rfl full,sum_const,sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,lc]; omega
  have split (t) : G.degree t=(mask G D t).card+(mask G R t).card := by
    have h := mask_add G t D R sep
    rwa [allv,each] at h
  have count := sum_congr (s₁:=D) rfl (fun t _ => split t)
  rw [sum_add_distrib,wd] at count
  change 42+8*U.card=vol D+∑ t∈D,(mask G R t).card at count
  change vol R+16*U.card=86+vol L+2*(∑ u∈U,(mask G L u).card) ∧
    (∑ v∈R,(mask G D v).card)+vol L+2*(∑ u∈U,(mask G L u).card)=42+8*U.card
  constructor <;> omega

#print axioms residual_account_85

private theorem root_block_cut (U L : Finset V) (lu : Disjoint L U) (iu : Independent G U)
    (d : V → Bool) (proper : ∀ v∈(L∪U)ᶜ,∀ w∈(L∪U)ᶜ,G.Adj v w → d v≠d w) :
    ∃ c : V → Bool,lossOn G univ c+2*(∑ u∈U,(mask G L u).card)≤∑ t∈L∪U,G.degree t := by
  classical
  let D := L∪U
  let R := Dᶜ
  let vol (T : Finset V) := ∑ t∈T,(mask G T t).card
  have allv : D∪R=univ := union_compl _
  have sep : Disjoint D R := disjoint_compl_right
  have volD := volume_union G L U lu
  rw [independent_zero G U iu] at volD
  change vol D=vol L+0+2*(∑ t∈U,(mask G L t).card) at volD
  have row (t) : G.degree t=(mask G D t).card+(mask G R t).card := by
    have h := mask_add G t D R sep
    rwa [allv,show (mask G univ t).card=G.degree t by simp [mask]] at h
  have count := sum_congr (s₁:=D) rfl (fun t _ => row t)
  rw [sum_add_distrib] at count
  change (∑ t∈D,G.degree t)=vol D+∑ t∈D,(mask G R t).card at count
  have cross := internal_sum G R D
  let c (v : V) := decide (v∈U)
  have lossD : lossOn G D c=vol L := by
    change lossOn G (L∪U) c=vol L
    rw [loss_on_union G L U lu c]
    have ll : lossOn G L c=vol L := by
      apply sum_congr rfl; intro v vm
      have vout : v∉U := Finset.disjoint_left.mp lu vm
      rw [show mask G L v=L.filter (G.Adj v) by ext; simp [mask,and_comm],card_filter]
      apply sum_congr rfl; intro w wm
      simp [mono,c,vout,Finset.disjoint_left.mp lu wm]
    have uu : lossOn G U c=0 := sum_eq_zero (fun v vm => sum_eq_zero (fun w wm => by simp [mono,iu v vm w wm]))
    have off : (∑ v∈U,∑ w∈L,mono G c v w)=0 := sum_eq_zero (fun v vm => sum_eq_zero (fun w wm => by
      simp [mono,c,vm,Finset.disjoint_left.mp lu wm]))
    rw [ll,uu,off]; omega
  obtain ⟨k,lim⟩ := append_block G D R sep c d proper
  rw [allv,lossD] at lim
  exact ⟨k,by change lossOn G univ k+2*(∑ u∈U,(mask G L u).card)≤∑ t∈D,G.degree t; omega⟩

/-- Orient a proper colouring of the residual set against the roots and low
    vertices. Internal edges of L cancel out of the bound. -/
theorem residual_bipartite_cut_85 (U L : Finset V) (lc : L.card=6)
    (full : ∀ u∈U,G.degree u=8) (low : ∀ l∈L,G.degree l=7) (iu : ∀ a∈U,∀ b∈U,¬G.Adj a b)
    (d : V → Bool) (proper : ∀ v∈(L∪U)ᶜ,∀ w∈(L∪U)ᶜ,G.Adj v w → d v≠d w) :
    ∃ c : V → Bool,lossOn G univ c+2*(∑ u∈U,(G.neighborFinset u∩L).card)≤42+8*U.card := by
  classical
  have lu : Disjoint L U := Finset.disjoint_left.mpr fun v l u => by have := low v l; have := full v u; omega
  obtain ⟨k,lim⟩ := root_block_cut G U L lu iu d proper
  rw [sum_union lu,sum_congr (s₁:=L) rfl low,sum_congr (s₁:=U) rfl full,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,lc] at lim
  exact ⟨k,by change lossOn G univ k+2*(∑ u∈U,(mask G L u).card)≤_; omega⟩

#print axioms residual_bipartite_cut_85

/-- In a triangle-free thirteen-vertex set with repeated rows, thirty-five
    edges suffice for bipartiteness. Two vertices missed by a heavy edge
    are twins, and mixed attachments would leave too many cross edges absent. -/
theorem dense_thirteen_repeated_bipartite (tri : G.CliqueFree 3) (T : Finset V) (tc : T.card=13)
    (twins : ∀ w∈T,∃ z∈T,z≠w ∧ G.neighborFinset z=G.neighborFinset w)
    (dense : 70≤∑ v∈T,(G.neighborFinset v∩T).card) :
    ∃ c : V → Bool,∀ v∈T,∀ w∈T,G.Adj v w → c v≠c w := by
  classical
  obtain ⟨x,xm,y,ym,xy,high⟩ := large_degree_sum_edge G T 10 (by rw [tc]; omega)
  let N (v : V) := G.neighborFinset v
  let X := mask G T x
  let Y := mask G T y
  let S := X∪Y
  let Z := T\S
  have sym {a b : V} (m : a∈N b) : b∈N a := symm_mem G m
  have dis : Disjoint X Y := mask_disjoint G tri T xy
  have inc : S⊆T := union_subset inter_subset_right inter_subset_right
  have cov : S∪Z=T := union_sdiff_of_subset inc
  have sz : Disjoint S Z := disjoint_sdiff
  have sc : S.card=X.card+Y.card := card_union_of_disjoint dis
  have zc : Z.card≤2 := by change (T\S).card≤2; rw [card_sdiff_of_subset inc,tc]; change 10<X.card+Y.card at high; omega
  have ix : Independent G X := fun a m b n => neighbor_independent G tri x a b (mem_inter.mp m).1 (mem_inter.mp n).1
  have iy : Independent G Y := fun a m b n => neighbor_independent G tri y a b (mem_inter.mp m).1 (mem_inter.mp n).1
  by_cases empty : Z=∅
  · rw [empty,union_empty] at cov; exact colour_parts G T X Y cov ix iy
  obtain ⟨a,am⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨b,bt,ne,eq⟩ := twins a (mem_sdiff.mp am).1
  change N b=N a at eq
  have into {v} (m : b∈mask G T v) : a∈mask G T v := mem_inter.mpr
    ⟨sym (eq ▸ (sym (mem_inter.mp m).1) : v∈N a),(mem_sdiff.mp am).1⟩
  have bm : b∈Z := mem_sdiff.mpr ⟨bt,fun h => (mem_sdiff.mp am).2 ((mem_union.mp h).elim
    (fun m => mem_union_left _ (into m)) (fun m => mem_union_right _ (into m)))⟩
  have zp : Z={b,a} := (eq_of_subset_of_card_le (insert_subset bm (singleton_subset_iff.mpr am))
    (by rw [card_pair ne]; exact zc)).symm
  have rep (t) (tm : t∈Z) : N t=N a := by
    rcases mem_insert.mp (zp ▸ tm) with e|m
    · exact e ▸ eq
    · rw [mem_singleton.mp m]
  have iz : Independent G Z := fun t tm v vm e => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp
    (show v∈N v from ((rep t tm).trans (rep v vm).symm) ▸ ((G.mem_neighborFinset _ _).mpr e : v∈N t)))
  let A := mask G X a
  let B := mask G Y a
  have emptyMerge (C : Finset V) (ic : Independent G C) (miss : mask G C a=∅) : Independent G (C∪Z) := by
    apply ind_union G C Z ic iz
    intro v vm t tm e
    have h : v∈N a := rep t tm ▸ ((G.mem_neighborFinset _ _).mpr e.symm : v∈N t)
    exact Finset.notMem_empty v (miss ▸ (mem_inter.mpr ⟨h,vm⟩ : v∈mask G C a))
  by_cases ea : A=∅
  · exact colour_parts G T (X∪Z) Y (by rw [←cov]; change _=(X∪Y)∪Z; ac_rfl)
      (emptyMerge X ix ea) iy
  by_cases eb : B=∅
  · exact colour_parts G T X (Y∪Z) (by rw [←cov]; change _=(X∪Y)∪Z; ac_rfl)
      ix (emptyMerge Y iy eb)
  have two (v : V) (h : (mask G (mask G T v) a).Nonempty) : 2≤(mask G (mask G T v) a).card := by
    obtain ⟨p,pm⟩ := h
    obtain ⟨w,wt,wp,same⟩ := twins p (mem_inter.mp (mem_inter.mp pm).2).2
    change N w=N p at same
    have matchRow {t} (m : p∈N t) : w∈N t := sym (same.symm ▸ (sym m) : t∈N w)
    have wm : w∈mask G (mask G T v) a := mem_inter.mpr ⟨matchRow (mem_inter.mp pm).1,
      mem_inter.mpr ⟨matchRow (mem_inter.mp (mem_inter.mp pm).2).1,wt⟩⟩
    have h := card_le_card (insert_subset wm (singleton_subset_iff.mpr pm))
    rwa [card_pair wp] at h
  have a2 : 2≤A.card := two x (nonempty_iff_ne_empty.mpr ea)
  have b2 : 2≤B.card := two y (nonempty_iff_ne_empty.mpr eb)
  let cross := ∑ t∈Y,(mask G X t).card
  have ax : A⊆X := inter_subset_right
  have by' : B⊆Y := inter_subset_right
  have blocked (t) (tm : t∈B) : mask G X t⊆X\A := fun w wm => mem_sdiff.mpr ⟨(mem_inter.mp wm).2,
    fun wa => neighbor_independent G tri a t w (mem_inter.mp tm).1 (mem_inter.mp wa).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1)⟩
  have pay (t) (tm : t∈B) : (mask G X t).card+A.card≤X.card := by
    have h := card_le_card (blocked t tm); rw [card_sdiff_of_subset ax] at h; have := card_le_card ax; omega
  have p := sum_le_sum (s:=B) pay
  rw [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at p
  have q := sum_le_sum (s:=Y\B) (fun t _ => card_le_card (show mask G X t⊆X from inter_subset_right))
  rw [sum_const,Nat.nsmul_eq_mul] at q
  have split := sum_sdiff by' (f:=fun t => (mask G X t).card)
  have part := card_sdiff_add_card_eq_card by'
  have room : cross+B.card*A.card≤Y.card*X.card := by
    change _+_=cross at split
    rw [←part,add_mul]; omega
  have intS := volume_union G X Y dis
  rw [independent_zero G X ix,independent_zero G Y iy] at intS
  change (∑ t∈S,(mask G S t).card)=0+0+2*cross at intS
  have fromZ (t) (tm : t∈Z) : (mask G S t).card=A.card+B.card := by
    change (N t∩S).card=_; rw [rep t tm]; exact mask_add G a X Y dis
  have all := volume_union G S Z sz
  rw [cov,intS,independent_zero G Z iz,sum_congr rfl fromZ,sum_const,Nat.nsmul_eq_mul,zp,card_pair ne] at all
  have sz2 := congrArg Finset.card cov
  rw [card_union_of_disjoint sz,sc,zp,card_pair ne,tc] at sz2
  have area : Y.card*X.card≤30 := by
    generalize hx : X.card=i at sz2 ⊢
    generalize hy : Y.card=j at sz2 ⊢
    have hi : i≤11 := by omega
    interval_cases i <;> omega
  have penalty : 2*A.card+2*B.card≤4+B.card*A.card := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le a2
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le b2
    rw [hi,hj]; nlinarith [Nat.zero_le (i*j)]
  change 70≤∑ t∈T,(mask G T t).card at dense
  omega

#print axioms dense_thirteen_repeated_bipartite

/-- Four independent full roots with twenty low attachments give a cut
    losing at most seventeen edges when all remaining rows repeat. -/
theorem four_root_cut_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (U L : Finset V) (uc : U.card=4) (lc : L.card=6)
    (full : ∀ u∈U,G.degree u=8) (low : ∀ l∈L,G.degree l=7) (iu : ∀ a∈U,∀ b∈U,¬G.Adj a b)
    (twins : ∀ w∈(L∪U)ᶜ,∃ z∈(L∪U)ᶜ,z≠w ∧ G.neighborFinset z=G.neighborFinset w)
    (hits : 20≤∑ u∈U,(G.neighborFinset u∩L).card) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let R := (L∪U)ᶜ
  have sep : Disjoint L U := Finset.disjoint_left.mpr fun v l u => by have := low v l; have := full v u; omega
  have rc : R.card=12 := by change (L∪U)ᶜ.card=12; rw [card_compl,order,card_union_of_disjoint sep,lc,uc]
  have acct := (residual_account_85 G mass U L lc full low iu).1
  change (∑ v∈R,(G.neighborFinset v∩R).card)+16*U.card=_ at acct
  obtain ⟨a,_,b,_,_,cov⟩ := repeated_dominating_edge G tri R twins (by rw [rc]; omega)
  obtain ⟨d,proper⟩ := colour_parts G R _ _ cov
    (fun p pm q qm => neighbor_independent G tri a p q (mem_inter.mp pm).1 (mem_inter.mp qm).1)
    (fun p pm q qm => neighbor_independent G tri b p q (mem_inter.mp pm).1 (mem_inter.mp qm).1)
  obtain ⟨c,cut⟩ := residual_bipartite_cut_85 G U L lc full low iu d proper
  exact ⟨c,by omega⟩

#print axioms four_root_cut_85

/-- Three independent full roots with at least sixteen attachments to the
    six low vertices also give a cut when all residual rows repeat. -/
theorem three_root_extra_cut_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (U L : Finset V) (uc : U.card=3) (lc : L.card=6)
    (full : ∀ u∈U,G.degree u=8) (low : ∀ l∈L,G.degree l=7) (iu : ∀ a∈U,∀ b∈U,¬G.Adj a b)
    (twins : ∀ w∈(L∪U)ᶜ,∃ z∈(L∪U)ᶜ,z≠w ∧ G.neighborFinset z=G.neighborFinset w)
    (hits : 16≤∑ u∈U,(G.neighborFinset u∩L).card) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let R := (L∪U)ᶜ
  have sep : Disjoint L U := Finset.disjoint_left.mpr fun v l u => by have := low v l; have := full v u; omega
  have rc : R.card=13 := by change (L∪U)ᶜ.card=13; rw [card_compl,order,card_union_of_disjoint sep,lc,uc]
  have acct := (residual_account_85 G mass U L lc full low iu).1
  change (∑ v∈R,(G.neighborFinset v∩R).card)+16*U.card=_ at acct
  obtain ⟨d,proper⟩ := dense_thirteen_repeated_bipartite G tri R rc twins (by omega)
  obtain ⟨c,cut⟩ := residual_bipartite_cut_85 G U L lc full low iu d proper
  exact ⟨c,by omega⟩

#print axioms three_root_extra_cut_85

private theorem residual_twins (cap : ∀ v,G.degree v≤8) (floor : ∀ v,7≤G.degree v) :
    let L := univ.filter fun v => G.degree v=7
    let U := univ.filter fun a => G.degree a=8 ∧ ∀ v,G.neighborFinset v=G.neighborFinset a → v=a
    let R := (L∪U)ᶜ
    ∀ w∈R,∃ z∈R,z≠w ∧ G.neighborFinset z=G.neighborFinset w := by
  classical
  intro L U R w wm
  have low (l) (lm : l∈L) : G.degree l=7 := (mem_filter.mp lm).2
  have out := mem_compl.mp wm
  have no7 : G.degree w≠7 := fun h => out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have dw : G.degree w=8 := by have := floor w; have := cap w; omega
  have notUnique : ¬∀ v,G.neighborFinset v=G.neighborFinset w → v=w := fun h =>
    out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,dw,h⟩))
  push Not at notUnique
  obtain ⟨z,eq,ne⟩ := notUnique
  have dz : G.degree z=8 := (G.card_neighborFinset_eq_degree z).symm.trans ((congrArg Finset.card eq).trans
    ((G.card_neighborFinset_eq_degree w).trans dw))
  have zr : z∈R := mem_compl.mpr fun h => (mem_union.mp h).elim
    (fun zl => by have := low z zl; omega)
    (fun zu => ne ((mem_filter.mp zu).2.2 w eq.symm).symm)
  exact ⟨z,zr,ne,eq⟩

/-- The minimum-seven fourteen-row branch has at most three unique full
    vertices. If there are three, each sees a whole full triple and five low
    vertices, and the thirteen-vertex remainder has 34 plus the number of
    low-low edges. Any low-low edge makes this remainder bipartite. -/
theorem remaining_roots_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let L := univ.filter fun v => G.degree v=7
    let U := univ.filter fun a => G.degree a=8 ∧ ∀ v,G.neighborFinset v=G.neighborFinset a → v=a
    let R := (L∪U)ᶜ
    1≤U.card ∧ U.card≤3 ∧ (U.card=3 →
      (∀ x∈U,(G.neighborFinset x∩L).card=5 ∧
        ∃ q∈G.neighborFinset x,let Q := (G.neighborFinset x).filter fun v => G.degree v=8
                              Q=(univ.filter fun v => G.neighborFinset v=G.neighborFinset q) ∧ Q.card=3) ∧
      (G.induce (R : Set V)).edgeFinset.card=34+(G.induce (L : Set V)).edgeFinset.card ∧
      (0<(G.induce (L : Set V)).edgeFinset.card → ∃ c : V → Bool,∀ v∈R,∀ w∈R,G.Adj v w → c v≠c w)) := by
  classical
  intro L U R
  obtain ⟨lc,un,u4,_,classify⟩ := LargeRows85.singleton_frontier_85 G sat order mass cap floor types bad
  change L.card=6 at lc; change 1≤U.card at un; change U.card≤4 at u4
  have full (u) (um : u∈U) : G.degree u=8 := (mem_filter.mp um).2.1
  have low (l) (lm : l∈L) : G.degree l=7 := (mem_filter.mp lm).2
  have iu : Independent G U := fun a am b bm => (PairHigh85.singleton_low_overlap_85 G sat order mass cap floor a b
    (full a am) (full b bm) (mem_filter.mp am).2.2 (mem_filter.mp bm).2.2 bad).2
  have twins : ∀ w∈R,∃ z∈R,z≠w ∧ G.neighborFinset z=G.neighborFinset w := residual_twins G cap floor
  let e := ∑ u∈U,(G.neighborFinset u∩L).card
  have lb (x) (xm : x∈U) : 5≤(G.neighborFinset x∩L).card := by
    obtain ⟨_,_,_,h⟩ := classify x xm
    rcases h with h|h
    · exact (show (G.neighborFinset x∩L).card=5 from h.1).ge
    · have hx : (G.neighborFinset x∩L).card=6 := h.1
      omega
  have lower := sum_le_sum lb
  rw [sum_const,Nat.nsmul_eq_mul] at lower
  change U.card*5≤e at lower
  have u3 : U.card≤3 := by
    by_contra! no
    exact bad (four_root_cut_85 G sat.prop order mass U L (by omega) lc full low iu twins (show 20≤e by omega))
  refine ⟨un,u3,?_⟩
  intro three
  have hit : e=15 := by
    by_contra! no
    exact bad (three_root_extra_cut_85 G sat.prop order mass U L three lc full low iu twins (show 16≤e by omega))
  have eq5 (x) (xm : x∈U) : (G.neighborFinset x∩L).card=5 := by
    have rest := sum_le_sum (s:=U.erase x) (fun t m => lb t (mem_of_mem_erase m))
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem xm,three] at rest
    have all := sum_erase_add (s:=U) (fun t => (G.neighborFinset t∩L).card) xm
    change _+_=e at all; have := lb x xm; omega
  have acct := (residual_account_85 G mass U L lc full low iu).1
  have rv := FiveHighParts.induced_volume G R
  have lv := FiveHighParts.induced_volume G L
  change (∑ v∈R,(mask G R v).card)=2*(G.induce (R : Set V)).edgeFinset.card at rv
  change (∑ v∈L,(mask G L v).card)=2*(G.induce (L : Set V)).edgeFinset.card at lv
  change (∑ v∈R,(mask G R v).card)+16*U.card=86+(∑ v∈L,(mask G L v).card)+2*e at acct
  refine ⟨?_,by omega,?_⟩
  · intro x xm
    obtain ⟨q,qm,eq,h⟩ := classify x xm
    refine ⟨eq5 x xm,q,(mem_filter.mp qm).1,eq,?_⟩
    rcases h with h|h
    · exact h.2
    · have hx := eq5 x xm; have hk : (G.neighborFinset x∩L).card=6 := h.1; omega
  · intro pos
    have lu : Disjoint L U := Finset.disjoint_left.mpr fun v l u => by have := low v l; have := full v u; omega
    have rc : R.card=13 := by change (L∪U)ᶜ.card=13; rw [card_compl,order,card_union_of_disjoint lu,lc,three]
    exact dense_thirteen_repeated_bipartite G sat.prop R rc twins (by change 70≤∑ v∈R,(mask G R v).card; omega)

#print axioms remaining_roots_85

/-- With three unique full roots the other thirteen full vertices have
    exactly five distinct rows. The six low vertices have six distinct rows. -/
theorem three_root_types_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let N := fun v => G.neighborFinset v
    let L := univ.filter fun v => G.degree v=7
    let U := univ.filter fun a => G.degree a=8 ∧ ∀ v,N v=N a → v=a
    let R := (L∪U)ᶜ
    U.card=3 → (R.image N).card=5 ∧ (L.image N).card=6 ∧
      ((R.image N).filter fun Y => (R.filter fun v => N v=Y).card=3).card=3 := by
  classical
  intro N L U R three
  have lc : L.card=6 := six_sevens G order mass cap floor
  have lu : Disjoint L U := Finset.disjoint_left.mpr fun t lm um => by
    have l : G.degree t=7 := (mem_filter.mp lm).2
    have h : G.degree t=8 := (mem_filter.mp um).2.1; omega
  have rc : R.card=13 := by change (L∪U)ᶜ.card=13; rw [card_compl,order,card_union_of_disjoint lu,lc,three]
  have all := ((remaining_roots_85 G sat order mass cap floor types bad).2.2 three).1
  let H (x : V) := (N x).filter fun v => G.degree v=8
  let F (Y : Finset V) := R.filter fun v => N v=Y
  let J := R.image N
  let mult (Y : Finset V) := (F Y).card
  have twins : ∀ w∈R,∃ z∈R,z≠w ∧ N z=N w := residual_twins G cap floor
  have two (Y) (ym : Y∈J) : 2≤mult Y := by
    obtain ⟨w,wm,rfl⟩ := mem_image.mp ym
    obtain ⟨z,zm,ne,eq⟩ := twins w wm
    have both : ({z,w}:Finset V)⊆F (N w) := insert_subset (mem_filter.mpr ⟨zm,eq⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨wm,rfl⟩))
    have h := card_le_card both; rwa [card_pair ne] at h
  have total := fiberSum G R
  change (∑ Y∈J,mult Y)=R.card at total
  rw [rc] at total
  have family (x) (xm : x∈U) : ∃ q∈R,H x=F (N q) ∧ mult (N q)=3 := by
    obtain ⟨_,q,qm,hh,hc⟩ := all x xm
    change H x=(univ.filter fun v => N v=N q) at hh; change (H x).card=3 at hc
    have sub : H x⊆R := by
      intro t tm; have dt : G.degree t=8 := (mem_filter.mp tm).2
      apply mem_compl.mpr; intro out
      rcases mem_union.mp out with l|u
      · have h : G.degree t=7 := (mem_filter.mp l).2; omega
      · have eq : H x={t} := by
          have same : ∀ w∈H x,N w=N t := fun w m => (mem_filter.mp (hh ▸ m)).2.trans (mem_filter.mp (hh ▸ tm)).2.symm
          exact Subset.antisymm (fun w m => mem_singleton.mpr ((mem_filter.mp u).2.2 w (same w m))) (singleton_subset_iff.mpr tm)
        rw [eq,card_singleton] at hc; omega
    have qr : q∈R := sub (hh.symm ▸ mem_filter.mpr ⟨mem_univ _,rfl⟩)
    have eq : H x=F (N q) := Subset.antisymm
      (fun t m => mem_filter.mpr ⟨sub m,(mem_filter.mp (show t∈univ.filter (fun v => N v=N q) from hh ▸ m)).2⟩)
      (fun t m => hh.symm ▸ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)
    exact ⟨q,qr,eq,show (F (N q)).card=3 by rw [←eq]; exact hc⟩
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<U.card by omega)
  obtain ⟨q,qr,hq,mq⟩ := family x xm
  have qm : N q∈J := mem_image_of_mem _ qr
  have small : J.card≤5 := by
    by_contra! big
    have diffTwo (Y) (ym : Y∈J) (ne : Y≠N q) : mult Y=2 := by
      let M := (J.erase (N q)).erase Y
      have ye : Y∈J.erase (N q) := mem_erase.mpr ⟨ne,ym⟩
      have h := sum_le_sum (s:=M) (fun Z zm => two Z (mem_of_mem_erase (mem_of_mem_erase zm)))
      rw [sum_const,Nat.nsmul_eq_mul,show M.card=(J.card-1)-1 by
        change ((J.erase (N q)).erase Y).card=_; rw [card_erase_of_mem ye,card_erase_of_mem qm]] at h
      have eq1 := sum_erase_add J mult qm
      rw [total,mq] at eq1
      have eq2 := sum_erase_add (J.erase (N q)) mult ye
      change (∑ Z∈M,mult Z)+mult Y=_ at eq2
      have := two Y ym; omega
    have sameH (v) (vm : v∈U) : H v=F (N q) := by
      obtain ⟨b,bm,eq,mc⟩ := family v vm
      have same : N b=N q := by
        by_contra ne; have := diffTwo _ (mem_image_of_mem _ bm) ne; omega
      exact eq.trans (congrArg F same)
    have qh (u) (um : u∈U) : q∈H u := (sameH u um).symm ▸ mem_filter.mpr ⟨qr,rfl⟩
    have allU : U⊆N q := fun u um => symm_mem G (mem_filter.mp (qh u um)).1
    have noLow : Disjoint (N q) L := by
      apply Finset.disjoint_left.mpr
      intro l lq lm
      have row (u) (um : u∈U) : N u=(L.erase l)∪F (N q) := by
        have miss : l∉N u := fun m => neighbor_independent G sat.prop u q l (mem_filter.mp (qh u um)).1 m
          ((G.mem_neighborFinset _ _).mp lq)
        have eq : N u∩L=L.erase l := eq_of_subset_of_card_le (fun z zm =>
          mem_erase.mpr ⟨fun e => miss (e ▸ (mem_inter.mp zm).1),(mem_inter.mp zm).2⟩)
          (by rw [card_erase_of_mem lm,lc,show (N u∩L).card=5 from (all u um).1])
        rw [←eq,←sameH u um]
        apply Subset.antisymm _ (union_subset inter_subset_left (filter_subset _ _))
        intro v m; by_cases low : G.degree v=7
        · exact mem_union_left _ (mem_inter.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,low⟩⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨m,by have := cap v; have := floor v; omega⟩)
      obtain ⟨v,vm,ne⟩ := exists_mem_ne (s:=U) (by omega) x
      exact ne ((mem_filter.mp xm).2.2 v ((row v vm).trans (row x xm).symm))
    let W := N q\U
    have inc : W⊆R := fun v vm => mem_compl.mpr fun h => (mem_union.mp h).elim
      (Finset.disjoint_left.mp noLow (mem_sdiff.mp vm).1) (mem_sdiff.mp vm).2
    have wc : W.card=5 := by
      change (N q\U).card=5; rw [card_sdiff_of_subset allU,three,show (N q).card=8 from
        (G.card_neighborFinset_eq_degree _).trans (mem_filter.mp (qh x xm)).2]
    have count := fiberSum G W
    have pairs (Y) (ym : Y∈W.image N) : (W.filter fun t => N t=Y).card=2 := by
      obtain ⟨v,vm,rfl⟩ := mem_image.mp ym
      have vq := (mem_sdiff.mp vm).1
      have ne : N v≠N q := fun e => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp (show v∈N v from e.symm ▸ vq))
      have eq : (W.filter fun t => N t=N v)=F (N v) := by
        apply Subset.antisymm (filter_subset_filter _ inc)
        intro t tm; obtain ⟨tr,same⟩ := mem_filter.mp tm
        have tq : t∈N q := symm_mem G (show q∈N t from same.symm ▸ (symm_mem G vq : q∈N v))
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨tq,fun tu => mem_compl.mp tr (mem_union_right _ tu)⟩,same⟩
      rw [eq]; exact diffTwo _ (mem_image_of_mem _ (inc vm)) ne
    change (∑ Y∈W.image N,(W.filter fun t => N t=Y).card)=W.card at count
    rw [sum_congr rfl pairs,sum_const,Nat.nsmul_eq_mul,wc] at count; omega
  have cover : (L∪U)∪R=univ := union_compl _
  have allTypes := card_union_le ((L.image N)∪(U.image N)) J
  have h := card_union_le (L.image N) (U.image N)
  change _≤_ at types
  have eq : ((L.image N)∪(U.image N))∪J=univ.image N := by rw [←image_union]; change ((L∪U).image N)∪R.image N=_; rw [←image_union,cover]
  rw [eq] at allTypes
  have ll := card_image_le (s:=L) (f:=N)
  have uu := card_image_le (s:=U) (f:=N)
  change 14≤(univ.image N).card at types
  have five : J.card=5 := by omega
  let K := J.filter fun Y => mult Y=3
  have sub : K⊆J := filter_subset _ _
  have other (Y) (ym : Y∈J\K) : mult Y=2 := by
    obtain ⟨v,vm,eq⟩ := mem_image.mp (mem_sdiff.mp ym).1
    have cap3 := RowBound85.twin_cap_85 G sat.prop order mass cap bad v (F Y) (fun t tm => (mem_filter.mp tm).2.trans eq.symm)
    change mult Y≤3 at cap3
    have ne : mult Y≠3 := fun e => (mem_sdiff.mp ym).2 (mem_filter.mpr ⟨(mem_sdiff.mp ym).1,e⟩)
    have := two Y (mem_sdiff.mp ym).1; omega
  have counts := sum_sdiff sub (f:=mult)
  rw [sum_congr rfl other,sum_congr (s₁:=K) rfl (fun _ m => (mem_filter.mp m).2),sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,card_sdiff_of_subset sub,five,total] at counts
  have bound := (card_le_card sub).trans_eq five
  exact ⟨five,by omega,show K.card=3 by omega⟩

#print axioms three_root_types_85

/-- If one low vertex sees only one colour in a proper colouring of the
    thirteen-vertex remainder, move it there and orient the two blocks. -/
theorem monochrome_low_cut_85 (U L : Finset V) (uc : U.card=3) (lc : L.card=6)
    (full : ∀ u∈U,G.degree u=8) (low : ∀ l∈L,G.degree l=7) (iu : ∀ a∈U,∀ b∈U,¬G.Adj a b)
    (hits : 15≤∑ u∈U,(G.neighborFinset u∩L).card)
    (l : V) (lm : l∈L) (d : V → Bool)
    (proper : ∀ v∈(L∪U)ᶜ,∀ w∈(L∪U)ᶜ,G.Adj v w → d v≠d w)
    (b : Bool) (one : ∀ v∈(L∪U)ᶜ,G.Adj l v → d v=b) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let M := L.erase l
  let R := (L∪U)ᶜ
  have lu : Disjoint L U := Finset.disjoint_left.mpr fun v l u => by have := low v l; have := full v u; omega
  have mu : Disjoint M U := lu.mono_left (erase_subset _ _)
  have mc : M.card=5 := by change (L.erase l).card=5; rw [card_erase_of_mem lm,lc]
  let c (v : V) := if v=l then !b else d v
  have inR {v} (vm : v∈(M∪U)ᶜ) (ne : v≠l) : v∈R := mem_compl.mpr fun h => mem_compl.mp vm
    ((mem_union.mp h).elim (fun p => mem_union_left _ (mem_erase.mpr ⟨ne,p⟩)) (mem_union_right _))
  have ok (v) (vm : v∈(M∪U)ᶜ) (w) (wm : w∈(M∪U)ᶜ) (vw : G.Adj v w) : c v≠c w := by
    by_cases vl : v=l
    · subst v; have wl := vw.ne.symm
      simp [c,wl,one w (inR wm wl) vw]
    · by_cases wl : w=l
      · subst w; simp [c,vl,one v (inR vm vl) vw.symm]
      · simpa [c,vl,wl] using proper v (inR vm vl) w (inR wm wl) vw
  obtain ⟨k,lim⟩ := root_block_cut G U M mu iu c ok
  rw [sum_union mu,sum_congr (s₁:=M) rfl (fun t tm => low t (mem_of_mem_erase tm)),sum_congr (s₁:=U) rfl full,
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,uc,mc] at lim
  have individual (u) : (mask G L u).card≤(mask G M u).card+1 := by
    have h := mask_add G u M {l} (Finset.disjoint_singleton_right.mpr (notMem_erase _ _))
    rw [union_singleton,insert_erase lm] at h
    have small := card_le_card (show mask G {l} u⊆{l} from inter_subset_right)
    rw [card_singleton] at small; omega
  have h := sum_le_sum (s:=U) (fun u _ => individual u)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,uc] at h
  change 15≤∑ u∈U,(mask G L u).card at hits
  obtain ⟨n,eq⟩ := even_loss G k
  exact ⟨k,by omega⟩

#print axioms monochrome_low_cut_85
end Erdos23AdjacentNine.TwinRest85
