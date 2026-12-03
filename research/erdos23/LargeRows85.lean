import QuietFour85

/-! Colouring the union of two open neighbourhoods closes the four-low-neighbour branch. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.LargeRows85
open private Independent mask mask_add mask_disjoint transfer neighbor_independent volume_union independent_zero
  loss_on_union internal_sum mono from AdjacentNine
open private append_block from RowBound85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Inside the union of two open neighbourhoods, every edge runs between
    the two row differences. The cut charges at most their product. -/
theorem two_row_cut_budget (tri : G.CliqueFree 3) (q r : V) :
    let B := G.neighborFinset q∪G.neighborFinset r
    lossOn G univ (fun v => decide (v∈B))+2*(∑ v∈B,G.degree v) ≤
      2*G.edgeFinset.card+4*((G.neighborFinset q\G.neighborFinset r).card*
        (G.neighborFinset r\G.neighborFinset q).card) := by
  classical
  intro B
  let Q := G.neighborFinset q
  let T := G.neighborFinset r
  let L := Q\T
  let H := T\Q
  have dis : Disjoint Q H := disjoint_sdiff
  have cov : Q∪H=B := by change Q∪(T\Q)=Q∪T; simp
  have cut := transfer G Q H dis (fun a am b bm => neighbor_independent G tri q a b am bm)
    (fun a am b bm => neighbor_independent G tri r a b (mem_sdiff.mp am).1 (mem_sdiff.mp bm).1)
  rw [←sum_union dis,cov] at cut
  have sparse (v) (vm : v∈H) : mask G Q v⊆L := by
    intro t m
    exact mem_sdiff.mpr ⟨(mem_inter.mp m).2,fun tm => neighbor_independent G tri r v t
      (mem_sdiff.mp vm).1 tm ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
  have bound := sum_le_sum (s:=H) (fun v vm => card_le_card (sparse v vm))
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm H.card] at bound
  change _≤2*G.edgeFinset.card+4*(L.card*H.card)
  omega

#print axioms two_row_cut_budget

/-- Numerical cut bound using only the two row sizes and the number of low
    vertices known to lie outside their union. No maximality is needed. -/
theorem two_full_row_cost_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8) (q r : V)
    (dq : G.degree q=8) (dr : G.degree r=8) (P : Finset V)
    (out : Disjoint P (G.neighborFinset q∪G.neighborFinset r)) (low : ∀ p∈P,G.degree p=7) :
    let B := G.neighborFinset q∪G.neighborFinset r
    let s := 8-(G.neighborFinset q∩G.neighborFinset r).card
    lossOn G univ (fun v => decide (v∈B))+16*s+2*P.card ≤ 54+4*(s*s) := by
  classical
  intro B s
  let Q := G.neighborFinset q
  let T := G.neighborFinset r
  have qc : Q.card=8 := (G.card_neighborFinset_eq_degree q).trans dq
  have tc : T.card=8 := (G.card_neighborFinset_eq_degree r).trans dr
  have k8 : (Q∩T).card≤8 := (card_le_card (show Q∩T⊆Q from inter_subset_left)).trans_eq qc
  have lc : (Q\T).card=s := by rw [card_sdiff,inter_comm T Q,qc]
  have hc : (T\Q).card=s := by rw [card_sdiff,tc]
  have bc : B.card=8+s := by
    have h := card_union_add_card_inter Q T
    change B.card+(Q∩T).card=_ at h
    change B.card=8+(8-(Q∩T).card); omega
  have pinc : P⊆Bᶜ := fun v m => mem_compl.mpr fun b => Finset.disjoint_left.mp out m b
  have cc : Bᶜ.card=22-(8+s) := by rw [card_compl,order,bc]
  have pc := card_le_card pinc
  have other := sum_le_sum (s:=Bᶜ\P) (fun v _ => cap v)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset pinc] at other
  have csum := sum_sdiff pinc (f:=fun v => G.degree v)
  rw [sum_congr (s₁:=P) rfl low,sum_const,Nat.nsmul_eq_mul] at csum
  have total := sum_compl_add_sum B (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges,mass] at total
  have cut := two_row_cut_budget G tri q r
  change lossOn G univ (fun v => decide (v∈B))+2*(∑ v∈B,G.degree v)≤2*G.edgeFinset.card+4*((Q\T).card*(T\Q).card) at cut
  rw [mass,lc,hc] at cut
  have s8 : s≤8 := Nat.sub_le _ _
  omega

#print axioms two_full_row_cost_85

/-- Four low vertices outside both rows give explicit cuts at all three
    remaining overlaps. At overlap six, fifteen deletions suffice. -/
theorem large_overlap_cuts_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8) (q r : V)
    (dq : G.degree q=8) (dr : G.degree r=8) (P : Finset V)
    (out : Disjoint P (G.neighborFinset q∪G.neighborFinset r)) (four : P.card=4) (low : ∀ p∈P,G.degree p=7) :
    let k := (G.neighborFinset q∩G.neighborFinset r).card
    let cost := lossOn G univ (fun v => decide (v∈G.neighborFinset q∪G.neighborFinset r))
    (k=5 → cost≤34) ∧ (k=6 → cost≤30) ∧ (k=7 → cost≤34) := by
  classical
  intro k cost
  have h := two_full_row_cost_85 G tri order mass cap q r dq dr P out low
  change cost+16*(8-k)+2*P.card≤54+4*((8-k)*(8-k)) at h
  rw [four] at h
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at h <;> omega

#print axioms large_overlap_cuts_85

/-- If two full rows overlap in six vertices, at most one degree-seven
    vertex lies outside their union in an obstruction. Overlap five or
    seven leaves at most three such vertices outside. -/
theorem missed_low_bounds_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (q r : V)
    (dq : G.degree q=8) (dr : G.degree r=8) :
    let B := G.neighborFinset q∪G.neighborFinset r
    let P := Bᶜ.filter fun v => G.degree v=7
    let k := (G.neighborFinset q∩G.neighborFinset r).card
    (k=6 → P.card≤1) ∧ (k=5 ∨ k=7 → P.card≤3) := by
  classical
  intro B P k
  have out : Disjoint P B := Finset.disjoint_left.mpr fun _ pm bm => mem_compl.mp (mem_filter.mp pm).1 bm
  have h := two_full_row_cost_85 G tri order mass cap q r dq dr P out (fun _ pm => (mem_filter.mp pm).2)
  let cost := lossOn G univ (fun v => decide (v∈B))
  have fail : 34<cost := Nat.lt_of_not_ge fun m => bad ⟨_,m⟩
  change cost+16*(8-k)+2*P.card≤54+4*((8-k)*(8-k)) at h
  constructor
  · intro eq; rw [eq] at h; omega
  · rintro (eq|eq) <;> rw [eq] at h <;> omega

#print axioms missed_low_bounds_85

/-- A unique degree-eight root with exactly four low neighbours has a cut
    losing at most seventeen undirected edges. -/
theorem four_low_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (full : ∀ t∈G.neighborFinset x\P,G.degree t=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨q,qm,r,rm,_,_,_,_,lb,ub,_⟩ := QuietFour85.five_common_frontier_85 G sat order mass cap floor bad x dx unique P inside four low full
  have out : Disjoint P (G.neighborFinset q∪G.neighborFinset r) := Finset.disjoint_left.mpr (by
    intro p pm h
    rcases mem_union.mp h with h|h
    · exact neighbor_independent G sat.prop x q p (mem_sdiff.mp qm).1 (inside pm) ((G.mem_neighborFinset _ _).mp h)
    · exact neighbor_independent G sat.prop x r p (mem_sdiff.mp rm).1 (inside pm) ((G.mem_neighborFinset _ _).mp h))
  obtain ⟨h5,h6,h7⟩ := large_overlap_cuts_85 G sat.prop order mass cap q r (full q qm) (full r rm) P out four low
  apply bad
  refine ⟨fun v => decide (v∈G.neighborFinset q∪G.neighborFinset r),?_⟩
  omega

#print axioms four_low_cut_85

/-- Every unique full-degree root in an obstruction sees at least five low vertices. -/
theorem singleton_five_low_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x) :
    5≤((G.neighborFinset x).filter fun p => G.degree p=7).card := by
  classical
  let P := (G.neighborFinset x).filter fun p => G.degree p=7
  have lb := PairHigh85.singleton_four_seven_85 G sat order mass cap floor x dx unique bad
  change 4≤P.card at lb
  change 5≤P.card
  by_contra! no
  apply bad (four_low_cut_85 G sat order mass cap floor x dx unique P (filter_subset _ _) (by omega)
    (fun p pm => (mem_filter.mp pm).2) ?_)
  intro t tm
  have ne : G.degree t≠7 := fun h => (mem_sdiff.mp tm).2 (mem_filter.mpr ⟨(mem_sdiff.mp tm).1,h⟩)
  have := floor t; have := cap t; omega

#print axioms singleton_five_low_85

/-- Twenty-eight edges on eleven triangle-free vertices force a dominating edge. -/
theorem dense_eleven_dominating_edge (ht : G.CliqueFree 3) (T : Finset V) (eleven : T.card=11)
    (dense : 56≤∑ z∈T, (G.neighborFinset z ∩ T).card) :
    ∃ x∈T, ∃ y∈T, G.Adj x y ∧ (G.neighborFinset x ∩ T) ∪ (G.neighborFinset y ∩ T)=T := by
  classical
  let N := mask G T
  let d (x : V) := (N x).card
  change 56≤∑ z∈T, d z at dense
  by_contra! fail
  have edgeBound (x) (hx : x∈T) (y) (hy : y∈N x) : d x+d y≤10 := by
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have ne : N x∪N y≠T := fail x hx y (mem_inter.mp hy).2 adj
    have h := card_lt_card (ssubset_of_subset_of_ne (union_subset inter_subset_right inter_subset_right) ne)
    change (mask G T x ∪ mask G T y).card<T.card at h
    rw [card_union_of_disjoint (mask_disjoint G ht T adj),eleven] at h
    exact Nat.le_of_lt_succ h
  have filt (x) : N x=T.filter (G.Adj x) := by ext; simp [N,mask,and_comm]
  have exchange : (∑ x∈T, ∑ y∈N x, d y)=∑ y∈T, d y*d y := by
    simp only [filt,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    simp_rw [G.adj_comm _ y]
    rw [← sum_filter,← filt,sum_const,Nat.nsmul_eq_mul]
  have upper (x) (hx : x∈T) : d x*d x+(∑ y∈N x, d y)≤d x*10 := by
    have e := sum_le_sum (fun y hy => edgeBound x hx y hy)
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using e
  have bound := sum_le_sum upper
  rw [sum_add_distrib,exchange,← sum_mul] at bound

  have tangent (k : ℕ) : 11*k≤k*k+30 := by
    by_cases hk : k≤5
    · interval_cases k <;> decide
    · have h6 : 6≤k := by omega
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h6
      rw [hm]; nlinarith [Nat.zero_le (m*m)]
  have lower := sum_le_sum (s:=T) (fun z _ => tangent (d z))
  rw [← mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,eleven] at lower
  omega

#print axioms dense_eleven_dominating_edge

/-- Five independent full vertices sending at least 25 edges to six low vertices
    give a cut leaving at most sixteen undirected edges. -/
theorem five_root_set_cut_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (U L : Finset V) (uc : U.card=5) (lc : L.card=6)
    (full : ∀ u∈U,G.degree u=8) (low : ∀ l∈L,G.degree l=7) (iu : ∀ a∈U,∀ b∈U,¬G.Adj a b)
    (hits : 25≤∑ u∈U,(G.neighborFinset u∩L).card) :
    ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  let D := L∪U
  let R := Dᶜ
  let vol (T : Finset V) := ∑ t∈T,(mask G T t).card
  have lu : Disjoint L U := Finset.disjoint_left.mpr fun v l u => by have := low v l; have := full v u; omega
  have rc : R.card=11 := by change (L∪U)ᶜ.card=11; rw [card_compl,order,card_union_of_disjoint lu,lc,uc]
  have vd := volume_union G L U lu
  rw [independent_zero G U iu] at vd
  change vol D=vol L+0+2*(∑ u∈U,(mask G L u).card) at vd
  change 25≤∑ u∈U,(mask G L u).card at hits
  have allv : D∪R=univ := union_compl _
  have sep : Disjoint D R := disjoint_compl_right
  have tot := volume_union G D R sep
  rw [allv] at tot
  have each (t) : (mask G univ t).card=G.degree t := by simp [mask]
  rw [sum_congr rfl (fun t _ => each t),G.sum_degrees_eq_twice_card_edges,mass] at tot
  change 2*85=vol D+vol R+2*(∑ t∈R,(mask G D t).card) at tot
  have cross := internal_sum G R D
  have wd : (∑ a∈D,G.degree a)=82 := by
    change (∑ a∈L∪U,G.degree a)=82
    rw [sum_union lu,sum_congr (s₁:=L) rfl low,sum_congr (s₁:=U) rfl full,sum_const,sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,lc,uc]
  have split (t) : G.degree t=(mask G D t).card+(mask G R t).card := by
    have h := mask_add G t D R sep
    rwa [allv,each] at h
  have count := sum_congr (s₁:=D) rfl (fun t _ => split t)
  rw [sum_add_distrib,wd] at count
  change 82=vol D+∑ t∈D,(mask G R t).card at count
  have dense : 56≤vol R := by omega
  obtain ⟨a,_,b,_,ab,cover⟩ := dense_eleven_dominating_edge G tri R rc dense
  let A := mask G R a
  let B := mask G R b
  have ind (t) : Independent G (mask G R t) := fun p pm q qm =>
    neighbor_independent G tri t p q (mem_inter.mp pm).1 (mem_inter.mp qm).1
  let d (t : V) := decide (t∈A)
  have proper (v) (vr : v∈R) (w) (wr : w∈R) (adj : G.Adj v w) : d v≠d w := by
    by_cases va : v∈A
    · have wa : w∉A := fun h => ind a v va w h adj
      simp [d,va,wa]
    · have vb : v∈B := (mem_union.mp (cover.symm ▸ vr)).resolve_left va
      have wa : w∈A := (mem_union.mp (cover.symm ▸ wr)).resolve_right (fun wb => ind b v vb w wb adj)
      simp [d,va,wa]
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
  exact ⟨k,by omega⟩

#print axioms five_root_set_cut_85

private theorem six_sevens (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ v,G.degree v≤8) (floor : ∀ v,7≤G.degree v) :
    (univ.filter fun v => G.degree v=7).card=6 := by
  classical
  let L := univ.filter fun v => G.degree v=7
  have low (t) (m : t∈L) := (mem_filter.mp m).2
  change L.card=6
  have high (t) (m : t∈Lᶜ) : G.degree t=8 := by
    have no : G.degree t≠7 := fun e => mem_compl.mp m (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := cap t; have := floor t; omega
  have t := sum_add_sum_compl L (fun v => G.degree v)
  rw [sum_congr (s₁:=L) rfl low,sum_congr (s₁:=Lᶜ) rfl high,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,card_compl,order,G.sum_degrees_eq_twice_card_edges,mass] at t
  have k := (card_le_univ L).trans_eq order; omega

/-- At most four degree-eight vertices have unique open neighbourhoods
    in a minimum-seven obstruction. -/
theorem at_most_four_unique_full_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (S : Finset V) (full : ∀ v∈S,G.degree v=8) (unique : ∀ a∈S,∀ v,G.neighborFinset v=G.neighborFinset a → v=a) :
    S.card≤4 := by
  classical
  by_contra! many
  obtain ⟨U,us,uc⟩ := exists_subset_card_eq (show 5≤S.card by omega)
  let L := univ.filter fun v => G.degree v=7
  have low (t) (m : t∈L) := (mem_filter.mp m).2
  have lc : L.card=6 := six_sevens G order mass cap floor
  have hits (t) (m : t∈U) : 5≤(G.neighborFinset t∩L).card := by
    have subset : (G.neighborFinset t).filter (fun v => G.degree v=7) ⊆ G.neighborFinset t∩L :=
      fun v vm => mem_inter.mpr ⟨(mem_filter.mp vm).1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp vm).2⟩⟩
    exact (singleton_five_low_85 G sat order mass cap floor bad t (full t (us m)) (unique t (us m))).trans (card_le_card subset)
  have edges := sum_le_sum hits
  rw [sum_const,Nat.nsmul_eq_mul,uc] at edges
  obtain ⟨c,lim⟩ := five_root_set_cut_85 G sat.prop order mass U L uc lc (fun t m => full t (us m)) low
    (fun a am b bm => (PairHigh85.singleton_low_overlap_85 G sat order mass cap floor a b (full a (us am)) (full b (us bm))
      (unique a (us am)) (unique b (us bm)) bad).2) edges
  exact bad ⟨c,by omega⟩

#print axioms at_most_four_unique_full_85

/-- In the fourteen-row branch there are one to four unique full vertices.
    All edges among the six low vertices share a common endpoint, if any
    exist. Each unique full vertex sees a whole twin pair or triple. -/
theorem singleton_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let L := univ.filter fun v => G.degree v=7
    let U := univ.filter fun a => G.degree a=8 ∧ ∀ v,G.neighborFinset v=G.neighborFinset a → v=a
    L.card=6 ∧ 1≤U.card ∧ U.card≤4 ∧
    (∃ z∈L,∀ a∈L,∀ b∈L,G.Adj a b → a=z ∨ b=z) ∧
    ∀ x∈U,let P := G.neighborFinset x∩L
          let Q := (G.neighborFinset x).filter fun v => G.degree v=8
          ∃ q∈Q,Q=(univ.filter fun v => G.neighborFinset v=G.neighborFinset q) ∧
            ((P.card=5 ∧ Q.card=3) ∨ (P.card=6 ∧ Q.card=2)) := by
  classical
  intro L U
  have lc : L.card=6 := six_sevens G order mass cap floor
  obtain ⟨x,dx,ux⟩ := Paired85.high_singleton_85 G sat order mass cap types bad
  have xm : x∈U := mem_filter.mpr ⟨mem_univ _,dx,ux⟩
  have ub := at_most_four_unique_full_85 G sat order mass cap floor bad U
    (fun _ m => (mem_filter.mp m).2.1) (fun _ m => (mem_filter.mp m).2.2)
  have inc (v) (vm : v∈U) : 5≤(G.neighborFinset v∩L).card := by
    have eq : G.neighborFinset v∩L=(G.neighborFinset v).filter fun t => G.degree t=7 := by ext; simp [L]
    rw [eq]
    exact singleton_five_low_85 G sat order mass cap floor bad v (mem_filter.mp vm).2.1 (mem_filter.mp vm).2.2
  refine ⟨lc,card_pos.mpr ⟨x,xm⟩,ub,?_,?_⟩
  · let M := L\G.neighborFinset x
    have mc : M.card≤1 := by
      change (L\G.neighborFinset x).card≤1
      rw [card_sdiff,lc]; have h := inc x xm; omega
    by_cases empty : M=∅
    · obtain ⟨z,zm⟩ := card_pos.mp (show 0<L.card by omega)
      refine ⟨z,zm,?_⟩
      intro a am b bm e
      have memN (t) (tm : t∈L) : t∈G.neighborFinset x := by
        by_contra no; exact Finset.notMem_empty t (empty ▸ (mem_sdiff.mpr ⟨tm,no⟩ : t∈M))
      exact False.elim (neighbor_independent G sat.prop x a b (memN a am) (memN b bm) e)
    · obtain ⟨z,eq⟩ := card_eq_one.mp (show M.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
      have zm : z∈M := eq.symm ▸ mem_singleton_self _
      refine ⟨z,(mem_sdiff.mp zm).1,?_⟩
      intro a am b bm e
      have member (a) (m : a∈L) (no : a≠z) : a∈G.neighborFinset x := by
        by_contra out; exact no (mem_singleton.mp (eq ▸ (mem_sdiff.mpr ⟨m,out⟩ : a∈M)))
      by_contra! h
      exact neighbor_independent G sat.prop x a b (member a am h.1) (member b bm h.2) e
  · intro v vm P Q
    have dv := (mem_filter.mp vm).2.1
    have dis : Disjoint P Q := Finset.disjoint_left.mpr fun t p q => by
      have hs := (mem_filter.mp (mem_inter.mp p).2).2
      have hh := (mem_filter.mp q).2; omega
    have partition : P∪Q=G.neighborFinset v := by
      apply Subset.antisymm (union_subset inter_subset_left (filter_subset _ _))
      intro t tm; by_cases low : G.degree t=7
      · exact mem_union_left _ (mem_inter.mpr ⟨tm,mem_filter.mpr ⟨mem_univ _,low⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨tm,by have := cap t; have := floor t; omega⟩)
    have count := congrArg Finset.card partition
    rw [card_union_of_disjoint dis,G.card_neighborFinset_eq_degree,dv] at count
    have p5 : 5≤P.card := inc v vm
    rcases RowBound85.singleton_high_classes_85 G sat order mass cap floor bad v dv (mem_filter.mp vm).2.2 with
      ⟨q,qm,eq,small⟩|⟨q,_,r,_,_,qc,rc,sep,join⟩
    · exact ⟨q,qm,eq,by change Q.card=2 ∨ Q.card=3 at small; omega⟩
    · have big := congrArg Finset.card join
      rw [card_union_of_disjoint sep,qc,rc] at big
      change 2+2=Q.card at big; omega

#print axioms singleton_frontier_85
end Erdos23AdjacentNine.LargeRows85
