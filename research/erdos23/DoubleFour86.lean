import Repeated86

/-! Cutting a repeated pair with two residual low vertices and no high attachment. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.DoubleFour86
open private Independent mask mono arc neighbor_independent loss_on_union independent_zero
  FiveHighParts.induced_volume volume_union from AdjacentNine
open private SevenPairs86.high_pair_balance_86 from SevenPairs86
open private Repeated86.Obs Repeated86.Obs.mk Repeated86.lows Repeated86.ns Repeated86.deg Repeated86.other_cost from Repeated86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev N (i : V) := G.neighborFinset i
private noncomputable abbrev row (T : Finset V) (i : V) := (N G i∩T).card

/- The independent sides have opposite colours. Rows in U choose a colour
individually. The additional loss within U is bounded by its internal volume. -/
private theorem row_cut (P Q U : Finset V) (pq : Disjoint P Q) (sep : Disjoint (P∪Q) U)
    (ip : Independent G P) (iq : Independent G Q) :
    ∃ c : V → Bool, lossOn G ((P∪Q)∪U) c ≤
      (∑ i∈U,row G U i)+2*(∑ i∈U,min (row G P i) (row G Q i)) := by
  classical
  let c (i : V) := if i∈U then decide (row G P i≤row G Q i) else decide (i∈P)
  have cp (i) (hi : i∈P) : c i=true := by simp [c,hi,disjoint_left.mp sep (mem_union_left _ hi)]
  have cq (i) (hi : i∈Q) : c i=false := by simp [c,disjoint_left.mp sep (mem_union_right _ hi),disjoint_right.mp pq hi]
  have ar (T : Finset V) (i : V) : (∑ j∈T,arc G i j)=row G T i := by
    have set : T.filter (G.Adj i)=N G i∩T := by ext; simp [N,and_comm]
    simp [arc,row,set,N]
  have zero (T : Finset V) (ind : Independent G T) : lossOn G T c=0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => by simp [mono,ind i hi j hj]
  have cross (i) (hi : i∈Q) : (∑ j∈P,mono G c i j)=0 :=
    sum_eq_zero fun j hj => by simp [mono,cq i hi,cp j hj]
  have mix (i) (hi : i∈U) : (∑ j∈P∪Q,mono G c i j)=min (row G P i) (row G Q i) := by
    rw [sum_union pq]
    by_cases le : row G P i≤row G Q i
    · have ci : c i=true := by simp [c,hi,le]
      rw [min_eq_left le,←ar,sum_eq_zero (s:=Q) (fun j hj => by simp [mono,ci,cq j hj]),add_zero]
      exact sum_congr rfl fun j hj => by simp [mono,arc,ci,cp j hj]
    · have ci : c i=false := by simp [c,hi,le]
      rw [min_eq_right (by omega),←ar,sum_eq_zero (s:=P) (fun j hj => by simp [mono,ci,cp j hj]),zero_add]
      exact sum_congr rfl fun j hj => by simp [mono,arc,ci,cq j hj]
  have vol : lossOn G U c≤∑ i∈U,row G U i := by
    apply sum_le_sum; intro i _
    rw [←ar]; apply sum_le_sum; intro j _
    by_cases e : G.Adj i j <;> simp [mono,arc,e]; split <;> decide
  refine ⟨c,?_⟩
  rw [loss_on_union G _ _ sep,loss_on_union G _ _ pq,zero P ip,zero Q iq,
    sum_eq_zero cross,sum_congr rfl mix]
  omega

/- Bound the number of edges from a set of vertices in one independent
part to P by the number of possible neighbours in the opposite part. -/
private theorem capacity (P Q X Y : Finset V) (sep : Disjoint X Y) (cov : P∪Q⊆X∪Y)
    (ix : Independent G X) (iy : Independent G Y) :
    (∑ i∈Q,row G P i)≤(Q∩X).card*(P∩Y).card+(Q∩Y).card*(P∩X).card := by
  have cap (B C : Finset V) (ind : Independent G B) (cover : P⊆B∪C) (i) (hi : i∈Q∩B) :
      row G P i≤(P∩C).card := by
    apply card_le_card; intro j hj
    obtain ⟨edge,hp⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨hp,(mem_union.mp (cover hp)).resolve_left (fun hb =>
      ind i (mem_inter.mp hi).2 j hb ((G.mem_neighborFinset _ _).mp edge))⟩
  have ds : Disjoint (Q∩X) (Q∩Y) := sep.mono inter_subset_right inter_subset_right
  have part : (Q∩X)∪(Q∩Y)=Q := by rw [←inter_union_distrib_left,inter_eq_left.mpr (subset_trans subset_union_right cov)]
  have pc := subset_trans (show P⊆P∪Q from subset_union_left) cov
  have u := sum_le_sum (cap X Y ix pc)
  have v := sum_le_sum (cap Y X iy (union_comm X Y ▸ pc))
  simp only [sum_const,Nat.nsmul_eq_mul] at u v
  have eq := sum_union (f:=row G P) ds
  rw [part] at eq
  omega

/-- With at least seventeen edges across two five-sets, the cheaper attachment
costs of the two opposite independent parts sum to at most two. -/
theorem five_by_five_row_budget (P Q X Y : Finset V) (fiveP : P.card=5) (fiveQ : Q.card=5)
    (sep : Disjoint X Y) (cov : P∪Q⊆X∪Y)
    (ix : ∀ i∈X,∀ j∈X,¬G.Adj i j) (iy : ∀ i∈Y,∀ j∈Y,¬G.Adj i j)
    (edges : 17≤∑ i∈Q,(G.neighborFinset i∩P).card) :
    min (P∩X).card (Q∩X).card+min (P∩Y).card (Q∩Y).card≤2 := by
  have split (T : Finset V) (sub : T⊆X∪Y) :
      (T∩X).card+(T∩Y).card=T.card := by
    rw [←card_union_of_disjoint (sep.mono inter_subset_right inter_subset_right),
      ←inter_union_distrib_left,inter_eq_left.mpr sub]
  have p := split P (subset_trans subset_union_left cov)
  have q := split Q (subset_trans subset_union_right cov)
  rw [fiveP] at p; rw [fiveQ] at q
  have cap := capacity G P Q X Y sep cov ix iy
  change 17≤∑ i∈Q,row G P i at edges
  have enough := edges.trans cap
  generalize (P∩X).card=u at *
  generalize (Q∩X).card=v at *
  generalize (P∩Y).card=w at *
  generalize (Q∩Y).card=z at *
  have wu : w=5-u := by omega
  have zv : z=5-v := by omega
  subst w; subst z
  have hu : u≤5 := by omega
  have hv : v≤5 := by omega
  interval_cases u <;> interval_cases v <;> revert enough <;> decide

private theorem two_row_volume (D : Finset V) {x y : V} (set : D={x,y}) (ne : x≠y) :
    (∑ i∈D,row G D i)≤2 := by
  have lim (i j : V) (d : D={i,j}) : row G D i≤1 := by
    have sub : N G i∩D⊆{j} := by
      intro k hk; obtain ⟨hit,mem⟩ := mem_inter.mp hk; rw [d] at mem
      rcases mem_insert.mp mem with rfl|h
      · exact False.elim (G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp hit))
      · exact h
    simpa using card_le_card sub
  have h := lim x y set
  have k := lim y x (set.trans (Finset.pair_comm _ _))
  rw [show (∑ i∈D,row G D i)=row G D x+row G D y by rw [set]; simp [ne]]
  omega

set_option maxHeartbeats 800000 in
/-- With four common neighbours of two repeated roots, a graph whose
residual low vertices have no high neighbour has a seventeen-edge cut. -/
theorem four_overlap_external_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (four : (G.neighborFinset a∩G.neighborFinset b).card=4)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    let A := univ.filter fun j => G.degree j=9
    let D := Aᶜ\(G.neighborFinset a∪G.neighborFinset b)
    (∀ i∈A,G.neighborFinset i∩D=∅) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A D off
  by_contra bad
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  let S := N G a
  let R := N G b
  let P := S\R
  let Q := R\S
  let F := S∩R
  let C (v : V) := A.filter fun j => N G j=N G v
  let E := A\(C a∪C b)
  let U := D∪A
  let cost (i : V) := min (row G P i) (row G Q i)
  have diff : S≠R := by
    intro eq; change (S∩R).card=4 at four; rw [eq,inter_self,show R.card=9 from Repeated86.ns G db] at four; omega
  have wl : S∪R⊆Aᶜ := union_subset (Repeated86.lows G o da) (Repeated86.lows G o db)
  have ind (i : V) : Independent G (N G i) := fun p hp q hq => neighbor_independent G sat.prop i p q hp hq
  have pq : Disjoint P Q := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  have sides : P∪Q⊆S∪R := union_subset_union sdiff_subset sdiff_subset
  have du : Disjoint D A := disjoint_left.mpr fun _ hd => mem_compl.mp (mem_sdiff.mp hd).1
  have sep : Disjoint (P∪Q) U := disjoint_left.mpr fun _ hp hu => (mem_union.mp hu).elim
    (fun hd => (mem_sdiff.mp hd).2 (sides hp)) (mem_compl.mp (wl (sides hp)))
  obtain ⟨x,y,set,xy,_,_,dis,cover⟩ :=
    Repeated86.four_overlap_low_partition G sat order mass cap six bad a b da db four ta tb off
  have ne := xy.ne
  change D={x,y} at set
  have xycov : P∪Q⊆N G x∪N G y := cover ▸ subset_trans sides wl
  have balance := SevenPairs86.high_pair_balance_86 G sat.prop order mass cap bad a b da db diff
  obtain ⟨_,equal,sizes,_,_,floor,_⟩ := balance
  have swap : (R∩S).card=4 := by simpa only [inter_comm] using four
  change Q.card+(R∩S).card=9 at sizes
  change P.card=Q.card at equal
  have q5 : Q.card=5 := by omega
  have p5 := equal.trans q5
  change 8*Q.card+_≤A.card+2*(∑ i∈Q,row G P i) at floor
  rw [q5,show A.card=6 from six] at floor
  have e17 : 17≤∑ i∈Q,row G P i := by omega
  have low := five_by_five_row_budget G P Q (N G x) (N G y) p5 q5 dis xycov (ind x) (ind y) e17
  have cheapD : (∑ i∈D,cost i)≤2 := by
    rw [set]; simpa only [sum_insert (show x∉({y} : Finset V) by simpa using ne),sum_singleton,cost,row,inter_comm (N G x),inter_comm (N G y)] using low
  have outside (i) (hi : i∈A) (ho : i∉E) : cost i=0 := by
    have same : i∈C a∪C b := by by_contra n; exact ho (mem_sdiff.mpr ⟨hi,n⟩)
    have z (v : V) (T : Finset V) (no : Disjoint (N G v) T) (h : i∈C v) : row G T i=0 := by
      unfold row; rw [(mem_filter.mp h).2,disjoint_iff_inter_eq_empty.mp no,card_empty]
    rcases mem_union.mp same with h|h
    · simp [cost,z a Q (disjoint_left.mpr fun _ hs hq => (mem_sdiff.mp hq).2 hs) h]
    · simp [cost,z b P (disjoint_left.mpr fun _ hr hp => (mem_sdiff.mp hp).2 hr) h]
  have inside (i) (hi : i∈E) : cost i≤1 := by
    obtain ⟨ha,out⟩ := mem_sdiff.mp hi
    have ia : N G i≠S := fun h => out (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))
    have ib : N G i≠R := fun h => out (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩))
    have di := Repeated86.deg G ha
    have iso : N G i∩((S∪R)∪(C a∪C b))ᶜ=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro j hj
      obtain ⟨edge,rest⟩ := mem_inter.mp hj
      have inD : j∈D := mem_sdiff.mpr ⟨Repeated86.lows G o di edge,fun w => mem_compl.mp rest (mem_union_left _ w)⟩
      have hit : j∈N G i∩D := mem_inter.mpr ⟨edge,inD⟩
      rw [off i ha] at hit; simp at hit
    have close := Repeated86.isolated_high_overlaps G sat order mass cap six bad a b i da db di diff ia ib ta tb iso
    have small (T B : Finset V) (eight : (N G i∩T).card=8) (sub : N G i∩B⊆N G i\T) : row G B i≤1 := by
      have rem := card_sdiff_add_card_inter (N G i) T
      rw [eight,show (N G i).card=9 from Repeated86.ns G di] at rem
      exact (card_le_card sub).trans (by omega)
    rcases close with h|h
    · exact (min_le_right ..).trans (small S Q h.1 (fun _ hj => mem_sdiff.mpr ⟨(mem_inter.mp hj).1,(mem_sdiff.mp (mem_inter.mp hj).2).2⟩))
    · exact (min_le_left ..).trans (small R P h.1 (fun _ hj => mem_sdiff.mpr ⟨(mem_inter.mp hj).1,(mem_sdiff.mp (mem_inter.mp hj).2).2⟩))
  have e2 : E.card=2 := (Repeated86.other_cost G o da db diff ta tb).1
  have cheapA := sum_le_sum inside
  rw [sum_const,Nat.nsmul_eq_mul,e2,sum_subset (show E⊆A from sdiff_subset) outside] at cheapA
  have cheap : (∑ i∈U,cost i)≤4 := by dsimp only [U]; rw [sum_union du]; omega
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have vol := volume_union G D A du
  have emptyRows : (∑ i∈A,(mask G D i).card)=0 := sum_eq_zero (fun i hi => card_eq_zero.mpr (off i hi))
  rw [independent_zero G A ia,emptyRows] at vol
  have dv := two_row_volume G D set ne
  change (∑ i∈U,row G U i)=(∑ i∈D,row G D i)+0+2*0 at vol
  obtain ⟨c,bound⟩ := row_cut G P Q U pq sep (fun i hi j hj => ind a i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1)
    (fun i hi j hj => ind b i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1)
  change lossOn G ((P∪Q)∪U) c≤(∑ i∈U,row G U i)+2*(∑ i∈U,cost i) at bound
  have base : lossOn G ((P∪Q)∪U) c≤10 := by omega
  have unionF : ((P∪Q)∪U)∪F=univ := by
    ext i; simp only [P,Q,U,F,D,mem_univ,iff_true,mem_union,mem_inter,mem_sdiff,mem_compl]; tauto
  have sepF : Disjoint ((P∪Q)∪U) F := by
    apply Finset.disjoint_left.mpr; intro i hi hf
    obtain ⟨hs,hr⟩ := mem_inter.mp hf
    rcases mem_union.mp hi with h|h
    · exact (mem_union.mp h).elim (fun hp => (mem_sdiff.mp hp).2 hr) (fun hq => (mem_sdiff.mp hq).2 hs)
    · exact (mem_union.mp h).elim (fun hd => (mem_sdiff.mp hd).2 (mem_union_left _ hs)) (mem_compl.mp (wl (mem_union_left _ hs)))
  have degreeF (f) (hf : f∈F) : G.degree f≤7 := by
    obtain ⟨fs,fr⟩ := mem_inter.mp hf
    have into : N G f⊆A∪D := by
      intro j hj
      by_cases ja : j∈A
      · exact mem_union_left _ ja
      have out : j∉S∪R := fun w => (mem_union.mp w).elim
        (fun js => ind a f fs j js ((G.mem_neighborFinset _ _).mp hj))
        (fun jr => ind b f fr j jr ((G.mem_neighborFinset _ _).mp hj))
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ja,out⟩)
    have pair : x∉N G f ∨ y∉N G f := by
      by_contra! both
      exact disjoint_left.mp dis ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp both.1).symm)
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp both.2).symm)
    have limit (v w : V) (dw : D={v,w}) (nv : v∉N G f) : G.degree f≤7 := by
      have sub : N G f⊆insert w A := by
        intro j hj; rcases mem_union.mp (into hj) with a'|m
        · exact mem_insert_of_mem a'
        · rw [dw] at m; rcases mem_insert.mp m with rfl|mw
          · exact False.elim (nv hj)
          · exact mem_insert.mpr (.inl (mem_singleton.mp mw))
      have card := (card_le_card sub).trans (card_insert_le _ _)
      rw [show A.card=6 from six,G.card_neighborFinset_eq_degree] at card; exact card
    exact pair.elim (limit x y set) (limit y x (set.trans (Finset.pair_comm _ _)))
  have restore := sum_le_sum (s:=F) (fun f hf => show 2*(G.degree f/2)≤6 by have := degreeF f hf; omega)
  rw [sum_const,Nat.nsmul_eq_mul,show F.card=4 from four] at restore
  obtain ⟨color,last⟩ := extend_cut G _ F c sepF
  rw [unionF] at last
  exact bad ⟨color,by omega⟩

/-- For any two distinct repeated high neighbourhoods, covering every high
neighbourhood by their union suffices for a cut losing at most 17 edges. -/
theorem repeated_cover_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (diff : G.neighborFinset a≠G.neighborFinset b)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card)
    (cover : ∀ i,G.degree i=9 → G.neighborFinset i⊆G.neighborFinset a∪G.neighborFinset b) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun i => G.degree i=9
  let D := Aᶜ\(N G a∪N G b)
  have off (i) (hi : i∈A) : N G i∩D=∅ :=
    eq_empty_iff_forall_notMem.mpr fun j hj => (mem_sdiff.mp (mem_inter.mp hj).2).2
      (cover i (mem_filter.mp hi).2 (mem_inter.mp hj).1)
  rcases Repeated86.repeated_pair_four_or_five G sat.prop order mass cap six bad a b da db diff ta tb with four|five
  · exact bad (four_overlap_external_cut G sat order mass cap six a b da db four ta tb off)
  · let C (v : V) := A.filter fun i => N G i=N G v
    let E := A\(C a∪C b)
    let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
    have size : E.card=2 := (Repeated86.other_cost G o da db diff ta tb).1
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<E.card by omega)
    obtain ⟨ha,out⟩ := mem_sdiff.mp hi
    have ia : N G i≠N G a := fun h => out (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))
    have ib : N G i≠N G b := fun h => out (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩))
    have hit := Repeated86.five_overlap_hits_remainder G sat order mass cap six bad a b da db five ta tb i ha ia ib
    exact (not_nonempty_iff_eq_empty.mpr (off i ha)) hit

#print axioms five_by_five_row_budget
#print axioms four_overlap_external_cut
#print axioms repeated_cover_cut
end Erdos23AdjacentNine.DoubleFour86
