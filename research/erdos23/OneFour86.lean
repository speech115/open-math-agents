import DoubleFour86

/-! An isolated high vertex in the residual graph of two repeated rows. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OneFour86
open private Independent mask mono arc loss_on_union neighbor_independent from AdjacentNine
open private Repeated86.Obs Repeated86.Obs.mk Repeated86.lows Repeated86.ns Repeated86.deg
  Repeated86.isolated_forces_degree Repeated86.other_cost Repeated86.rem_size from Repeated86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev A := univ.filter fun i => G.degree i=9
private noncomputable abbrev N (i : V) := G.neighborFinset i
private noncomputable abbrev row (B : Finset V) (i : V) := (N G i∩B).card
private noncomputable abbrev C (v : V) := (A G).filter fun i => N G i=N G v
private noncomputable abbrev D (a b : V) := (A G)ᶜ\(N G a∪N G b)

/-- If a high row is covered by two high rows meeting in four vertices and
overlaps the first in eight, every vertex meets one exclusive side at most once. -/
theorem close_row_separation (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9) (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b d : V)
    (da : G.degree a=9) (db : G.degree b=9) (dd : G.degree d=9)
    (four : (G.neighborFinset a∩G.neighborFinset b).card=4)
    (eight : (G.neighborFinset d∩G.neighborFinset a).card=8)
    (cover : G.neighborFinset d⊆G.neighborFinset a∪G.neighborFinset b) :
    let N (i : V) := G.neighborFinset i
    ∀ i,min (N i∩(N a\N b)).card (N i∩(N b\N a)).card≤1 := by
  classical
  dsimp only
  let o : Repeated86.Obs G := Repeated86.Obs.mk ht order mass cap six bad
  let S := N G a
  let R := N G b
  let P := S\R
  let Q := R\S
  have psize : P.card=5 := by
    have h := card_sdiff_add_card_inter S R
    rw [show (S∩R).card=4 from four,show S.card=9 from Repeated86.ns G da] at h
    change (S\R).card=5; omega
  have one : (N G d\S).card=1 := by
    have h := card_sdiff_add_card_inter (N G d) S
    rw [show (N G d∩S).card=8 from eight,Repeated86.ns G dd] at h; omega
  have forced (q) (hq : q∈Q) (miss : q∉N G d) : 4≤row G P q := by
    obtain ⟨qr,qs⟩ := mem_sdiff.mp hq
    have k : q∈(A G)ᶜ\(N G d∪S) := mem_sdiff.mpr ⟨Repeated86.lows G o db qr,fun h => (mem_union.mp h).elim miss qs⟩
    have bound := ((SixBlocks86.residual_counts G ht order mass cap six bad d a dd da (.inr eight)).2.2.2.1 q k).2
    have sub : N G q∩(N G d∪S)⊆N G q∩P := by
      intro j hj; obtain ⟨edge,hw⟩ := mem_inter.mp hj
      have no : j∉R := fun jr => neighbor_independent G ht b q j qr jr ((G.mem_neighborFinset _ _).mp edge)
      have inS := (mem_union.mp hw).elim (fun hd => (mem_union.mp (cover hd)).resolve_right no) id
      exact mem_inter.mpr ⟨edge,mem_sdiff.mpr ⟨inS,no⟩⟩
    exact bound.trans (card_le_card sub)
  intro i
  by_cases h : row G P i≤1
  · exact (min_le_left ..).trans h
  have sub : N G i∩Q⊆N G d\S := by
    intro q hq; obtain ⟨hit,mem⟩ := mem_inter.mp hq
    refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp mem).2⟩
    by_contra miss
    have fourQ := forced q mem miss
    have sep : Disjoint (N G i∩P) (N G q∩P) := Finset.disjoint_left.mpr fun j hi hj =>
      neighbor_independent G ht i q j hit (mem_inter.mp hi).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hj).1)
    have fits := card_le_card (show (N G i∩P)∪(N G q∩P)⊆P from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint sep,psize] at fits
    change row G P i+row G P q≤5 at fits
    omega
  exact (min_le_right ..).trans ((card_le_card sub).trans one.le)

/-- A residual high row missing both low vertices forces every vertex to
have at most one neighbour on one of the two exclusive five-sets. -/
private theorem four_overlap_row_separation (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b d : V) (da : G.degree a=9) (db : G.degree b=9) (dd : G.degree d=9)
    (four : (G.neighborFinset a∩G.neighborFinset b).card=4)
    (ia : G.neighborFinset d≠G.neighborFinset a) (ib : G.neighborFinset d≠G.neighborFinset b)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card)
    (cover : G.neighborFinset d⊆G.neighborFinset a∪G.neighborFinset b) :
    let N (v : V) := G.neighborFinset v
    ∀ i,min (N i∩(N a\N b)).card (N i∩(N b\N a)).card≤1 := by
  classical
  have diff : N G a≠N G b := by
    intro eq; change (N G a∩N G b).card=4 at four; rw [eq,inter_self,Repeated86.ns G db] at four; omega
  have iso : N G d∩((N G a∪N G b)∪(C G a∪C G b))ᶜ=∅ :=
    eq_empty_iff_forall_notMem.mpr fun j hj => mem_compl.mp (mem_inter.mp hj).2 (mem_union_left _ (cover (mem_inter.mp hj).1))
  rcases Repeated86.isolated_high_overlaps G sat order mass cap six bad a b d da db dd diff ia ib ta tb iso with h|h
  · exact close_row_separation G sat.prop order mass cap six bad a b d da db dd four h.1 cover
  · have swap : row G (N G a) b=4 := by simpa only [row,N,inter_comm] using four
    intro N i
    have rev := close_row_separation G sat.prop order mass cap six bad b a d db da dd swap h.1 (union_comm (OneFour86.N G a) (OneFour86.N G b) ▸ cover) i
    simpa only [min_comm] using rev

private theorem prescribed_rows (P Q U : Finset V) (pq : Disjoint P Q) (sep : Disjoint (P∪Q) U)
    (ip : Independent G P) (iq : Independent G Q) :
    ∃ c : V → Bool, lossOn G ((P∪Q)∪U) c ≤
      lossOn G U c+2*(∑ i∈U,min (row G P i) (row G Q i)) ∧
      ∀ i∈U,c i=decide (row G P i≤row G Q i) := by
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
  refine ⟨c,?_,fun i hi => by simp [c,hi]⟩
  rw [loss_on_union G _ _ sep,loss_on_union G _ _ pq,zero P ip,zero Q iq,
    sum_eq_zero cross,sum_congr rfl mix]
  omega

private theorem opposite_rows {P Q : Finset V} {i j : V} (f : V → Bool)
    (fi : f i=decide (row G P i≤row G Q i)) (fj : f j=decide (row G P j≤row G Q j))
    (ci : min (row G P i) (row G Q i)≤1) (cj : min (row G P j) (row G Q j)≤1)
    (p : row G P i+row G P j=5) (q : row G Q i+row G Q j=5) : f i≠f j := by
  rw [fi,fj]
  by_cases a : row G P i≤row G Q i <;> by_cases b : row G P j≤row G Q j <;>
    simp [a,b] <;> omega

private theorem complement_low (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (six : (A G).card=6) {c x : V} (cx : G.Adj c x) (dc : G.degree c=9) (dx : G.degree x=8)
    (lc : N G c⊆(A G)ᶜ) (single : N G x∩A G={c}) :
    (A G)ᶜ⊆N G c∪N G x := by
  classical
  let B := N G x\A G
  have sub : B⊆(A G)ᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have dis : Disjoint (N G c) (N G x) := Finset.disjoint_left.mpr fun j a b =>
    neighbor_independent G ht c x j ((G.mem_neighborFinset _ _).mpr cx) a ((G.mem_neighborFinset _ _).mp b)
  have size := card_sdiff_add_card_inter (N G x) (A G)
  rw [single,card_singleton,show (N G x).card=8 from (G.card_neighborFinset_eq_degree _).trans dx] at size
  have all : N G c∪B=(A G)ᶜ := eq_of_subset_of_card_le (union_subset lc sub) (by
    rw [card_union_of_disjoint (dis.mono_right sdiff_subset),card_compl,order,six,Repeated86.ns G dc]
    omega)
  exact all ▸ union_subset_union (Subset.rfl) sdiff_subset

/- The only potential monochromatic edge left inside the six high and
two low vertices has endpoint y: c and x receive opposite colours. -/
omit [Fintype V] in
private theorem inside_loss (B : Finset V) (f : V → Bool) {c x y : V} (hi : Independent G B)
    (hx : x∉B) (hy : y∉B) (ne : x≠y) (col : f c≠f x)
    (only : ∀ j∈B,(G.Adj x j ∨ G.Adj y j) → j=c) :
    lossOn G (({x,y} : Finset V)∪B) f≤2 := by
  classical
  let T := insert x B
  have zero : lossOn G T f=0 := by
    apply sum_eq_zero; intro i him; apply sum_eq_zero; intro j hjm
    rcases mem_insert.mp him with rfl|ib <;> rcases mem_insert.mp hjm with rfl|jb
    · simp [mono]
    · by_cases e : G.Adj i j
      · rw [only j jb (.inl e)]; simp [mono,Ne.symm col]
      · simp [mono,e]
    · by_cases e : G.Adj i j
      · rw [only i ib (.inl e.symm)]; simp [mono,col]
      · simp [mono,e]
    · simp [mono,hi i ib j jb]
  let same := T.filter fun j => G.Adj y j ∧ f y=f j
  have one : same.card≤1 := by
    by_cases color : f y=f x
    · have sub : same⊆{x} := by
        intro j hj; obtain ⟨t,e,h⟩ := mem_filter.mp hj
        rcases mem_insert.mp t with rfl|jb
        · simp
        · exact False.elim (col ((only j jb (.inr e)) ▸ h.symm.trans color))
      simpa using card_le_card sub
    · have sub : same⊆{c} := by
        intro j hj; obtain ⟨t,e,h⟩ := mem_filter.mp hj
        rcases mem_insert.mp t with rfl|jb
        · exact False.elim (color h)
        · exact mem_singleton.mpr (only j jb (.inr e))
      simpa using card_le_card sub
  have outside : y∉T := by simp [T,Ne.symm ne,hy]
  have sep : Disjoint T {y} := Finset.disjoint_left.mpr fun _ h m => outside (mem_singleton.mp m ▸ h)
  have set : ({x,y} : Finset V)∪B=T∪{y} := by ext; simp [T]
  have singleton : lossOn G {y} f=0 := by simp [lossOn,mono]
  have tally : (∑ j∈T,mono G f y j)=same.card := by simp [same,mono]
  rw [set,loss_on_union G _ _ sep,zero,singleton,sum_singleton,tally]
  omega

set_option maxHeartbeats 900000 in
/-- At four-point overlap, if even one of the other high neighbourhoods lies
in the union of the two repeated neighbourhoods, a 17-edge cut exists. -/
theorem four_overlap_one_covered_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (a b d : V) (da : G.degree a=9) (db : G.degree b=9) (dd : G.degree d=9)
    (four : (G.neighborFinset a∩G.neighborFinset b).card=4)
    (ia : G.neighborFinset d≠G.neighborFinset a) (ib : G.neighborFinset d≠G.neighborFinset b)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card)
    (cover : G.neighborFinset d⊆G.neighborFinset a∪G.neighborFinset b) :
    ∃ f : V → Bool,lossOn G univ f≤34 := by
  classical
  by_contra bad
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  let S := N G a
  let R := N G b
  let W := S∪R
  let P := S\R
  let Q := R\S
  let F := S∩R
  let K := D G a b
  let E := A G\(C G a∪C G b)
  let U := K∪A G
  let cost (i : V) := min (row G P i) (row G Q i)
  have diff : S≠R := by
    intro e; change (S∩R).card=4 at four; rw [e,inter_self,Repeated86.ns G db] at four; omega
  have swap : (R∩S).card=4 := by simpa only [inter_comm] using four
  have wl : W⊆(A G)ᶜ := union_subset (Repeated86.lows G o da) (Repeated86.lows G o db)
  have side : P∪Q⊆W := union_subset_union sdiff_subset sdiff_subset
  have lpq := subset_trans side wl
  have de : d∈E := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,dd⟩,fun h =>
    (mem_union.mp h).elim (fun t => ia (mem_filter.mp t).2) (fun t => ib (mem_filter.mp t).2)⟩
  have e2 : E.card=2 := (Repeated86.other_cost G o da db diff ta tb).1
  have missing : ¬(N G d∩K).Nonempty := fun ⟨j,hj⟩ => (mem_sdiff.mp (mem_inter.mp hj).2).2 (cover (mem_inter.mp hj).1)
  have dk := Repeated86.isolated_forces_degree G o sat da db dd diff ia ib ta tb missing
  have k2 : K.card=2 := by
    have sz := Repeated86.rem_size G o da db; change K.card+2=(S∩R).card at sz
    rw [four] at sz; omega
  have notall : ¬∀ j∈A G,N G j⊆W := by
    intro all
    exact bad (DoubleFour86.repeated_cover_cut G sat order mass cap six a b da db diff ta tb
      (fun j dj => all j (mem_filter.mpr ⟨mem_univ _,dj⟩)))
  obtain ⟨c,hc,no⟩ : ∃ j∈A G,¬N G j⊆W := by simpa only [not_forall,exists_prop] using notall
  obtain ⟨x,hit,xout⟩ := Finset.not_subset.mp no
  have cx := (G.mem_neighborFinset _ _).mp hit
  have dc := Repeated86.deg G hc
  have xk : x∈K := mem_sdiff.mpr ⟨Repeated86.lows G o dc hit,xout⟩
  have off (j : V) (hj : j∈A G) (out : j∉E) : N G j⊆W := by
    have cl : j∈C G a∪C G b := by by_contra h; exact out (mem_sdiff.mpr ⟨hj,h⟩)
    rcases mem_union.mp cl with h|h
    · exact (mem_filter.mp h).2 ▸ (show N G a⊆W from subset_union_left)
    · exact (mem_filter.mp h).2 ▸ (show N G b⊆W from subset_union_right)
  have ce : c∈E := by by_contra h; exact no (off c hc h)
  have cn : c≠d := by intro h; exact no (h ▸ cover)
  have ees : E={c,d} := (eq_of_subset_of_card_le (insert_subset ce (singleton_subset_iff.mpr de)) (by simp [cn,e2])).symm
  have only (j) (hj : j∈A G) (z) (zk : z∈K) (adj : G.Adj z j) : j=c := by
    have edge := (G.mem_neighborFinset _ _).mpr adj.symm
    have out := (mem_sdiff.mp zk).2
    by_cases h : j∈E
    · rw [ees] at h; rcases mem_insert.mp h with eq|jd
      · exact eq
      · exact False.elim (out (cover (mem_singleton.mp jd ▸ edge)))
    · exact False.elim (out (off j hj h edge))
  have single : N G x∩A G={c} := by
    ext j; simp only [mem_inter,mem_singleton]
    exact ⟨fun ⟨e,hi⟩ => only j hi x xk ((G.mem_neighborFinset _ _).mp e),fun h => h ▸ ⟨(G.mem_neighborFinset _ _).mpr cx.symm,hc⟩⟩
  have allLow := complement_low G sat.prop order six cx dc (dk x xk) (Repeated86.lows G o dc) single
  have erase : (K.erase x).card=1 := by rw [card_erase_of_mem xk,k2]
  obtain ⟨y,ys⟩ := card_eq_one.mp erase
  have set : K={x,y} := by rw [←insert_erase xk,ys]
  have yk : y∈K := set ▸ by simp
  have ne : x≠y := by intro eq; rw [set,eq] at k2; simp at k2
  have ind (v : V) : Independent G (N G v) := fun i hi j hj => neighbor_independent G sat.prop v i j hi hj
  have sepCX : Disjoint (N G c) (N G x) := Finset.disjoint_left.mpr fun _ h k =>
    ind c x hit _ h ((G.mem_neighborFinset _ _).mp k)
  have count (T : Finset V) (sub : T⊆(A G)ᶜ) (five : T.card=5) : row G T c+row G T x=5 := by
    have h : (N G c∩T)∪(N G x∩T)=T := by
      rw [←union_inter_distrib_right,inter_eq_right.mpr (subset_trans sub allLow)]
    change (N G c∩T).card+(N G x∩T).card=5
    rw [←card_union_of_disjoint (sepCX.mono inter_subset_left inter_subset_left),h,five]
  have p5 : P.card=5 := by
    have t := card_sdiff_add_card_inter S R; rw [four,show S.card=9 from Repeated86.ns G da] at t
    change (S\R).card=5; omega
  have q5 : Q.card=5 := by
    have t := card_sdiff_add_card_inter R S; rw [swap,show R.card=9 from Repeated86.ns G db] at t
    change (R\S).card=5; omega
  have small : ∀ i,cost i≤1 := four_overlap_row_separation G sat order mass cap six bad a b d da db dd four ia ib ta tb cover
  have hcost (j) (hj : j∈A G) (out : j∉E) : cost j=0 := by
    have cl : j∈C G a∪C G b := by by_contra h; exact out (mem_sdiff.mpr ⟨hj,h⟩)
    rcases mem_union.mp cl with h|h
    · have hrow : N G j=S := (mem_filter.mp h).2
      have z : N G j∩Q=∅ := by
        rw [hrow]; exact disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u)
      simp [cost,row,z]
    · have hrow : N G j=R := (mem_filter.mp h).2
      have z : N G j∩P=∅ := by
        rw [hrow]; exact disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u)
      simp [cost,row,z]
  have costE := sum_le_sum (s:=E) (fun i _ => small i)
  rw [sum_subset (show E⊆A G from sdiff_subset) hcost,sum_const,Nat.nsmul_eq_mul,e2] at costE
  have costK := sum_le_sum (s:=K) (fun i _ => small i)
  rw [sum_const,Nat.nsmul_eq_mul,k2] at costK
  have ka : Disjoint K (A G) := Finset.disjoint_left.mpr fun _ hk => mem_compl.mp (mem_sdiff.mp hk).1
  have cheap : (∑ i∈U,cost i)≤4 := by dsimp only [U]; rw [sum_union ka]; omega
  have pq : Disjoint P Q := Finset.disjoint_left.mpr fun _ p q => (mem_sdiff.mp p).2 (mem_sdiff.mp q).1
  have su : Disjoint (P∪Q) U := Finset.disjoint_left.mpr fun _ h k => (mem_union.mp k).elim
    (fun zk => (mem_sdiff.mp zk).2 (side h)) (mem_compl.mp (lpq h))
  obtain ⟨f,bound,colors⟩ := prescribed_rows G P Q U pq su
    (fun i hi j hj => ind a i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1)
    (fun i hi j hj => ind b i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1)
  have opp := opposite_rows G f (colors c (mem_union_right _ hc)) (colors x (mem_union_left _ xk))
    (small c) (small x) (count P (subset_trans subset_union_left lpq) p5) (count Q (subset_trans subset_union_right lpq) q5)
  have iv := inside_loss G (A G) f (obstruction_profile G sat.prop order cap bad).1
    (mem_compl.mp (mem_sdiff.mp xk).1) (mem_compl.mp (mem_sdiff.mp yk).1) ne opp
    (fun j hj h => h.elim (only j hj x xk) (only j hj y yk))
  change lossOn G ((P∪Q)∪U) f≤lossOn G U f+2*(∑ i∈U,cost i) at bound
  have vu : lossOn G U f≤2 := by dsimp only [U]; rwa [set]
  have base : lossOn G ((P∪Q)∪U) f≤10 := by omega
  have unionF : ((P∪Q)∪U)∪F=univ := by
    ext i; simp only [P,Q,U,F,K,D,S,R,mem_univ,iff_true,mem_union,mem_inter,mem_sdiff,mem_compl]; tauto
  have sepF : Disjoint ((P∪Q)∪U) F := by
    apply Finset.disjoint_left.mpr; intro i hi hf
    obtain ⟨hs,hr⟩ := mem_inter.mp hf
    rcases mem_union.mp hi with h|h
    · exact (mem_union.mp h).elim (fun hp => (mem_sdiff.mp hp).2 hr) (fun hq => (mem_sdiff.mp hq).2 hs)
    · exact (mem_union.mp h).elim (fun hk => (mem_sdiff.mp hk).2 (mem_union_left _ hs)) (mem_compl.mp (wl (mem_union_left _ hs)))
  have u8 : U.card=8 := by dsimp only [U]; rw [card_union_of_disjoint ka,k2,six]
  have df (v) (hv : v∈F) : G.degree v≤7 := by
    have sub : N G v⊆U := by
      intro j hj
      by_cases h : j∈A G
      · exact mem_union_right _ h
      have e := (G.mem_neighborFinset _ _).mp hj
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_compl.mpr h,fun w => (mem_union.mp w).elim
        (fun s => ind a v (mem_inter.mp hv).1 j s e) (fun r => ind b v (mem_inter.mp hv).2 j r e)⟩)
    have strict : N G v≠U := by
      intro eq
      exact ind v c (eq ▸ mem_union_right _ hc) x (eq ▸ mem_union_left _ xk) cx
    have lt := card_lt_card (ssubset_of_subset_of_ne sub strict)
    rw [u8,show (N G v).card=G.degree v from G.card_neighborFinset_eq_degree _] at lt
    omega
  have extcost := sum_le_sum (s:=F) (fun v hv => show 2*(G.degree v/2)≤6 by have := df v hv; omega)
  rw [sum_const,Nat.nsmul_eq_mul,show F.card=4 from four] at extcost
  obtain ⟨color,last⟩ := extend_cut G _ F f sepF
  rw [unionF] at last
  exact bad ⟨color,by omega⟩

/-- Each high neighbourhood distinct from two repeated ones must meet their
low complement in a maximal obstruction, for every root overlap. -/
theorem repeated_pair_escape (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b d : V) (da : G.degree a=9) (db : G.degree b=9) (dd : G.degree d=9)
    (diff : G.neighborFinset a≠G.neighborFinset b)
    (ia : G.neighborFinset d≠G.neighborFinset a) (ib : G.neighborFinset d≠G.neighborFinset b)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    ∃ z,G.Adj d z ∧ G.degree z≤8 ∧ ¬G.Adj a z ∧ ¬G.Adj b z := by
  classical
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  have out : ¬N G d⊆N G a∪N G b := by
    intro cover
    rcases Repeated86.repeated_pair_four_or_five G sat.prop order mass cap six bad a b da db diff ta tb with four|five
    · exact bad (four_overlap_one_covered_cut G sat order mass cap six a b d da db dd four ia ib ta tb cover)
    · obtain ⟨z,hz⟩ := Repeated86.five_overlap_hits_remainder G sat order mass cap six bad a b da db five ta tb d
        (mem_filter.mpr ⟨mem_univ _,dd⟩) ia ib
      exact (mem_sdiff.mp (mem_inter.mp hz).2).2 (cover (mem_inter.mp hz).1)
  obtain ⟨z,hz,miss⟩ := Finset.not_subset.mp out
  have low : G.degree z≠9 := fun h => mem_compl.mp (Repeated86.lows G o dd hz) (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact ⟨z,(G.mem_neighborFinset _ _).mp hz,by have := cap z; omega,
    fun e => miss (mem_union_left _ ((G.mem_neighborFinset _ _).mpr e)),
    fun e => miss (mem_union_right _ ((G.mem_neighborFinset _ _).mpr e))⟩

#print axioms close_row_separation
#print axioms four_overlap_one_covered_cut
#print axioms repeated_pair_escape
end Erdos23AdjacentNine.OneFour86
