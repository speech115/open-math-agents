import Double85

/-! Exterior vertices at a singleton with five full-degree and three deficient neighbours. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveAvoid85
open private Independent mask mask_add mask_disjoint neighbor_independent equal_of_neighbor_subset
  maximum_family shift_into transfer volume_union volume_peel loss_by_sides independent_zero
  FiveHighParts.induced_volume from AdjacentNine
open private stable from Residual85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem singleton_trace (t i : V) :
    (mask G {i} t).card = if G.Adj t i then 1 else 0 := by
  classical
  by_cases e : G.Adj t i
  · have h : mask G {i} t = {i} := by ext; simp [mask]; grind
    simp [h,e]
  · have h : mask G {i} t = ∅ := by ext; simp [mask]; grind
    simp [h,e]

private theorem adjacent_pair (ht : G.CliqueFree 3) (mass : G.edgeFinset.card=85)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (A P E : Finset V) (ia : Independent G A) (weight : (∑ a∈A,G.degree a)=61)
    (three : P.card=3) (outside : ∀ t∈E,t∉A)
    (tr : ∀ t∈E,mask G A t⊆P) (non : ∀ t∈E,(mask G A t).Nonempty)
    {i j : V} (hi : i∈E) (hj : j∈E) (edge : G.Adj i j) :
    E={i,j} ∧ G.degree i=7 ∧ G.degree j=7 ∧ mask G A i ∪ mask G A j=P ∧
      lossOn G univ (fun v => decide (v∈(A∪{i})∪{j}))=36 := by
  classical
  have single (t : V) : Independent G {t} := fun a ha b hb => by
    rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.loopless.irrefl _
  have di : Disjoint A {i} := Finset.disjoint_left.mpr fun _ h m => outside i hi (mem_singleton.mp m ▸ h)
  have dj : Disjoint (A∪{i}) {j} := by
    apply Finset.disjoint_left.mpr
    rintro a ha m
    rw [mem_singleton.mp m] at ha
    rcases mem_union.mp ha with h|h
    · exact outside j hj h
    · exact edge.ne (mem_singleton.mp h).symm
  have start := independent_identity G A ia
  rw [mass,weight] at start
  have first := shift_into G A {i} di (single i)
  have second := shift_into G (A∪{i}) {j} dj (single j)
  simp only [sum_singleton,mask_add G j A {i} di,singleton_trace,if_pos edge.symm] at first second
  have disSum {a b : V} (ha : a∈E) (hb : b∈E) (ab : G.Adj a b) :
      (mask G A a).card+(mask G A b).card ≤ 3 := by
    rw [← card_union_of_disjoint (mask_disjoint G ht A ab),← three]
    exact card_le_card (union_subset (tr a ha) (tr b hb))
  have sum := disSum hi hj edge
  have fi := floor i; have fj := floor j
  have fail : 34<lossOn G univ (fun v => decide (v∈(A∪{i})∪{j})) :=
    Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  have tight : lossOn G univ (fun v => decide (v∈(A∪{i})∪{j}))=36 := by omega
  refine ⟨?_,by omega,by omega,?_,tight⟩
  · refine Subset.antisymm ?_ (insert_subset hi (singleton_subset_iff.mpr hj))
    intro t h
    by_contra nt
    have ti : t≠i := fun e => nt (e ▸ mem_insert_self _ _)
    have tj : t≠j := fun e => nt (e ▸ mem_insert_of_mem (mem_singleton_self _))
    have absent : t∉(A∪{i})∪{j} := by simp [outside t h,ti,tj]
    have need := stable G _ tight bad absent (floor t)
    rw [mask_add G t _ _ dj, mask_add G t _ _ di,singleton_trace,singleton_trace] at need
    have bnd := card_le_card (tr t h)
    by_cases it : G.Adj t i
    · have jt : ¬G.Adj t j := fun e => neighbor_independent G ht t i j
        ((G.mem_neighborFinset _ _).mpr it) ((G.mem_neighborFinset _ _).mpr e) edge
      have s := disSum h hi it; have q := card_pos.mpr (non i hi)
      simp only [if_pos it,if_neg jt] at need; omega
    · by_cases jt : G.Adj t j
      · have s := disSum h hj jt; have q := card_pos.mpr (non j hj)
        simp only [if_pos jt,if_neg it] at need; omega
      · simp only [if_neg jt,if_neg it] at need; omega
  · apply eq_of_subset_of_card_le (union_subset (tr i hi) (tr j hj))
    rw [card_union_of_disjoint (mask_disjoint G ht A edge),three]; omega

/-- With five full neighbours the exterior avoidance set is nonempty, and has at
most three vertices. An edge exhausts it and partitions the three low neighbours. -/
theorem five_exterior_profile_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let E := Aᶜ.filter fun z => Disjoint (G.neighborFinset z) (A\P)
    1≤E.card ∧ E.card≤3 ∧
    (∀ i∈E,∀ j∈E,G.Adj i j → E={i,j} ∧ G.degree i=7 ∧ G.degree j=7 ∧
      (G.neighborFinset i∩A)∪(G.neighborFinset j∩A)=P ∧
      lossOn G univ (fun v => decide (v∈(A∪{i})∪{j}))=36) := by
  classical
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A \ P
  let E := Aᶜ.filter fun z => Disjoint (N z) Q
  let B := Q.biUnion N
  let F := univ.filter fun y => ∀ j ∈ Q, y ∈ N j
  have siz : A.card = 8 := (G.card_neighborFinset_eq_degree _).trans dx
  have five : Q.card = 5 := by change (A\P).card = 5; rw [card_sdiff_of_subset inside,siz,three]
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have bound (I : Finset V) (hi : Independent G I) : I.card ≤ 8 :=
    (show G.IsIndepSet I from fun _ ha _ hb _ => hi _ ha _ hb).card_le_indepNum.trans alpha
  have haj := maximum_family G N Q 8 (fun j hj => (G.card_neighborFinset_eq_degree j).trans (full j hj))
    (fun j _ a ha b hb => neighbor_independent G sat.prop j a b ha hb) bound (card_pos.mp (by omega))
  change 16 ≤ B.card + F.card at haj
  have subB : B ⊆ Aᶜ := by
    intro v m
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp m
    exact mem_compl.mpr fun h => ia j (mem_sdiff.mp hj).1 v h ((G.mem_neighborFinset _ _).mp hv)
  have hB := card_le_card subB
  rw [card_compl,siz,order] at hB
  obtain ⟨y,hy,yx⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
  have no : ¬N y ⊆ A := fun h => yx (unique y (equal_of_neighbor_subset G sat h))
  obtain ⟨z,zy,za⟩ := not_subset.mp no
  have ez : z ∈ E := by
    refine mem_filter.mpr ⟨mem_compl.mpr za,Finset.disjoint_left.mpr ?_⟩
    intro j jz jq
    have jy := ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hy).2 j jq)).symm
    exact neighbor_independent G sat.prop y z j zy ((G.mem_neighborFinset _ _).mpr jy) ((G.mem_neighborFinset _ _).mp jz)
  have pos := card_pos.mpr (show E.Nonempty from ⟨z,ez⟩)
  have weight : (∑ j ∈ A, G.degree j) = 61 := by
    have split := sum_sdiff inside (f:=fun j => G.degree j)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at split
    simp only [sum_const,Nat.nsmul_eq_mul,three] at split
    change Q.card * 8 + 3 * 7 = ∑ j ∈ A, G.degree j at split
    omega
  have maskSub (w) (hw : w ∈ E) : N w ∩ A ⊆ P := by
    intro j hj
    by_contra jp
    exact Finset.disjoint_left.mp (mem_filter.mp hw).2 (mem_inter.mp hj).1
      (mem_sdiff.mpr ⟨(mem_inter.mp hj).2,jp⟩)
  have outside (w) (hw : w ∈ E) : w ∉ A := mem_compl.mp (mem_filter.mp hw).1
  have non (z) (ez : z∈E) : (mask G A z).Nonempty := by
    by_contra no
    have ni (j) (ja : j ∈ A) : ¬ G.Adj z j := by
      intro e
      have zj := (G.mem_neighborFinset _ _).mpr e
      exact no ⟨j,mem_inter.mpr ⟨zj,ja⟩⟩
    have ind : Independent G (insert z A) := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · exact G.loopless.irrefl _
      · exact ni _ hb
      · exact fun e => ni _ ha e.symm
      · exact ia _ ha _ hb
    have h := bound _ ind
    rw [card_insert_of_notMem (outside z ez),siz] at h
    omega
  have pair {i j : V} (hi : i∈E) (hj : j∈E) (e : G.Adj i j) := adjacent_pair G sat.prop mass floor bad A P E ia weight three outside maskSub non hi hj e
  refine ⟨pos,?_,fun _ hi _ hj edge => pair hi hj edge⟩
  change E.card≤3
  by_cases ie : Independent G E
  ·
    have iqe : Independent G (Q∪E) := by
      intro i hi j hj
      rcases mem_union.mp hi with iq|ei <;> rcases mem_union.mp hj with jq|ej
      · exact ia _ (mem_sdiff.mp iq).1 _ (mem_sdiff.mp jq).1
      · exact fun e => Finset.disjoint_left.mp (mem_filter.mp ej).2 ((G.mem_neighborFinset _ _).mpr e.symm) iq
      · exact fun e => Finset.disjoint_left.mp (mem_filter.mp ei).2 ((G.mem_neighborFinset _ _).mpr e) jq
      · exact ie _ ei _ ej
    have qe : Disjoint Q E := Finset.disjoint_left.mpr fun _ jq ej => outside _ ej (mem_sdiff.mp jq).1
    have upper := bound _ iqe
    rw [card_union_of_disjoint qe,five] at upper
    omega
  · have witness : ∃ i∈E,∃ j∈E,G.Adj i j := by
      by_contra! no; exact ie no
    obtain ⟨i,hi,j,hj,ij⟩ := witness
    rw [(pair hi hj ij).1,card_pair ij.ne]; decide

#print axioms five_exterior_profile_85

omit [Fintype V] in
private theorem ind_union (S T : Finset V) (hs : Independent G S) (ht : Independent G T)
    (cross : ∀ a∈S,∀ b∈T,¬G.Adj a b) : Independent G (S∪T) := by
  intro a ha b hb
  rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with k|k
  · exact hs _ h _ k
  · exact cross _ h _ k
  · exact fun e => cross _ k _ h e.symm
  · exact ht _ h _ k

/-- The equality case of the six-vertex Mantel bound, with its two parts. -/
private theorem six_square (ht : G.CliqueFree 3) (R : Finset V) (rc : R.card=6)
    (vol : (∑ r∈R,(mask G R r).card)=18) :
    ∃ L⊆R,L.card=3 ∧ Independent G L ∧ Independent G (R\L) ∧
      ∀ a∈R\L,∀ b∈L,G.Adj a b := by
  classical
  obtain ⟨t,_,top⟩ := Finset.exists_max_image R (fun t => (mask G R t).card)
    (card_pos.mp (show 0<R.card by omega))
  let L := mask G R t
  let H := R\L
  have lr : L⊆R := inter_subset_right
  have cov : L∪H=R := union_sdiff_of_subset lr
  have dis : Disjoint L H := sdiff_disjoint.symm
  have sc : H.card=6-L.card := by change (R\L).card=_; rw [card_sdiff_of_subset lr,rc]
  have ind : Independent G L := fun a ha b hb => neighbor_independent G ht t a b
    (mem_inter.mp ha).1 (mem_inter.mp hb).1
  have lim := sum_le_sum (s:=H) (fun z hz => top z (mem_sdiff.mp hz).1)
  change (∑ z∈H,(mask G R z).card)≤∑ _∈H,L.card at lim
  rw [sum_const,Nat.nsmul_eq_mul,sc] at lim
  have peel := volume_peel G L H dis
  rw [cov,vol,independent_zero G L ind,zero_add] at peel
  have peak : L.card=3 ∧ (∑ z∈H,(mask G H z).card)=0 := by
    have six := (card_le_card lr).trans_eq rc
    generalize eq : L.card=n at lim six ⊢
    interval_cases n <;> omega
  have sc3 : H.card=3 := by omega
  have ih : Independent G H := by
    intro a ha b hb edge
    have one := single_le_sum (f:=fun z => (mask G H z).card) (fun _ _ => Nat.zero_le _) ha
    have pos := card_pos.mpr (show (mask G H a).Nonempty from ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,hb⟩⟩)
    omega
  have all := volume_union G L H dis
  rw [cov,vol,peak.2,independent_zero G L ind] at all
  refine ⟨L,lr,peak.1,ind,ih,?_⟩
  intro a ha b hb
  have tail := sum_le_sum (s:=H.erase a) (fun z _ => (card_le_card (show mask G L z⊆L from inter_subset_right)).trans_eq peak.1)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem ha,sc3] at tail
  have add := sum_erase_add H (fun z => (mask G L z).card) ha
  have same : mask G L a=L := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (show b∈mask G L a from same.symm ▸ hb)).1

/-- A three-vertex independent set extends one side of a complete bipartite
six-vertex remainder by at least two vertices. Four common isolates then
give an independent nine-set. -/
private theorem square_extension (ht : G.CliqueFree 3) (P J R : Finset V)
    (pc : P.card=3) (jc : J.card=4) (rc : R.card=6)
    (ip : Independent G P) (ij : Independent G J)
    (pj : Disjoint P J) (pr : Disjoint P R) (jr : Disjoint J R)
    (offP : ∀ j∈J,∀ p∈P,¬G.Adj j p) (offR : ∀ j∈J,∀ r∈R,¬G.Adj j r)
    (vol : (∑ r∈R,(mask G R r).card)=18) (bound : ∀ I,Independent G I → I.card≤8) : False := by
  classical
  obtain ⟨L,lr,lc,il,ih,all⟩ := six_square G ht R rc vol
  let H := R\L
  let U := P.filter fun p => Disjoint (G.neighborFinset p) L
  have up : U⊆P := filter_subset _ _
  have hr : H⊆R := sdiff_subset
  have hc : H.card=3 := by change (R\L).card=_; rw [card_sdiff_of_subset lr,rc,lc]
  have boundSide (A B : Finset V) (aR : A⊆R) (bP : B⊆P) (ac : A.card=3)
      (ia : Independent G A) (cross : ∀ b∈B,∀ a∈A,¬G.Adj b a) : B.card≤1 := by
    have ib : Independent G B := fun i hi j hj => ip _ (bP hi) _ (bP hj)
    have both := ind_union G B A ib ia cross
    have last := ind_union G J (B∪A) ij both (fun j hj i hi =>
      (mem_union.mp hi).elim (fun h => offP _ hj _ (bP h)) (fun h => offR _ hj _ (aR h)))
    have ba : Disjoint B A := pr.mono bP aR
    have jba : Disjoint J (B∪A) := Finset.disjoint_union_right.mpr
      ⟨pj.symm.mono_right bP,jr.mono_right aR⟩
    have bnd := bound _ last
    rw [card_union_of_disjoint jba,card_union_of_disjoint ba,jc,ac] at bnd
    omega
  have first := boundSide L U lr up lc il (fun p hp q hq e =>
    Finset.disjoint_left.mp (mem_filter.mp hp).2 ((G.mem_neighborFinset _ _).mpr e) hq)
  have second := boundSide H (P\U) hr sdiff_subset hc ih (by
    intro p hp h hh ep
    have nd : ¬ Disjoint (G.neighborFinset p) L := fun d =>
      (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,d⟩)
    obtain ⟨q,qn,ql⟩ := Finset.not_disjoint_iff.mp nd
    exact neighbor_independent G ht p h q ((G.mem_neighborFinset _ _).mpr ep) qn (all _ hh _ ql))
  rw [card_sdiff_of_subset up,pc] at second
  omega

/-- A unique neighbourhood with three low neighbours in a putative obstruction
has exactly one or two exterior vertices avoiding its five high neighbours. -/
theorem one_or_two_exterior_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let E := Aᶜ.filter fun z => Disjoint (G.neighborFinset z) (A\P)
    E.card=1 ∨ E.card=2 := by
  classical
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A \ P
  let E := Aᶜ.filter fun z => Disjoint (N z) Q
  let B := Q.biUnion N
  let F := univ.filter fun y => ∀ j ∈ Q, y ∈ N j
  have siz : A.card = 8 := (G.card_neighborFinset_eq_degree _).trans dx
  have five : Q.card = 5 := by change (A\P).card = 5; rw [card_sdiff_of_subset inside,siz,three]
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have bound (I : Finset V) (hi : Independent G I) : I.card ≤ 8 :=
    (show G.IsIndepSet I from fun _ ha _ hb _ => hi _ ha _ hb).card_le_indepNum.trans alpha
  have haj := maximum_family G N Q 8 (fun j hj => (G.card_neighborFinset_eq_degree j).trans (full j hj))
    (fun j _ a ha b hb => neighbor_independent G sat.prop j a b ha hb) bound (card_pos.mp (by omega))
  change 16 ≤ B.card + F.card at haj
  have subB : B ⊆ Aᶜ := by
    intro v m
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp m
    exact mem_compl.mpr fun h => ia j (mem_sdiff.mp hj).1 v h ((G.mem_neighborFinset _ _).mp hv)
  have hB := card_le_card subB
  rw [card_compl,siz,order] at hB
  have weight : (∑ j ∈ A, G.degree j) = 61 := by
    have split := sum_sdiff inside (f:=fun j => G.degree j)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at split
    simp only [sum_const,Nat.nsmul_eq_mul,three] at split
    change Q.card * 8 + 3 * 7 = ∑ j ∈ A, G.degree j at split
    omega
  have maskSub (w) (hw : w ∈ E) : N w ∩ A ⊆ P := by
    intro j hj
    by_contra jp
    exact Finset.disjoint_left.mp (mem_filter.mp hw).2 (mem_inter.mp hj).1
      (mem_sdiff.mpr ⟨(mem_inter.mp hj).2,jp⟩)
  have outside (w) (hw : w ∈ E) : w ∉ A := mem_compl.mp (mem_filter.mp hw).1
  have profile := five_exterior_profile_85 G sat order mass cap floor x dx unique P inside three low full bad
  change E.card=1 ∨ E.card=2
  have pos : 1≤E.card := profile.1
  have upper : E.card≤3 := profile.2.1
  by_contra no
  have ec : E.card=3 := by omega
  have ie : Independent G E := by
    intro i hi j hj edge
    have eq : E={i,j} := (profile.2.2 i hi j hj edge).1
    rw [eq,card_pair edge.ne] at ec; contradiction
  let Y := F.erase x
  have xF : x ∈ F := mem_filter.mpr ⟨mem_univ _,fun j hj =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hj).1).symm⟩
  have be : E = Aᶜ\B := by
    change (Aᶜ.filter fun z => Disjoint (N z) Q) = Aᶜ\B
    ext t
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨h,d⟩
      refine ⟨h,fun hb => ?_⟩
      obtain ⟨j,jq,tj⟩ := mem_biUnion.mp hb
      exact Finset.disjoint_left.mp d ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp tj).symm) jq
    · rintro ⟨h,d⟩
      exact ⟨h,Finset.disjoint_left.mpr fun j jt jq => d (mem_biUnion.mpr
        ⟨j,jq,(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jt).symm⟩)⟩
  have total := congrArg Finset.card be
  rw [card_sdiff_of_subset subB,card_compl,siz,order] at total
  have yc : 1+E.card ≤ Y.card := by change _ ≤ (F.erase x).card; rw [card_erase_of_mem xF]; omega
  have qy (v) (hv : v∈Y) : Q⊆N v := fun j hj =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp (mem_of_mem_erase hv)).2 j hj)).symm
  obtain ⟨q0,q0m⟩ := card_pos.mp (show 0<Q.card by omega)
  have yout (v) (hv : v∈Y) : v∉A := fun va =>
    ia v va q0 (mem_sdiff.mp q0m).1 ((G.mem_neighborFinset _ _).mp (qy v hv q0m))
  have toE (v) (hv : v∈Y) {t} (ht : t ∈ N v) (ta : t∉A) : t∈E := by
    refine mem_filter.mpr ⟨mem_compl.mpr ta,Finset.disjoint_left.mpr ?_⟩
    intro j jt jq
    exact neighbor_independent G sat.prop v t j ht (qy v hv jq) ((G.mem_neighborFinset _ _).mp jt)
  have sees (v) (hv : v∈Y) : (mask G E v).Nonempty := by
    obtain ⟨t,tv,ta⟩ := not_subset.mp (show ¬ N v ⊆ A from fun sub =>
      ne_of_mem_erase hv (unique v (equal_of_neighbor_subset G sat sub)))
    exact ⟨t,mem_inter.mpr ⟨tv,toE v hv tv ta⟩⟩
  obtain ⟨J,jY,jc⟩ := exists_subset_card_eq (show 4≤Y.card by omega)
  let S := A∪E
  let K := insert x J
  let R := Sᶜ\K
  have ae : Disjoint A E := Finset.disjoint_left.mpr fun _ h e => outside _ e h
  have xc : x∉J := fun h => ne_of_mem_erase (jY h) rfl
  have kc : K.card=5 := by change (insert x J).card=5; rw [card_insert_of_notMem xc,jc]
  have outs (v) (vf : v∈F) : v∉S := by
    have vq := (mem_filter.mp vf).2 q0 q0m
    have qv := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vq).symm
    intro h
    rcases mem_union.mp h with va|ve
    · exact ia _ va _ (mem_sdiff.mp q0m).1 ((G.mem_neighborFinset _ _).mp vq).symm
    · exact Finset.disjoint_left.mp (mem_filter.mp ve).2 qv q0m
  have ks : K⊆Sᶜ := by
    intro v hv
    exact mem_compl.mpr (outs v ((mem_insert.mp hv).elim (fun h => h ▸ xF)
      (fun vj => mem_of_mem_erase (jY vj))))
  have inS (v) (vk : v∈K) : N v⊆S := by
    intro t tv
    rcases mem_insert.mp vk with h|vj
    · subst v; exact mem_union_left _ tv
    · by_cases ta : t∈A
      · exact mem_union_left _ ta
      · exact mem_union_right _ (toE v (jY vj) tv ta)
  have sc : S.card=11 := by change (A∪E).card=11; rw [card_union_of_disjoint ae,siz,ec]
  have rc : R.card=6 := by change (Sᶜ\K).card=6; rw [card_sdiff_of_subset ks,card_compl,sc,order,kc]
  have off (v) (vk : v∈K) : (mask G Sᶜ v).card=0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun t m =>
      mem_compl.mp (mem_inter.mp m).2 (inS v vk (mem_inter.mp m).1)
  have peel := volume_peel G R K (Finset.disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m)
  have cover : R∪K=Sᶜ := sdiff_union_of_subset ks
  rw [cover,sum_congr rfl off,sum_const_zero] at peel
  have tr : (G.induce (R : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr sat.prop.cliqueFreeOn
  have mantel := tr.card_edgeFinset_le
  have rOrder : Fintype.card (R : Set V)=6 := (Fintype.card_coe R).trans rc
  simp only [rOrder] at mantel
  change (G.induce (R : Set V)).edgeFinset.card ≤ 9 at mantel
  have vr := FiveHighParts.induced_volume G R
  change (∑ r∈R,(mask G R r).card)=2*(G.induce (R : Set V)).edgeFinset.card at vr
  have cost : 34<lossOn G univ (fun v => decide (v∈S)) := Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  have loss := loss_by_sides G S
  have volS := volume_union G A E ae
  rw [independent_zero G A ia,independent_zero G E ie,zero_add,zero_add] at volS
  change (∑ t∈S,(mask G S t).card)=2*(∑ e∈E,(mask G A e).card) at volS
  have count := transfer G A E ae ia ie
  change lossOn G univ (fun v => decide (v∈S)) + 2*((∑ p∈A,G.degree p)+∑ e∈E,G.degree e) =
    2*G.edgeFinset.card+4*∑ e∈E,(mask G A e).card at count
  rw [weight,mass] at count
  have ecap := sum_le_sum (s:=E) (fun e _ => cap e)
  rw [sum_const,Nat.nsmul_eq_mul,ec] at ecap
  have fullR : (∑ r∈R,(mask G R r).card)=18 := by omega
  have totalE : (∑ e∈E,(mask G A e).card)=9 := by omega
  have allP (e) (he : e∈E) : mask G A e=P := by
    apply eq_of_subset_of_card_le (maskSub e he)
    have lim := sum_le_sum (s:=E.erase e) (fun z hz => (card_le_card (maskSub z (mem_of_mem_erase hz))).trans_eq three)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem he,ec] at lim
    change (∑ z∈E.erase e,(mask G A z).card) ≤ _ at lim
    change P.card ≤ (mask G A e).card
    have add := sum_erase_add E (fun z => (mask G A z).card) he
    omega
  have offP (j) (hj : j∈J) (p) (hp : p∈P) : ¬G.Adj j p := by
    obtain ⟨e,he⟩ := sees j (jY hj)
    have hit : p∈mask G A e := (allP e (mem_inter.mp he).2).symm ▸ hp
    exact fun edge => neighbor_independent G sat.prop j e p (mem_inter.mp he).1
      ((G.mem_neighborFinset _ _).mpr edge) ((G.mem_neighborFinset _ _).mp (mem_inter.mp hit).1)
  have offR (j) (hj : j∈J) (r) (hr : r∈R) : ¬G.Adj j r := fun edge =>
    mem_compl.mp (mem_sdiff.mp hr).1 (inS j (mem_insert_of_mem hj) ((G.mem_neighborFinset _ _).mpr edge))
  apply square_extension G sat.prop P J R three jc rc
    (fun a ha b hb => ia _ (inside ha) _ (inside hb)) _ _ _ _ offP offR fullR bound
  · exact fun a ha b hb => neighbor_independent G sat.prop q0 a b
      ((mem_filter.mp (mem_of_mem_erase (jY ha))).2 q0 q0m) ((mem_filter.mp (mem_of_mem_erase (jY hb))).2 q0 q0m)
  · exact Finset.disjoint_left.mpr fun p hp h => yout p (jY h) (inside hp)
  · exact Finset.disjoint_left.mpr fun p hp h => mem_compl.mp (mem_sdiff.mp h).1 (mem_union_left _ (inside hp))
  · exact Finset.disjoint_left.mpr fun j hj h => (mem_sdiff.mp h).2 (mem_insert_of_mem hj)

#print axioms one_or_two_exterior_85

end Erdos23AdjacentNine.FiveAvoid85
