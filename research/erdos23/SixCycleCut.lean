import SixFringe

/-! A six-cycle outside the neighbourhoods of adjacent roots. Each of the
three opposite nonedges needs a common neighbour. These witnesses use up
enough attachment capacity to contradict the ambient degree budget. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixCycleCut
open private mask mask_add mask_disjoint internal_sum Independent neighbor_independent
  volume_union independent_zero loss_by_sides FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def n (S : Finset V) (x : V) := (mask G S x).card
private noncomputable def mixed (P Q : Finset V) (x : V) : ℕ :=
  if 0<n G P x ∧ 0<n G Q x then 1 else 0
private noncomputable def score (X P : Finset V) := ∑ x∈X,n G P x
private theorem symmetry (X P : Finset V) : score G X P=score G P X := internal_sum G X P

private theorem cut_bound (A B P Q : Finset V) (ab : Disjoint A B) (pq : Disjoint P Q)
    (sep : Disjoint (A∪B) (P∪Q)) (whole : (A∪B)∪(P∪Q)=univ)
    (ia : Independent G A) (ib : Independent G B) (ip : Independent G P) (iq : Independent G Q)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : 18≤score G A P+score G B Q := by
  classical
  have ap : Disjoint A P := sep.mono (subset_union_left ..) (subset_union_left ..)
  have bq : Disjoint B Q := sep.mono (subset_union_right ..) (subset_union_right ..)
  have other : (A∪P)ᶜ=B∪Q := by
    ext x
    have h : x∈(A∪B)∪(P∪Q) := whole ▸ mem_univ x
    have h₁ : x∈A → x∈B → False := fun hx => Finset.disjoint_left.mp ab hx
    have h₂ : x∈P → x∈Q → False := fun hx => Finset.disjoint_left.mp pq hx
    have h₃ : x∈A∪B → x∈P∪Q → False := fun hx => Finset.disjoint_left.mp sep hx
    simp only [mem_union,mem_compl] at *
    tauto
  have h := loss_by_sides G (A∪P)
  rw [other,volume_union G A P ap,volume_union G B Q bq,independent_zero G A ia,
    independent_zero G B ib,independent_zero G P ip,independent_zero G Q iq,
    ←internal_sum G A P,←internal_sum G B Q] at h
  have no : ¬lossOn G univ (fun i => decide (i∈A∪P))≤34 := fun hc => bad ⟨_,hc⟩
  unfold score n
  omega

omit [Fintype V] in
private theorem nonedge_common (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {a b : V} (ne : a≠b) (no : ¬G.Adj a b) : ∃ x,G.Adj a x ∧ G.Adj b x := by
  classical
  obtain ⟨S,am,bm,ca,cb⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
  have one : S.card=1 := by have h := ca.2; rw [card_insert_of_notMem am] at h; omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp one
  exact ⟨x,ca.1 (by simp) (by simp) (by simpa using am),cb.1 (by simp) (by simp) (by simpa using bm)⟩

-- A vertex meeting both triples meets each in exactly one point.
private theorem thin (ht : G.CliqueFree 3) (P Q : Finset V) (pc : P.card=3)
    (row : ∀ y∈Q,n G P y=2) (x : V) (pos : 0<n G Q x) : n G P x≤1 := by
  classical
  obtain ⟨y,ym⟩ := card_pos.mp pos
  have sep := mask_disjoint G ht P ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have b := card_le_card (union_subset inter_subset_right inter_subset_right : mask G P x∪mask G P y⊆P)
  rw [card_union_of_disjoint sep,pc] at b
  change n G P x+n G P y≤3 at b
  have := row y (mem_inter.mp ym).2
  omega

private theorem witnesses (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (A B P Q : Finset V) (ab : Disjoint A B) (pq : Disjoint P Q)
    (whole : (A∪B)∪(P∪Q)=univ) (pc : P.card=3) (qc : Q.card=3)
    (ip : Independent G P) (iq : Independent G Q)
    (pr : ∀ z∈P,n G Q z=2) (qr : ∀ z∈Q,n G P z=2) :
    3≤(∑ x∈A,mixed G P Q x)+(∑ x∈B,mixed G P Q x) := by
  classical
  let T := (A∪B).filter (fun x => 0<n G P x ∧ 0<n G Q x)
  have cover (p) (pm : p∈P) : 1≤n G T p := by
    have miss : ∃ q∈Q,¬G.Adj p q := by
      by_contra! none
      have eq : mask G Q p=Q := inter_eq_right.mpr fun y ym => (G.mem_neighborFinset _ _).mpr (none y ym)
      have := pr p pm
      simp only [n,eq,qc] at this; omega
    obtain ⟨q,qm,no⟩ := miss
    have ne : p≠q := fun eq => Finset.disjoint_left.mp pq pm (eq ▸ qm)
    obtain ⟨x,px,qx⟩ := nonedge_common G sat ne no
    have hw : x∈(A∪B)∪(P∪Q) := whole ▸ mem_univ _
    have cen : x∈A∪B := (mem_union.mp hw).resolve_right (fun h =>
      (mem_union.mp h).elim (fun m => ip p pm x m px) (fun m => iq q qm x m qx))
    have hit (S : Finset V) (z) (zm : z∈S) (zx : G.Adj z x) : 0<n G S x :=
      card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zx.symm,zm⟩⟩
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr px,
      mem_filter.mpr ⟨cen,hit P p pm px,hit Q q qm qx⟩⟩⟩
  have low := sum_le_sum (s:=P) fun p pm => cover p pm
  have high := sum_le_sum (s:=T) fun x xm => thin G sat.prop P Q pc qr x (mem_filter.mp xm).2.2
  have switch : (∑ p∈P,n G T p)=∑ x∈T,n G P x := internal_sum G P T
  rw [sum_const,pc,Nat.nsmul_eq_mul,switch] at low
  rw [sum_const,Nat.nsmul_eq_mul] at high
  rw [←sum_union ab]
  simp only [mixed,sum_boole,Nat.cast_id]
  change 3≤T.card
  omega

private theorem tariffs : ∀ s t : Fin 11,s.val+t.val=18 → ∀ m : Fin 4, ∃ k l : Fin 4,
    (k.val=0 ∨ 6+3*k.val<t.val+2*(3-m.val)) ∧ (l.val=0 ∨ 6+3*l.val<s.val+2*m.val) ∧
    5≤k.val*(2*s.val-14)+l.val*(2*t.val-14) := by decide

-- A full triple on X excludes every vertex on Y meeting that triple.
-- A mixed vertex on Y contributes one incidence there and needs two
-- additional units when bounding incidences by three per excluded vertex.
private theorem side (ht : G.CliqueFree 3) (cap : ∀ i,G.degree i≤8)
    (X Y P Q : Finset V) (xc : X.card=8) (yc : Y.card=8) (pc : P.card=3) (qc : Q.card=3)
    (xy : Disjoint X Y) (pq : Disjoint P Q) (sep : Disjoint (X∪Y) (P∪Q))
    (whole : (X∪Y)∪(P∪Q)=univ) (ix : Independent G X)
    (pr : ∀ z∈P,n G Q z=2) (qr : ∀ z∈Q,n G P z=2)
    (z : V) (zm : z∈X) (z0 : n G (P∪Q) z=0)
    (s t : ℕ) (xp : score G X P=s) (xq : score G X Q=s)
    (yp : score G Y P=t) (yq : score G Y Q=t) :
    s≤10 ∧ ∀ k : ℕ,(k=0 ∨ 6+3*k<t+2*(∑ y∈Y,mixed G P Q y)) →
      k*(2*s-14)≤∑ x∈X,(8-G.degree x) := by
  classical
  let R := P∪Q
  let T := X.erase z
  let F := T.filter fun x => n G R x=3
  have tc : T.card=7 := by dsimp [T]; rw [card_erase_of_mem zm,xc]
  have split (x) : n G R x=n G P x+n G Q x := mask_add G x P Q pq
  have profile (x) : n G R x≤3 ∧ (n G R x=3 → n G P x=3 ∨ n G Q x=3) := by
    have p : n G P x≤3 := pc ▸ card_le_card inter_subset_right
    have q : n G Q x≤3 := qc ▸ card_le_card inter_subset_right
    have hp := thin G ht P Q pc qr x
    have hq := thin G ht Q P qc pr x
    rw [split]; omega
  have count := sum_congr (s₁:=X) rfl (fun x _ => split x)
  rw [sum_add_distrib] at count
  change (∑ x∈X,n G R x)=score G X P+score G X Q at count
  have er := sum_erase_add (s:=X) (fun x => n G R x) zm
  change (∑ x∈T,n G R x)+n G R z=_ at er
  rw [z0,count,xp,xq] at er
  have low := sum_le_sum (s:=T) (fun x _ => show n G R x≤2+(if n G R x=3 then 1 else 0) by
    have := (profile x).1
    split <;> omega)
  rw [sum_add_distrib,sum_const,tc,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id] at low
  change (∑ x∈T,n G R x)≤7*2+F.card at low
  have fc : F.card≤7 := tc ▸ card_le_card (filter_subset ..)
  refine ⟨by omega,fun k hk => ?_⟩
  have pay (x) (xm : x∈F) : k≤8-G.degree x := by
    rcases hk with rfl|hk
    · omega
    have full := (mem_filter.mp xm).2
    have xs : x∈X := (mem_erase.mp (mem_filter.mp xm).1).2
    have zero : mask G X x=∅ := eq_empty_iff_forall_notMem.mpr fun y ym =>
      ix x xs y (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    have deg := mask_add G x (X∪Y) R sep
    rw [whole,mask_add G x X Y xy,zero,card_empty] at deg
    change (G.neighborFinset x∩univ).card=0+n G Y x+n G R x at deg
    rw [inter_univ,G.card_neighborFinset_eq_degree,full] at deg
    have holes := card_sdiff_add_card_inter Y (G.neighborFinset x)
    rw [yc,inter_comm Y] at holes
    change (Y\G.neighborFinset x).card+n G Y x=8 at holes
    have blocked (B : Finset V) (bc : B.card=3) (hit : n G B x=3) (amount : score G Y B=t)
        (bound : ∀ y,n G B y+2*mixed G P Q y≤3)
        (empty : ∀ y,n G B y=0 → mixed G P Q y=0) :
        t+2*(∑ y∈Y,mixed G P Q y)≤3*(Y\G.neighborFinset x).card := by
      have allB : mask G B x=B := eq_of_subset_of_card_le inter_subset_right (by change B.card≤n G B x; omega)
      have term (y : V) : n G B y+2*mixed G P Q y≤3*(if ¬G.Adj x y then 1 else 0) := by
        by_cases e : G.Adj x y
        · have di := mask_disjoint G ht B e
          rw [allB] at di
          have no : n G B y=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i im =>
            Finset.disjoint_left.mp di (mem_inter.mp im).2 im)
          simp [no,empty y no,e]
        · simpa [e] using bound y
      have h := sum_le_sum (s:=Y) fun y _ => term y
      rw [sum_add_distrib,←mul_sum,←mul_sum,sum_boole,Nat.cast_id] at h
      have eq : Y.filter (fun y => ¬G.Adj x y)=Y\G.neighborFinset x := by ext; simp
      rw [eq] at h
      change score G Y B+_≤_ at h
      rwa [amount] at h
    have bp (y) : n G P y+2*mixed G P Q y≤3 ∧ n G Q y+2*mixed G P Q y≤3 := by
      have a := split y
      have b := (profile y).1
      have p := thin G ht P Q pc qr y
      have q := thin G ht Q P qc pr y
      unfold mixed
      split <;> omega
    have limit : t+2*(∑ y∈Y,mixed G P Q y)≤3*(Y\G.neighborFinset x).card := by
      rcases (profile x).2 full with p|q
      · exact blocked P pc p yp (fun y => (bp y).1) (fun y h => by simp [mixed,h])
      · exact blocked Q qc q yq (fun y => (bp y).2) (fun y h => by simp [mixed,h])
    have := cap x
    omega
  have sum := sum_le_sum (s:=F) fun x xm => pay x xm
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm F.card] at sum
  exact (Nat.mul_le_mul_left k (by omega : 2*s-14≤F.card)).trans
    (sum.trans (sum_le_sum_of_subset (fun x xm => (mem_erase.mp (mem_filter.mp xm).1).2 : F⊆X)))

/-- A two-regular six-vertex residual outside adjacent roots gives a cut
of the entire graph deleting at most seventeen undirected edges. -/
theorem six_cycle_neighbourhood_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (∀ x∈R,(G.neighborFinset x∩R).card=2) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six two
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  have ab : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G sat.prop univ uv
  have acap : A.card≤8 := by simpa [A] using cap u
  have bcap : B.card≤8 := by simpa [B] using cap v
  have size : 22-(A.card+B.card)=6 := by
    change (A∪B)ᶜ.card=6 at six
    simpa only [card_compl,order,card_union_of_disjoint ab] using six
  have ac : A.card=8 := by omega
  have bc : B.card=8 := by omega
  have inside (x) (xm : x∈R) : n G R x=2 := two x xm
  have vol : (∑ x∈R,n G R x)=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
  have twice : 2*(G.induce (R:Set V)).edgeFinset.card=12 := by
    rw [←vol,sum_congr rfl inside,sum_const,six,Nat.nsmul_eq_mul]
  have e : (G.induce (R:Set V)).edgeFinset.card=6 := by omega
  by_contra bad
  have proper : ∃ c : V → Bool,∀ i∈R,∀ j∈R,G.Adj i j → c i≠c j := by
    by_contra non
    exact bad (SixFringe.six_edge_nonbipartite_cut G sat order mass cap uv six e non)
  have full := SixSeven.bipartite_six_edge_obstruction G sat.prop cap uv six e proper bad
  obtain ⟨c,ok⟩ := proper
  let P := R.filter fun i => c i=true
  let Q := R\P
  have ps : P⊆R := filter_subset ..
  have qs : Q⊆R := sdiff_subset
  have join : P∪Q=R := union_sdiff_of_subset ps
  have pq : Disjoint P Q := disjoint_sdiff
  have sep : Disjoint (A∪B) (P∪Q) := join ▸ disjoint_compl_right
  have allv : (A∪B)∪(P∪Q)=univ := by rw [join]; exact union_compl _
  have ip : Independent G P := fun x xm y ym h => ok x (ps xm) y (ps ym) h
    ((mem_filter.mp xm).2.trans (mem_filter.mp ym).2.symm)
  have falseQ (i) (im : i∈Q) : c i=false := by
    have h := (mem_sdiff.mp im).2
    have r := qs im
    simpa [P,r] using h
  have iq : Independent G Q := fun x xm y ym h => ok x (qs xm) y (qs ym) h ((falseQ x xm).trans (falseQ y ym).symm)
  have row (S T : Finset V) (j : S∪T=R) (st : Disjoint S T) (ind : Independent G S) (x) (xm : x∈S) : n G T x=2 := by
    have zero : mask G S x=∅ := eq_empty_iff_forall_notMem.mpr fun y ym =>
      ind x xm y (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    have h := mask_add G x S T st
    rw [j,zero,card_empty,zero_add] at h
    exact h.symm.trans (inside x (j ▸ mem_union_left T xm))
  have rev : Q∪P=R := (union_comm ..).trans join
  have pr := row P Q join pq ip
  have qr := row Q P rev pq.symm iq
  have bal := symmetry G P Q
  unfold score at bal
  rw [sum_congr rfl pr,sum_congr rfl qr,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at bal
  have six' := card_union_of_disjoint pq
  rw [join,six] at six'
  have pc : P.card=3 := by omega
  have qc : Q.card=3 := by omega
  have central (S : Finset V) (sub : S⊆R) (sc : S.card=3) : score G A S+score G B S=18 := by
    have atX (x) (xm : x∈S) : n G A x+n G B x=6 := by
      have eq := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
      rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B ab] at eq
      change (G.neighborFinset x∩univ).card=n G A x+n G B x+n G R x at eq
      rw [inter_univ,G.card_neighborFinset_eq_degree,(full x (sub xm)).1,inside x (sub xm)] at eq
      omega
    rw [symmetry G A S,symmetry G B S]
    unfold score
    rw [←sum_add_distrib,sum_congr rfl atX,sum_const,sc,Nat.nsmul_eq_mul]
  have psum := central P ps pc
  have qsum := central Q qs qc
  have free (z : V) : Independent G (G.neighborFinset z) := fun x xm y ym => neighbor_independent G sat.prop z x y xm ym
  have b₁ := cut_bound G A B P Q ab pq sep allv (free u) (free v) ip iq bad
  have b₂ := cut_bound G A B Q P ab pq.symm (by rwa [union_comm Q P]) (by rwa [union_comm Q P])
    (free u) (free v) iq ip bad
  let s := score G A P
  let t := score G B P
  have eqA : score G A Q=s := by dsimp [s]; omega
  have eqB : score G B Q=t := by dsimp [t]; omega
  have vm : v∈A := (G.mem_neighborFinset _ _).mpr uv
  have um : u∈B := (G.mem_neighborFinset _ _).mpr uv.symm
  have root (z : V) (h : G.neighborFinset z⊆A∪B) : n G (P∪Q) z=0 := by
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y ym =>
      Finset.disjoint_left.mp sep (h (mem_inter.mp ym).1) (mem_inter.mp ym).2)
  have L := side G sat.prop cap A B P Q ac bc pc qc ab pq sep allv (free u) pr qr v vm
    (root v (subset_union_right ..)) s t rfl eqA rfl eqB
  have K := side G sat.prop cap B A P Q bc ac pc qc ab.symm pq (by rwa [union_comm B A]) (by rwa [union_comm B A])
    (free v) pr qr u um (root u (subset_union_left ..)) t s rfl eqB rfl eqA
  let a := ∑ x∈A,mixed G P Q x
  let b := ∑ x∈B,mixed G P Q x
  have need : 3≤a+b := witnesses G sat A B P Q ab pq allv pc qc ip iq pr qr
  let m := min 3 a
  have ma : m≤a := min_le_right ..
  have mb : 3-m≤b := by dsimp [m]; omega
  have smax := L.1
  have tmax := K.1
  obtain ⟨k,l,kl,ll,price⟩ := tariffs ⟨s,by omega⟩ ⟨t,by omega⟩ psum ⟨m,by dsimp [m]; omega⟩
  have payA := L.2 k.val (kl.imp_right (fun h => by change 6+3*k.val<t+2*b; change 6+3*k.val<t+2*(3-m) at h; omega))
  have payB := K.2 l.val (ll.imp_right (fun h => by change 6+3*l.val<s+2*a; change 6+3*l.val<s+2*m at h; omega))
  have budget := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (subset_univ (A∪B))
  rw [sum_union ab] at budget
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun x _ => Nat.sub_add_cancel (cap x)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  change 5≤k.val*(2*s-14)+l.val*(2*t-14) at price
  omega

#print axioms six_cycle_neighbourhood_cut

-- With no square, every other vertex in the colour class of z uses at
-- most one of z's neighbours. A vertex of degree three would leave
-- room for at most five edges in the six-vertex bipartite graph.
private theorem square_free_regular (R : Finset V) (six : R.card=6)
    (edges : (G.induce (R:Set V)).edgeFinset.card=6) (c : V → Bool)
    (proper : ∀ x∈R,∀ y∈R,G.Adj x y → c x≠c y)
    (nosq : ∀ x∈R,∀ y∈R,x≠y → (mask G R x∩mask G R y).card≤1) :
    ∀ x∈R,n G R x=2 := by
  classical
  have volume : (∑ x∈R,n G R x)=12 := (FiveHighParts.induced_volume G R).trans (by rw [edges])
  have low (z) (zm : z∈R) : n G R z≤2 := by
    by_contra! high
    let P := R.filter fun x => c x=c z
    let Q := R\P
    have ps : P⊆R := filter_subset ..
    have qs : Q⊆R := sdiff_subset
    have split : P∪Q=R := union_sdiff_of_subset ps
    have sep : Disjoint P Q := disjoint_sdiff
    have zp : z∈P := by simp [P,zm]
    have sizes := card_union_of_disjoint sep
    rw [split,six] at sizes
    have neigh (x) (xm : x∈P) : mask G R x⊆Q := by
      intro y ym
      exact mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun h => proper x (ps xm) y (ps h)
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
        ((mem_filter.mp xm).2.trans (mem_filter.mp h).2.symm)⟩
    have insideP (x) (xm : x∈Q) : mask G R x⊆P := by
      intro y ym
      have xr := qs xm
      have yr := (mem_inter.mp ym).2
      have a : c x≠c z := fun e => (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨xr,e⟩)
      have b := proper x xr y yr ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
      exact mem_filter.mpr ⟨yr,by cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all⟩
    have restrict (x : V) (S : Finset V) (sub : S⊆R) (allS : mask G R x⊆S) : n G R x=n G S x := by
      have eq : mask G R x=mask G S x := Subset.antisymm (fun i im => mem_inter.mpr ⟨(mem_inter.mp im).1,allS im⟩)
        (inter_subset_inter_left sub)
      exact congrArg card eq
    have degP := sum_congr (s₁:=P) rfl (fun x xm => restrict x Q qs (neigh x xm))
    have degQ := sum_congr (s₁:=Q) rfl (fun x xm => restrict x P ps (insideP x xm))
    have flip : (∑ x∈Q,n G P x)=∑ x∈P,n G Q x := internal_sum G Q P
    have splitv := sum_union (f:=fun x => n G R x) sep
    rw [split,volume,degP,degQ,flip] at splitv
    have sixP : (∑ x∈P,n G R x)=6 := degP.trans ((show ∀ w : ℕ,12=w+w → w=6 by omega) _ splitv)
    have capQ : n G R z≤Q.card := card_le_card (neigh z zp)
    have row (x) (xm : x∈P.erase z) : n G R x≤1+(Q.card-n G R z) := by
      obtain ⟨ne,xp⟩ := mem_erase.mp xm
      have a := nosq x (ps xp) z zm ne
      have b := card_le_card (sdiff_subset_sdiff_left _ (neigh x xp) : mask G R x\mask G R z ⊆ Q\mask G R z)
      rw [card_sdiff_of_subset (neigh z zp)] at b
      have eq := card_sdiff_add_card_inter (mask G R x) (mask G R z)
      change (mask G R x\mask G R z).card+(mask G R x∩mask G R z).card=n G R x at eq
      change (mask G R x\mask G R z).card≤Q.card-n G R z at b
      omega
    have bound := sum_le_sum (s:=P.erase z) fun x xm => row x xm
    rw [sum_const,card_erase_of_mem zp,Nat.nsmul_eq_mul] at bound
    have count := sum_erase_add (s:=P) (fun x => n G R x) zp
    rw [sixP] at count
    have pos := card_pos.mpr ⟨z,zp⟩
    have pc : P.card≤3 := by omega
    have qc : Q.card≤5 := by omega
    have numeric (p q k : ℕ) (sum : p+q=6) (p0 : 0<p) (lb : 3≤k) (ub : k≤q) :
        k+(p-1)*(1+(q-k))≤5 := by
      have p3 : p≤3 := by omega
      interval_cases p <;> simp_all <;> omega
    have nums := numeric P.card Q.card (n G R z) (by omega) pos high capQ
    omega
  intro x xm
  have small := low x xm
  by_contra no
  have lt := sum_lt_sum (s:=R) (f:=fun i => n G R i) (g:=fun _ => 2) low ⟨x,xm,by omega⟩
  rw [volume,sum_const,six,Nat.nsmul_eq_mul] at lt
  omega

/-- Outside two adjacent roots, a six-vertex residual with at least six
edges must contain a square in any obstruction to the seventeen-edge cut.
The common-neighbour condition expresses square-freeness within R. -/
theorem six_square_free_neighbourhood_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → 6≤(G.induce (R:Set V)).edgeFinset.card →
    (∀ x∈R,∀ y∈R,x≠y → ((G.neighborFinset x∩R)∩(G.neighborFinset y∩R)).card≤1) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six many free
  by_cases seven : 7≤(G.induce (R:Set V)).edgeFinset.card
  · exact SixSeven.six_seven_neighbourhood_cut G sat order (by omega) cap uv six seven
  have e : (G.induce (R:Set V)).edgeFinset.card=6 := by omega
  by_cases proper : ∃ c : V → Bool,∀ x∈R,∀ y∈R,G.Adj x y → c x≠c y
  · obtain ⟨c,h⟩ := proper
    exact six_cycle_neighbourhood_cut G sat order mass cap uv six (square_free_regular G R six e c h free)
  · exact SixFringe.six_edge_nonbipartite_cut G sat order mass cap uv six e proper

#print axioms six_square_free_neighbourhood_cut
end Erdos23AdjacentNine.SixCycleCut
