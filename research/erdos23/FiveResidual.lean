import AdjacentNine

/-! Matchings among the common non-neighbors of adjacent degree-seven vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private star_of_no_matching mask mask_disjoint mask_add Independent neighbor_independent volume_peel independent_zero internal_sum residual_edge_frame from AdjacentNine
open private FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem small_sides_align (C U B P Q : Finset V)
    (orig : U∪B=C) (ub : Disjoint U B) (uc : U.card=6) (bc : B.card=6)
    (iu : Independent G U) (ib : Independent G B)
    (alt : P∪Q=C) (pq : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q)
    (touch : ∀ x∈C,(mask G C x).Nonempty) (pc : P.card≤7) (qc : Q.card≤7) (vol : (∑ x∈U,(mask G C x).card)≠18)
    (endSum : ∀ x∈C,∀ y∈C,G.Adj x y → 6≤(mask G C x).card+(mask G C y).card) :
    P⊆U ∨ P⊆B := by
  classical
  have bounds (S T X Y : Finset V) (st : S∪T=C) (xy : X∪Y=C) (si : Independent G S) (xi : Independent G X)
      (x) (xm : x∈S∩X) : mask G C x⊆T∩Y := by
    intro z zm
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
    have m := (mem_inter.mp zm).2
    exact mem_inter.mpr ⟨(mem_union.mp (st.symm ▸ m)).resolve_left (fun h => si x (mem_inter.mp xm).1 z h adj),
      (mem_union.mp (xy.symm ▸ m)).resolve_left (fun h => xi x (mem_inter.mp xm).2 z h adj)⟩
  let A := U∩P
  let D := B∩Q
  let E := U∩Q
  let H := B∩P
  have ub' : B∪U=C := (union_comm ..).trans orig
  have pq' : Q∪P=C := (union_comm ..).trans alt
  have ad : ∀ x∈A,mask G C x⊆D := bounds U B P Q orig alt iu ip
  have da : ∀ x∈D,mask G C x⊆A := bounds B U Q P ub' pq' ib iq
  have eh : ∀ x∈E,mask G C x⊆H := bounds U B Q P orig pq' iu iq
  have he : ∀ x∈H,mask G C x⊆E := bounds B U P Q ub' alt ib ip
  have inU : U⊆C := orig ▸ subset_union_left
  have inB : B⊆C := orig ▸ subset_union_right
  have inP : P⊆C := alt ▸ subset_union_left
  have unionU : A∪E=U := by change (U∩P)∪(U∩Q)=U; rw [←inter_union_distrib_left,alt,inter_eq_left.mpr inU]
  have unionB : H∪D=B := by change (B∩P)∪(B∩Q)=B; rw [←inter_union_distrib_left,alt,inter_eq_left.mpr inB]
  have ae : Disjoint A E := pq.mono inter_subset_right inter_subset_right
  have hd : Disjoint H D := pq.mono inter_subset_right inter_subset_right
  have splitU : A.card+E.card=6 := by rw [←card_union_of_disjoint ae,unionU,uc]
  have splitB : H.card+D.card=6 := by rw [←card_union_of_disjoint hd,unionB,bc]
  have localBound (S T : Finset V) (sc : S⊆C) (out : ∀ x∈S,mask G C x⊆T)
      (back : ∀ y∈T,mask G C y⊆S) (x) (xm : x∈S) :
      6≤(mask G C x).card+S.card ∧ (mask G C x).card≤T.card := by
    obtain ⟨y,ym⟩ := touch x (sc xm)
    have g := card_le_card (back y (out x xm ym))
    have h := endSum x (sc xm) y (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    exact ⟨by omega,card_le_card (out x xm)⟩
  by_contra! no
  obtain ⟨a,am,nb⟩ := Finset.not_subset.mp no.2
  obtain ⟨h,hm,nu⟩ := Finset.not_subset.mp no.1
  have aa : a∈A := mem_inter.mpr ⟨(mem_union.mp (orig.symm ▸ inP am)).resolve_right nb,am⟩
  have hh : h∈H := mem_inter.mpr ⟨(mem_union.mp (orig.symm ▸ inP hm)).resolve_left nu,hm⟩
  have l1 := localBound A D (inter_subset_left.trans inU) ad da a aa
  have l2 := localBound H E (inter_subset_left.trans inB) he eh h hh
  have cd : D.card=E.card := by omega
  have ch : H.card=A.card := by omega
  have allA (x) (xm : x∈A) : (mask G C x).card=E.card := by
    have := localBound A D (inter_subset_left.trans inU) ad da x xm; omega
  have allE (x) (xm : x∈E) : (mask G C x).card=A.card := by
    have := localBound E H (inter_subset_left.trans inU) eh he x xm; omega
  -- If both bipartitions cross, the opposite blocks saturate. A new side
  -- would have twice the size of one block. Both sides have size at most
  -- seven, forcing four blocks of three and eighteen edges.
  have pcut : A∪H=P := by change (U∩P)∪(B∩P)=P; rw [←union_inter_distrib_right,orig,inter_eq_right.mpr inP]
  have qcut : E∪D=Q := by change (U∩Q)∪(B∩Q)=Q; rw [←union_inter_distrib_right,orig,inter_eq_right.mpr (show Q⊆C from alt ▸ subset_union_right)]
  have ps := card_union_of_disjoint (ub.mono (show A⊆U from inter_subset_left) (show H⊆B from inter_subset_left))
  have qs := card_union_of_disjoint (ub.mono (show E⊆U from inter_subset_left) (show D⊆B from inter_subset_left))
  rw [pcut] at ps; rw [qcut] at qs
  have a3 : A.card=3 := by omega
  have e3 : E.card=3 := by omega
  apply vol
  rw [←unionU,sum_union ae,sum_congr rfl allA,sum_congr rfl allE,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,a3,e3]

private theorem central_edge_count (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let R : Finset V := {u,v}
    let C := (G.neighborFinset u∪G.neighborFinset v)\R
    (∑ i∈F,(8-G.degree i))=2 →
    F.card=8 ∧ C.card=12 ∧ (∀ i∈C,(mask G C i).card+(mask G F i).card=7) ∧
      (∑ i∈C,(mask G C i).card)=2*(G.induce (F : Set V)).edgeFinset.card+22 := by
  classical
  intro F R C df
  let W := G.neighborFinset u∪G.neighborFinset v
  let D (i : V) := 8-G.degree i
  change (∑ i∈F,D i)=2 at df
  have fc := (adjacent_sevens_window_86 G ht order mass cap uv du dv bad).1
  have wr : R⊆W := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have rc : R.card=2 := card_pair uv.ne
  have wrsplit : R∪C=W := union_sdiff_of_subset wr
  have sep : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have wc : W.card=14 := by change Wᶜ.card=8 at fc; rw [card_compl,order] at fc; have := card_le_univ W; omega
  have cc : C.card=12 := by change (W\R).card=12; rw [card_sdiff_of_subset wr,wc,rc]
  have digits (S : Finset V) : (∑ i∈S,D i)+(∑ i∈S,G.degree i)=S.card*8 := by
    have h := sum_congr (s₁:=S) rfl (fun i _ => show D i+G.degree i=8 from Nat.sub_add_cancel (cap i))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using h
  have allv := digits univ
  rw [G.sum_degrees_eq_twice_card_edges,mass,card_univ,order] at allv
  have dc := sum_add_sum_compl W D
  change (∑ i∈W,D i)+(∑ i∈F,D i)=_ at dc
  rw [df,←wrsplit,sum_union sep,show (∑ i∈R,D i)=2 by
    change (∑ i∈({u,v} : Finset V),D i)=2; rw [sum_pair uv.ne]; simp [D,du,dv]] at dc
  have zero : (∑ i∈C,D i)=0 := by omega
  have high (i) (im : i∈C) : G.degree i=8 := by
    have h := (sum_eq_zero_iff.mp zero) i im; change 8-G.degree i=0 at h; have := cap i; omega
  have ab : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by simpa [mask] using mask_disjoint G ht univ uv
  have one (i) (im : i∈C) : (mask G R i).card=1 := by
    rcases mem_union.mp (mem_sdiff.mp im).1 with a|b
    · have e := ((G.mem_neighborFinset _ _).mp a).symm
      have n : ¬G.Adj i v := fun h => disjoint_left.mp ab a ((G.mem_neighborFinset _ _).mpr h.symm)
      have eq : mask G R i={u} := by ext; simp [mask,R,e,n]
      simp [eq]
    · have e := ((G.mem_neighborFinset _ _).mp b).symm
      have n : ¬G.Adj i u := fun h => disjoint_left.mp ab ((G.mem_neighborFinset _ _).mpr h.symm) b
      have eq : mask G R i={v} := by ext; simp [mask,R,e,n]
      simp [eq]
  have row (i) : (mask G R i).card+(mask G C i).card+(mask G F i).card=G.degree i := by
    rw [←mask_add G i R C sep,wrsplit,←mask_add G i W F (show Disjoint W F from disjoint_compl_right),
      show W∪F=univ from union_compl W]; simp [mask]
  have no (f) (fm : f∈F) : (mask G R f).card=0 := by
    have hu : ¬G.Adj f u := fun h => mem_compl.mp fm (mem_union_left _ ((G.mem_neighborFinset _ _).mpr h.symm))
    have hv : ¬G.Adj f v := fun h => mem_compl.mp fm (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm))
    have eq : mask G R f=∅ := by ext; simp [R,mask,hu,hv]
    simp [eq]
  have fr (f) (fm : f∈F) : (mask G C f).card+(mask G F f).card=G.degree f := by have h := row f; rwa [no f fm,zero_add] at h
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*_ at vol
  have sum := sum_congr (s₁:=F) rfl fr
  rw [sum_add_distrib,vol] at sum
  have fg := digits F
  rw [df,fc] at fg
  have inc : (∑ i∈F,(mask G C i).card)+2*(G.induce (F : Set V)).edgeFinset.card=62 := by omega
  have cr (i) (im : i∈C) : (mask G C i).card+(mask G F i).card=7 := by
    have h := row i; rw [one i im,high i im] at h; omega
  refine ⟨fc,cc,cr,?_⟩
  have cs := sum_congr (s₁:=C) rfl cr
  rw [sum_add_distrib,internal_sum G C F,sum_const,cc,Nat.nsmul_eq_mul] at cs
  omega

private theorem tight_edge_witness (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card≠7 →
    (∑ i∈F,(8-G.degree i))=2 →
    ∀ a∈F,∀ b∈F,∀ g∈F,∀ h∈F,G.Adj a b → G.Adj g h → Disjoint ({a,b}:Finset V) {g,h} →
    ∀ i∈F,∀ j∈F,G.Adj i j →
      ((G.neighborFinset i∩F).card+(8-G.degree i))+((G.neighborFinset j∩F).card+(8-G.degree j))=4 →
      ∃ r,r≠i ∧ r∉G.neighborFinset i ∧ ∀ z∈G.neighborFinset i,¬G.Adj r z := by
  classical
  intro F size df a af b bf g gf h hf ab gh apart
  let N (x : V) := G.neighborFinset x
  let R : Finset V := {u,v}
  let C := (N u∪N v)\R
  let U := (N u).erase v
  let B := (N v).erase u
  let w (x : V) := (mask G F x).card+(8-G.degree x)
  obtain ⟨fc,cc,row,vol⟩ := central_edge_count G ht order mass cap uv du dv bad df
  change F.card=8 at fc; change C.card=12 at cc
  change ∀ z∈C,(mask G C z).card+(mask G F z).card=7 at row
  change (∑ z∈C,(mask G C z).card)=2*(G.induce (F : Set V)).edgeFinset.card+22 at vol
  have core : U∪B=C := by
    ext x
    by_cases xu : x=u
    · subst x; simp [C,R,U,B,N]
    by_cases xv : x=v
    · subst x; simp [C,R,U,B,N]
    simp [C,R,U,B,xu,xv]
  have neighSep : Disjoint (N u) (N v) := by simpa [mask,N] using mask_disjoint G ht univ uv
  have ub : Disjoint U B := neighSep.mono (erase_subset ..) (erase_subset ..)
  have uc : U.card=6 := by change ((N u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have bc : B.card=6 := by change ((N v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  have oi (z t : V) : Independent G ((N z).erase t) :=
    fun x xm y ym => neighbor_independent G ht z x y (mem_erase.mp xm).2 (mem_erase.mp ym).2
  have count := volume_peel G B U ub.symm
  rw [show B∪U=C from (union_comm ..).trans core,independent_zero G B (oi v u),independent_zero G U (oi u v)] at count
  have sideVol : (∑ z∈U,(mask G C z).card)≠18 := by intro eq; apply size; omega
  have miss (x p q : V) (edge : G.Adj p q) : ∃ t∈({p,q}:Finset V),¬G.Adj x t := by
    by_cases xp : G.Adj x p
    · exact ⟨q,by simp,fun xq => neighbor_independent G ht x p q ((G.mem_neighborFinset _ _).mpr xp) ((G.mem_neighborFinset _ _).mpr xq) edge⟩
    · exact ⟨p,by simp,xp⟩
  have touch (x) (xm : x∈C) : (mask G C x).Nonempty := by
    obtain ⟨p,pm,pn⟩ := miss x a b ab
    obtain ⟨q,qm,qn⟩ := miss x g h gh
    have pf : p∈F := (insert_subset af (singleton_subset_iff.mpr bf)) pm
    have qf : q∈F := (insert_subset gf (singleton_subset_iff.mpr hf)) qm
    have ne : p≠q := fun e => disjoint_left.mp apart pm (e ▸ qm)
    have sub : mask G F x⊆F\{p,q} := by
      intro y ym
      refine mem_sdiff.mpr ⟨(mem_inter.mp ym).2,?_⟩
      have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
      simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
      · exact pn e
      · exact qn e
    have n := card_le_card sub
    rw [card_sdiff_of_subset (insert_subset pf (singleton_subset_iff.mpr qf)),card_pair ne,fc] at n
    exact card_pos.mp (by have := row x xm; omega)
  have endSum (x) (xm : x∈C) (y) (ym : y∈C) (xy : G.Adj x y) : 6≤(mask G C x).card+(mask G C y).card := by
    have k := card_le_card (show mask G F x∪mask G F y⊆F from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G ht F xy),fc] at k
    have := row x xm; have := row y ym; omega
  obtain ⟨_,_,parts,fw,minW⟩ := residual_edge_frame G ht order cap uv du dv
  change ∀ f∈F,mask G C f∪mask G F f=N f at parts
  change ∀ f∈F,(mask G C f).card+w f=8 at fw
  intro i im j jm ij eq
  change w i+w j=4 at eq
  let P := mask G C i
  let Q := mask G C j
  have pq : Disjoint P Q := mask_disjoint G ht C ij
  have whole : P∪Q=C := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    change C.card≤(P∪Q).card
    rw [card_union_of_disjoint pq,cc]
    have k : P.card+w i=8 := fw i im; have l : Q.card+w j=8 := fw j jm; omega
  have pi (t : V) : Independent G (mask G C t) := fun x xm y ym => neighbor_independent G ht t x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have short (x) (xm : x∈F) (y) (ym : y∈F) (xy : G.Adj x y) : (mask G C x).card≤7 := by
    have pos : 0<(mask G F x).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ym⟩⟩
    have h := fw x xm; dsimp [w] at h; omega
  have side := small_sides_align G C U B P Q core ub uc bc (oi u v) (oi v u) whole pq (pi i) (pi j)
    touch (short i im j jm ij) (short j jm i im ij.symm) sideVol endSum
  obtain ⟨r,nf,sub,avoid⟩ : ∃ r : V,r∈N u∪N v ∧ N r⊆N u∪N v ∧ Disjoint (N r) P := by
    rcases side with left|right
    · exact ⟨v,mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv),subset_union_right,neighSep.symm.mono (Subset.rfl) (left.trans (erase_subset ..))⟩
    · exact ⟨u,mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm),subset_union_left,neighSep.mono (Subset.rfl) (right.trans (erase_subset ..))⟩
  have nr : r∉N i := fun m => mem_compl.mp im (sub ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm))
  have jr (x) (xm : x∈N i) : ¬G.Adj r x := by
    intro e
    have m := (G.mem_neighborFinset _ _).mpr e
    rcases mem_union.mp ((parts i im).symm ▸ xm) with c|f
    · exact disjoint_left.mp avoid m c
    · exact mem_compl.mp (mem_inter.mp f).2 (sub m)
  exact ⟨r,fun e => mem_compl.mp im (e ▸ nf),nr,jr⟩

omit [Fintype V] in
private theorem sum_matching_cost (F : Finset V) (M : Finset (Finset V)) (weight : V → ℕ)
    (k : ℕ) (pairs : ∀ p∈M,p⊆F) (apart : ∀ p∈M,∀ q∈M,p≠q → Disjoint p q)
    (cost : ∀ p∈M,k≤∑ x∈p,weight x) : k*M.card≤∑ x∈F,weight x := by
  classical
  have sub : M.biUnion id⊆F := by
    intro x xm; obtain ⟨p,pm,px⟩ := mem_biUnion.mp xm; exact pairs p pm px
  have h := sum_le_sum (s:=M) cost
  have flat : (∑ x∈M.biUnion id,weight x)=∑ p∈M,∑ x∈p,weight x :=
    sum_biUnion (t:=id) (fun p pm q qm ne => apart p pm q qm ne)
  rw [sum_const,Nat.nsmul_eq_mul,←flat] at h
  exact (Nat.mul_comm k M.card) ▸ h.trans (sum_le_sum_of_subset sub)

/-- At residual deficit two, away from seven residual edges, a matching of
size m ≥ 2 in a failed cut needs 5m ≤ 2e+3. Maximality strengthens this to 5m ≤ 2e+2. -/
theorem adjacent_sevens_strong_matching_budget_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F : Set V)).edgeFinset.card
    e≠7 → (∑ i∈F,(8-G.degree i))=2 →
    ∀ M : Finset (Finset V),2≤M.card →
    (∀ p∈M,∃ a∈F,∃ b∈F,G.Adj a b ∧ p={a,b}) →
    (∀ p∈M,∀ q∈M,p≠q → Disjoint p q) →
    5*M.card≤2*e+3 ∧ (Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → 5*M.card≤2*e+2) := by
  classical
  intro F e size df M many pairs apart
  let D (i : V) := 8-G.degree i
  let w (i : V) := (mask G F i).card+D i
  have total : (∑ x∈F,w x)=2*e+2 := by
    unfold w D; rw [sum_add_distrib,df,show (∑ i∈F,(mask G F i).card)=2*e from FiveHighParts.induced_volume G F]
  have incl (p) (pm : p∈M) : p⊆F := by
    obtain ⟨a,af,b,bf,_,rfl⟩ := pairs p pm
    exact insert_subset af (singleton_subset_iff.mpr bf)
  obtain ⟨p,q,pm,qm,ne⟩ := one_lt_card_iff.mp (show 1<M.card by omega)
  obtain ⟨a,af,b,bf,ab,pe⟩ := pairs p pm
  obtain ⟨g,gf,h,hf,gh,qe⟩ := pairs q qm
  have sep := apart p pm q qm ne
  rw [pe,qe] at sep
  have wit := tight_edge_witness G ht order mass cap uv du dv bad size df a af b bf g gf h hf ab gh sep
  have floor := (residual_edge_frame G ht order cap uv du dv).2.2.2.2
  have notFull (i) (im : i∈F) (j) (jm : j∈F) (ij : G.Adj i j) (eq : w i+w j=4) : G.degree i≠8 := by
    intro di
    obtain ⟨r,_,nr,avoid⟩ := wit i im j jm ij eq
    apply bad (independent_nine_cut_86 G ht order mass cap (insert r (G.neighborFinset i))
      (by rw [card_insert_of_notMem nr,G.card_neighborFinset_eq_degree,di]) ?_)
    intro x xm y ym
    rcases mem_insert.mp xm with ex|xn <;> rcases mem_insert.mp ym with ey|yn
    · subst x; subst y; exact G.loopless.irrefl _
    · exact ex ▸ avoid y yn
    · exact ey ▸ fun h => avoid x xn h.symm
    · exact neighbor_independent G ht i x y xn yn
  constructor
  · -- A weight-four pair spends a unit of degree deficit at each endpoint.
    let charge (x : V) := 2*w x+D x
    have pay (p) (pm : p∈M) : 10≤∑ x∈p,charge x := by
      obtain ⟨i,im,j,jm,ij,rfl⟩ := pairs p pm
      rw [sum_pair ij.ne]
      change 10≤(2*w i+(8-G.degree i))+(2*w j+(8-G.degree j))
      have lb : 4≤w i+w j := floor i im j jm ij
      by_cases eq : w i+w j=4
      · have hi := notFull i im j jm ij eq
        have hj := notFull j jm i im ij.symm (by omega)
        have := cap i; have := cap j; omega
      · omega
    have bound := sum_matching_cost F M charge 10 incl apart pay
    change (∑ x∈F,D x)=2 at df
    change 10*M.card≤∑ x∈F,(2*w x+D x) at bound
    rw [sum_add_distrib,←mul_sum,total,df] at bound; omega
  · intro sat
    have pay (p) (pm : p∈M) : 5≤∑ x∈p,w x := by
      obtain ⟨i,im,j,jm,ij,rfl⟩ := pairs p pm
      rw [sum_pair ij.ne]
      have lb : 4≤w i+w j := floor i im j jm ij
      by_contra! small
      obtain ⟨r,ri,nr,avoid⟩ := wit i im j jm ij (show w i+w j=4 by omega)
      have no : ¬G.Adj r i := fun adj => nr ((G.mem_neighborFinset _ _).mpr adj.symm)
      obtain ⟨L,ir,ii,cr,ci⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ri no
      have one : L.card=1 := by have k := cr.2; rw [card_insert_of_notMem ir] at k; omega
      obtain ⟨z,rfl⟩ := card_eq_one.mp one
      have iz : G.Adj i z := ci.1 (by simp) (by simp) (by simpa using ii)
      exact avoid z ((G.mem_neighborFinset _ _).mpr iz) (cr.1 (by simp) (by simp) (by simpa using ir))
    exact total ▸ sum_matching_cost F M w 5 incl apart pay

#print axioms adjacent_sevens_strong_matching_budget_86

/-- A three-edge matching among five residual edges already suffices,
without assuming maximality. -/
theorem adjacent_sevens_five_matching_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 →
    ∀ M : Finset (Finset V),3≤M.card →
    (∀ p∈M,∃ a∈F,∃ b∈F,G.Adj a b ∧ p={a,b}) →
    (∀ p∈M,∀ q∈M,p≠q → Disjoint p q) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size M three pairs apart
  by_contra bad
  let D := ∑ x∈F,(8-G.degree x)
  have ds : D≤2 := (adjacent_sevens_window_86 G ht order mass cap uv du dv bad).2.1
  have cheap := adjacent_sevens_matching_budget_86 G ht order cap uv du dv M pairs apart
  change 4*M.card≤2*(G.induce (F : Set V)).edgeFinset.card+D at cheap
  rw [size] at cheap
  have d : D=2 := by omega
  have h := (adjacent_sevens_strong_matching_budget_86 G ht order mass cap uv du dv bad (by change (G.induce (F : Set V)).edgeFinset.card≠7; omega)
    d M (by omega) pairs apart).1
  change 5*M.card≤2*(G.induce (F : Set V)).edgeFinset.card+3 at h
  rw [size] at h; omega

#print axioms adjacent_sevens_five_matching_cut_86

/-- Within a residual pentagon each vertex has at most two neighbors. Counting
the incidences from its five vertices to the central part of size twelve
forces at least nine edges inside the residual set. -/
theorem adjacent_sevens_residual_pentagon_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ f : Fin 5 ↪ V,(∀ i,f i∈F) → (∀ i,G.Adj (f i) (f (i+1))) →
      9≤(G.induce (F : Set V)).edgeFinset.card := by
  classical
  intro F f inside cycle
  let S := univ.map f
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let D (x : V) := 8-G.degree x
  have sc : S.card=5 := by simp [S]
  have sf : S⊆F := by intro x xm; obtain ⟨i,_,rfl⟩ := mem_map.mp xm; exact inside i
  have avoid (x) : (mask G S x).card≤2 := by
    let T : Finset (Fin 5) := univ.filter (fun i => G.Adj x (f i))
    have no : ∀ i∈T,i+1∉T := by
      intro i im next
      exact neighbor_independent G ht x (f i) (f (i+1))
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp next).2) (cycle i)
    have finite : ∀ A : Finset (Fin 5),(∀ i∈A,i+1∉A) → A.card≤2 := by decide
    have eq : T.map f=mask G S x := by
      ext y; constructor
      · intro ym; obtain ⟨i,im,rfl⟩ := mem_map.mp ym
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
      · intro ym; obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_inter.mp ym).2
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1⟩,rfl⟩
    rw [←eq,card_map]; exact finite T no
  obtain ⟨_,cc,_,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change C.card=12 at cc
  have fromC := sum_le_sum (s:=C) (fun x _ => avoid x)
  rw [sum_const,cc,Nat.nsmul_eq_mul,←internal_sum G S C] at fromC
  have fromS := sum_le_sum (s:=S) (fun x _ => avoid x)
  rw [sum_const,sc,Nat.nsmul_eq_mul] at fromS
  have peel := volume_peel G (F\S) S (disjoint_left.mpr fun x xm sm => (mem_sdiff.mp xm).2 sm)
  rw [sdiff_union_of_subset sf,show (∑ x∈F,(mask G F x).card)=2*(G.induce (F : Set V)).edgeFinset.card from FiveHighParts.induced_volume G F] at peel
  have roots : Disjoint ({u,v}:Finset V) S := by
    apply Finset.disjoint_left.mpr
    intro x xm sm
    rcases mem_insert.mp xm with h|h
    · exact mem_compl.mp (sf sm) (mem_union_right _ (h ▸ (G.mem_neighborFinset _ _).mpr uv.symm))
    · exact mem_compl.mp (sf sm) (mem_union_left _ (mem_singleton.mp h ▸ (G.mem_neighborFinset _ _).mpr uv))
  have all := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at all
  have subs : ({u,v}:Finset V)∪S⊆univ := subset_univ _
  have delta := sum_le_sum_of_subset (f:=D) subs
  rw [sum_union roots,sum_pair uv.ne,show D u=1 by simp [D,du],show D v=1 by simp [D,dv]] at delta
  change _≤∑ x,(8-G.degree x) at delta
  have tally := sum_congr (s₁:=S) rfl (fun x xm => row x (sf xm))
  change (∑ x∈S,((mask G C x).card+((mask G F x).card+D x)))=_ at tally
  rw [sum_add_distrib,sum_add_distrib,sum_const,sc,Nat.nsmul_eq_mul] at tally
  omega

#print axioms adjacent_sevens_residual_pentagon_86

omit [Fintype V] in
private theorem meets_two_edges {F : Finset V}
    (deny : ∀ M : Finset (Finset V),3≤M.card →
      (∀ p∈M,∃ a∈F,∃ b∈F,G.Adj a b ∧ p={a,b}) →
      (∀ p∈M,∀ q∈M,p≠q → Disjoint p q) → False)
    {a c b d : V} (af : a∈F) (cf : c∈F) (bf : b∈F) (df : d∈F)
    (ac : G.Adj a c) (bd : G.Adj b d) (dis : Disjoint ({a,c}:Finset V) {b,d})
    {x y : V} (xf : x∈F) (yf : y∈F) (xy : G.Adj x y) :
    x∈({a,c}:Finset V)∪{b,d} ∨ y∈({a,c}:Finset V)∪{b,d} := by
  classical
  by_contra! off
  let A : Finset V := {a,c}
  let B : Finset V := {b,d}
  let X : Finset V := {x,y}
  have sep : Disjoint (A∪B) X := disjoint_left.mpr fun i im ix => (mem_insert.mp ix).elim
    (fun eq => off.1 (eq ▸ im)) (fun eq => off.2 (mem_singleton.mp eq ▸ im))
  have ax : Disjoint A X := sep.mono_left subset_union_left
  have bx : Disjoint B X := sep.mono_left subset_union_right
  have diff {S T : Finset V} {z : V} (zm : z∈S) (di : Disjoint S T) : S≠T :=
    fun e => Finset.disjoint_left.mp di zm (e ▸ zm)
  have A_ne_B : A≠B := diff (mem_insert_self a _) dis
  have A_ne_X : A≠X := diff (mem_insert_self a _) ax
  have B_ne_X : B≠X := diff (mem_insert_self b _) bx
  let M : Finset (Finset V) := {A,B,X}
  apply deny M
  · simp [M,A_ne_B,A_ne_X,B_ne_X]
  · intro p pm
    simp only [M,mem_insert,mem_singleton] at pm
    rcases pm with h|h|h
    · exact ⟨a,af,c,cf,ac,h⟩
    · exact ⟨b,bf,d,df,bd,h⟩
    · exact ⟨x,xf,y,yf,xy,h⟩
  · intro p pm q qm ne
    simp only [M,mem_insert,mem_singleton] at pm qm
    rcases pm with rfl|rfl|rfl <;> rcases qm with rfl|rfl|rfl <;>
      first | exact False.elim (ne rfl) | exact dis | exact dis.symm | exact ax | exact ax.symm | exact bx | exact bx.symm

/-- Under the five-edge obstruction hypothesis, two vertices meet all five
residual edges. -/
theorem adjacent_sevens_five_vertex_cover_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 →
    ∃ s∈F,∃ t∈F,s≠t ∧ ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t := by
  classical
  intro F size
  have fc : F.card=8 := (residual_edge_frame G ht order cap uv du dv).1
  have vol : (∑ i∈F,(mask G F i).card)=10 := by
    rw [show (∑ i∈F,(mask G F i).card)=2*(G.induce (F : Set V)).edgeFinset.card from FiveHighParts.induced_volume G F,size]
  obtain ⟨z,zf,many⟩ : ∃ z∈F,1<(mask G F z).card := by
    by_contra! small
    have h := sum_le_sum (s:=F) small
    rw [vol,sum_const,fc,Nat.nsmul_eq_mul] at h; omega
  have deny := fun M three pairs apart => bad (adjacent_sevens_five_matching_cut_86 G ht order mass cap uv du dv size M three pairs apart)
  let T := F.erase z
  have tc : T.card=7 := by change (F.erase z).card=7; rw [card_erase_of_mem zf,fc]
  by_contra miss
  -- Deleting z must leave a matching of two edges. Otherwise one star
  -- center in the remainder and z already meet every edge.
  obtain ⟨p,pt,r,rt,b,bt,d,dt,pr,bd,apart⟩ :
      ∃ p∈T,∃ r∈T,∃ b∈T,∃ d∈T,G.Adj p r ∧ G.Adj b d ∧ Disjoint ({p,r}:Finset V) {b,d} := by
    by_contra! no
    obtain ⟨s,st,hub⟩ := star_of_no_matching G ht T (card_pos.mp (by omega)) no
    apply miss
    refine ⟨z,zf,s,(mem_erase.mp st).2,(mem_erase.mp st).1.symm,?_⟩
    intro i im j jm ij
    by_cases iz : i=z
    · exact Or.inl iz
    by_cases jz : j=z
    · exact Or.inr (Or.inr (Or.inl jz))
    exact (hub i (mem_erase.mpr ⟨iz,im⟩) j (mem_erase.mpr ⟨jz,jm⟩) ij).elim
      (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
  have ends (a c b d : V) (at' : a∈T) (ct : c∈T) (bt : b∈T) (dt : d∈T)
      (ac : G.Adj a c) (bd : G.Adj b d) (sep : Disjoint ({a,c}:Finset V) {b,d}) :
      G.Adj z a ∨ G.Adj z c := by
    by_contra! no
    have sub : mask G F z⊆{b,d} := by
      intro j jm
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
      have h := meets_two_edges G deny (mem_erase.mp at').2 (mem_erase.mp ct).2 (mem_erase.mp bt).2 (mem_erase.mp dt).2 ac bd sep zf (mem_inter.mp jm).2 adj
      have off : z∉({a,c}:Finset V)∪{b,d} := by
        simp only [mem_union,mem_insert,mem_singleton]
        have := (mem_erase.mp at').1; have := (mem_erase.mp ct).1; have := (mem_erase.mp bt).1; have := (mem_erase.mp dt).1; grind
      rcases mem_union.mp (h.resolve_left off) with inA|inB
      · rcases mem_insert.mp inA with ha|hc
        · exact False.elim (no.1 (ha ▸ adj))
        · exact False.elim (no.2 (mem_singleton.mp hc ▸ adj))
      · exact inB
    have full := eq_of_subset_of_card_le sub (show ({b,d}:Finset V).card≤(mask G F z).card by rw [card_pair bd.ne]; omega)
    have bmem : b∈mask G F z := full.symm ▸ mem_insert_self _ _
    have dmem : d∈mask G F z := full.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact neighbor_independent G ht z b d (mem_inter.mp bmem).1 (mem_inter.mp dmem).1 bd
  have orient {a c : V} (ac : G.Adj a c) (hit : G.Adj z a ∨ G.Adj z c) :
      ∃ a' c',({a,c}:Finset V)={a',c'} ∧ G.Adj z a' ∧ G.Adj a' c' := by
    rcases hit with h|h
    · exact ⟨a,c,rfl,h,ac⟩
    · exact ⟨c,a,Finset.pair_comm _ _,h,ac.symm⟩
  obtain ⟨a,c,first,za,ac⟩ := orient pr (ends p r b d pt rt bt dt pr bd apart)
  obtain ⟨b',d',second,zb,bd'⟩ := orient bd (ends b d p r bt dt pt rt bd pr apart.symm)
  have subA : ({a,c}:Finset V)⊆T := first ▸ insert_subset pt (singleton_subset_iff.mpr rt)
  have subB : ({b',d'}:Finset V)⊆T := second ▸ insert_subset bt (singleton_subset_iff.mpr dt)
  rw [first,second] at apart
  have at' := subA (mem_insert_self a _); have ct := subA (mem_insert_of_mem (mem_singleton_self c))
  have bt' := subB (mem_insert_self b' _); have dt' := subB (mem_insert_of_mem (mem_singleton_self d'))
  have af := (mem_erase.mp at').2; have cf := (mem_erase.mp ct).2
  have bf := (mem_erase.mp bt').2; have df' := (mem_erase.mp dt').2
  have an := (mem_erase.mp at').1; have cn := (mem_erase.mp ct).1
  have bn := (mem_erase.mp bt').1; have dn := (mem_erase.mp dt').1
  have aa := ac.ne; have bb := bd'.ne
  have neab : a≠b' := fun h => disjoint_left.mp apart (mem_insert_self a _) (mem_insert.mpr (.inl h))
  have nead : a≠d' := fun h => disjoint_left.mp apart (mem_insert_self a _) (mem_insert_of_mem (mem_singleton.mpr h))
  have necb : c≠b' := fun h => disjoint_left.mp apart (mem_insert_of_mem (mem_singleton_self c)) (mem_insert.mpr (.inl h))
  have necd : c≠d' := fun h => disjoint_left.mp apart (mem_insert_of_mem (mem_singleton_self c)) (mem_insert_of_mem (mem_singleton.mpr h))
  -- The path c-a-z-b'-d' is fixed. Unless a,b' cover all edges, the two
  -- end vertices must be adjacent, closing a pentagon.
  have remaining : ∃ x∈F,∃ y∈F,G.Adj x y ∧ x≠a ∧ x≠b' ∧ y≠a ∧ y≠b' := by
    by_contra! none
    exact miss ⟨a,af,b',bf,neab,fun x xf y yf adj => by
      by_contra! off; exact off.2.2.2 (none x xf y yf adj off.1 off.2.1 off.2.2.1)⟩
  obtain ⟨x,xf,y,yf,xy,xa,xb,ya,yb⟩ := remaining
  have sep1 : Disjoint ({z,a}:Finset V) {b',d'} := by simp [Finset.disjoint_left]; grind
  have sep2 : Disjoint ({a,c}:Finset V) {z,b'} := by simp [Finset.disjoint_left]; grind
  have hit := meets_two_edges G deny af cf bf df' ac bd' apart xf yf xy
  have hit1 := meets_two_edges G deny zf af bf df' za bd' sep1 xf yf xy
  have hit2 := meets_two_edges G deny af cf zf bf ac zb sep2 xf yf xy
  simp only [mem_union,mem_insert,mem_singleton] at hit hit1 hit2
  have cz : ¬G.Adj c z := fun h => neighbor_independent G ht a c z ((G.mem_neighborFinset _ _).mpr ac) ((G.mem_neighborFinset _ _).mpr za.symm) h
  have dz : ¬G.Adj d' z := fun h => neighbor_independent G ht b' d' z ((G.mem_neighborFinset _ _).mpr bd') ((G.mem_neighborFinset _ _).mpr zb.symm) h
  have reverse := xy.symm
  have close : G.Adj c d' := by grind
  let f : Fin 5 → V := ![z,a,c,d',b']
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd eq (by assumption)
      | exact absurd eq.symm (by assumption)
  let emb : Fin 5 ↪ V := ⟨f,inj⟩
  have incl (i) : emb i∈F := by fin_cases i <;> first | exact zf | exact af | exact cf | exact df' | exact bf
  have edges (i) : G.Adj (emb i) (emb (i+1)) := by
    fin_cases i <;> first | exact za | exact ac | exact close | exact bd'.symm | exact zb.symm
  have large := adjacent_sevens_residual_pentagon_86 G ht order mass cap uv du dv emb incl edges
  change 9≤(G.induce (F : Set V)).edgeFinset.card at large
  omega

#print axioms adjacent_sevens_five_vertex_cover_86
end Erdos23AdjacentNine
