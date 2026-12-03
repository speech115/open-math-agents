import FiveOne85

/-! A unique exterior vertex in the five-full-neighbour case at 85 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveLow85
open private Independent mask mask_add neighbor_independent volume_union independent_zero loss_by_sides from AdjacentNine
open private ind_union from FiveAvoid85
open private totalDeficit fiberSum from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Two five-vertex independent rows covering ten vertices give a bipartition
including their five representatives, provided that each row is repeated. -/
private theorem two_rows (tri : G.CliqueFree 3) (Q R : Finset V) (qc : Q.card=5) (rc : R.card=10)
    (sep : Disjoint R Q) (iq : Independent G Q)
    (rep : ∀ q∈Q,∃ v∈Q,v≠q ∧ G.neighborFinset v=G.neighborFinset q)
    (five : ∀ q∈Q,(mask G R q).card=5)
    (hit : ∀ r∈R,∃ q∈Q,r∈G.neighborFinset q) :
    ∃ U W : Finset V,Disjoint U W ∧ U∪W=R∪Q ∧ Independent G U ∧ Independent G W := by
  classical
  let N (v : V) := G.neighborFinset v
  have cast {v w t : V} (e : N v=N w) (m : t∈N v) : t∈N w := e ▸ m
  let D := Q.image N
  have mult (d) (hd : d∈D) : 2≤(Q.filter fun v => N v=d).card := by
    obtain ⟨q,qm,rfl⟩ := mem_image.mp hd
    obtain ⟨v,vm,vq,same⟩ := rep q qm
    have sub : {v,q}⊆Q.filter (fun t => N t=N q) := insert_subset (mem_filter.mpr ⟨vm,same⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨qm,rfl⟩))
    simpa only [card_pair vq] using card_le_card sub
  have size := sum_le_sum mult
  rw [sum_const,Nat.nsmul_eq_mul] at size
  have total := fiberSum G Q
  change (∑ d∈D,(Q.filter fun v => N v=d).card)=Q.card at total
  have two : D.card≤2 := by omega
  obtain ⟨q,qm⟩ := card_pos.mp (show 0<Q.card by omega)
  let A := mask G R q
  have ac := five q qm
  have extra : ¬ R⊆A := fun s => by have := card_le_card s; change A.card=5 at ac; omega
  obtain ⟨r,rm,nr⟩ := not_subset.mp extra
  obtain ⟨j,jm,rj⟩ := hit r rm
  let B := mask G R j
  have neq : N q≠N j := fun e => nr (mem_inter.mpr ⟨cast e.symm rj,rm⟩)
  have form : D={N q,N j} := by
    apply (eq_of_subset_of_card_le (insert_subset (mem_image_of_mem _ qm)
      (singleton_subset_iff.mpr (mem_image_of_mem _ jm))) ?_).symm
    rwa [card_pair neq]
  have either (v) (m : v∈Q) : N v=N q ∨ N v=N j := by
    have dv : N v∈D := mem_image_of_mem _ m
    simpa only [form,mem_insert,mem_singleton] using dv
  have union : A∪B=R := by
    apply Subset.antisymm (union_subset inter_subset_right inter_subset_right)
    intro v vm
    obtain ⟨w,wm,vw⟩ := hit v vm
    exact (either w wm).elim (fun e => mem_union_left _ (mem_inter.mpr ⟨cast e vw,vm⟩))
      (fun e => mem_union_right _ (mem_inter.mpr ⟨cast e vw,vm⟩))
  have bc := five j jm
  have dis : Disjoint A B := by
    have eq := card_union_add_card_inter A B
    change A.card=5 at ac; change B.card=5 at bc
    rw [union,rc,ac,bc] at eq
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  let F := Q.filter fun v => N v=N q
  let H := Q\F
  have hrow {w} (m : w∈H) : N w=N j := (either w (mem_sdiff.mp m).1).resolve_left
    (fun e => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,e⟩))
  have split : F∪H=Q := union_sdiff_of_subset (filter_subset _ _)
  have sepAQ : Disjoint A Q := sep.mono_left inter_subset_right
  have sepBQ : Disjoint B Q := sep.mono_left inter_subset_right
  refine ⟨A∪H,B∪F,disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨dis,sepAQ.mono_right (filter_subset _ _)⟩,disjoint_union_right.mpr
    ⟨(sepBQ.mono_right sdiff_subset).symm,sdiff_disjoint⟩⟩,?_,?_,?_⟩
  · rw [←union,←split]; ac_rfl
  · apply ind_union G _ _ (fun i hi k hk => neighbor_independent G tri q i k (mem_inter.mp hi).1 (mem_inter.mp hk).1)
      (fun i hi k hk => iq i (mem_sdiff.mp hi).1 k (mem_sdiff.mp hk).1)
    intro i hi w hw e
    have iw : i∈N w := (G.mem_neighborFinset _ _).mpr e.symm
    exact Finset.disjoint_left.mp dis hi (mem_inter.mpr ⟨cast (hrow hw) iw,(mem_inter.mp hi).2⟩)
  · apply ind_union G _ _ (fun i hi k hk => neighbor_independent G tri j i k (mem_inter.mp hi).1 (mem_inter.mp hk).1)
      (fun i hi k hk => iq i (mem_filter.mp hi).1 k (mem_filter.mp hk).1)
    intro i hi w hw e
    have iw : i∈N w := (G.mem_neighborFinset _ _).mpr e.symm
    exact Finset.disjoint_left.mp dis (mem_inter.mpr ⟨cast (mem_filter.mp hw).2 iw,(mem_inter.mp hi).2⟩) hi

private theorem orient_one_edge (A B P Q : Finset V) (ab : Disjoint A B)
    (pq : Disjoint P Q) (sep : Disjoint (A∪B) (P∪Q)) (cov : (A∪B)∪(P∪Q)=univ)
    (ia : Independent G A) (ib : Independent G B) (vol : (∑ i∈P,(mask G P i).card)=2) (iq : Independent G Q) :
    ∃ c : V → Bool, lossOn G univ c≤2+∑ i∈P∪Q,(mask G (A∪B) i).card := by
  classical
  let h (S T : Finset V) := ∑ i∈S,(mask G T i).card
  have ap := sep.mono (show A⊆A∪B from subset_union_left) (show P⊆P∪Q from subset_union_left)
  have aq := sep.mono (show A⊆A∪B from subset_union_left) (show Q⊆P∪Q from subset_union_right)
  have bp := sep.mono (show B⊆A∪B from subset_union_right) (show P⊆P∪Q from subset_union_left)
  have bq := sep.mono (show B⊆A∪B from subset_union_right) (show Q⊆P∪Q from subset_union_right)
  have complement (J K : Finset V) (jk : Disjoint J K) (allv : J∪K=univ) : Jᶜ=K := by
    ext i
    have m : i∈J∪K := allv.symm ▸ mem_univ i
    exact ⟨fun e => (mem_union.mp m).resolve_left (mem_compl.mp e),fun e => mem_compl.mpr fun l => disjoint_left.mp jk l e⟩
  have cost (X Z : Finset V) (xp : Disjoint X P) (zq : Disjoint Z Q) (ix : Independent G X)
      (iz : Independent G Z) (side : (X∪P)ᶜ=Z∪Q) :
      lossOn G univ (fun v => decide (v∈X∪P))=2+2*(h P X+h Q Z) := by
    rw [loss_by_sides,side,volume_union G X P xp,volume_union G Z Q zq,
      independent_zero G X ix,independent_zero G Z iz,vol,independent_zero G Q iq]
    dsimp only [h]; omega
  have one := cost A B ap bq ia ib (complement _ _ (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ab,aq⟩,disjoint_union_right.mpr ⟨bp.symm,pq⟩⟩) (by rw [←cov]; ac_rfl))
  have two := cost B A bp aq ib ia (complement _ _ (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ab.symm,bq⟩,disjoint_union_right.mpr ⟨ap.symm,pq⟩⟩) (by rw [←cov]; ac_rfl))
  have tot : (∑ i∈P∪Q,(mask G (A∪B) i).card)=h P A+h Q B+(h Q A+h P B) := by
    simp only [h,sum_union pq,mask_add G _ A B ab,sum_add_distrib]; omega
  rw [tot]
  by_cases cheaper : h P A+h Q B≤h P B+h Q A
  · exact ⟨_,by rw [one]; omega⟩
  · exact ⟨_,by rw [two]; omega⟩


/-- With exactly one exterior vertex avoiding the five full neighbours, some cut
leaves at most seventeen undirected edges, for either possible exterior degree. -/
theorem single_exterior_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (z : V) (ez : ((G.neighborFinset x)ᶜ.filter fun v => Disjoint (G.neighborFinset v) (G.neighborFinset x\P))={z})
    : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_cases high : G.degree z=8
  · exact FiveOne85.high_single_exterior_cut_85 G sat order mass cap floor x dx unique P inside three low full z ez high
  have dz : G.degree z=7 := by have := floor z; have := cap z; omega
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A \ P
  have zm : z∈(Aᶜ.filter fun v => Disjoint (N v) Q) := ez ▸ mem_singleton_self _
  have za := mem_compl.mp (mem_filter.mp zm).1
  obtain ⟨a,ap,common,_,sy⟩ := FiveOne85.single_exterior_trace_85 G sat order mass cap floor x dx unique P inside three low full z ez bad
  let Y := univ.filter fun y => N y = insert z (A.erase a)
  let C := insert x Y
  change Y.card=2 at sy
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have loop (v) : v ∉ N v := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp h)
  have ni (v) : Independent G (N v) := fun i hi j hj => neighbor_independent G sat.prop v i j hi hj
  have ia : Independent G A := ni x
  have ax := inside ap
  have az : a ∈ N z := (mem_inter.mp (common.symm ▸ mem_singleton_self a)).1
  have xz : x≠z := fun e => by rw [e,dz] at dx; contradiction
  have ny {y} (m : y ∈ Y) : N y=insert z (A.erase a) := (mem_filter.mp m).2
  have yz {y} (m : y ∈ Y) : y ∈ N z := sym ((ny m).symm ▸ mem_insert_self _ _)
  have noY : a ∉ Y := by
    intro h
    have n := congrArg Finset.card (ny h)
    rw [card_insert_of_notMem (fun j => za (mem_of_mem_erase j)),card_erase_of_mem ax] at n
    change (G.neighborFinset a).card = (G.neighborFinset x).card - 1 + 1 at n
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dx,low a ap] at n; omega
  have yiA {y} (hy : y ∈ Y) : y ∉ A := by
    intro ya
    exact noY ((mem_singleton.mp (common ▸ mem_inter.mpr ⟨yz hy,ya⟩)) ▸ hy)
  have xy : x ∉ Y := fun m => za (sym (yz m))
  have size (v) : (N v).card=G.degree v := G.card_neighborFinset_eq_degree v
  have sizeA : A.card=8 := (size x).trans dx
  have qc : Q.card=5 := by change (A\P).card=5; rw [card_sdiff_of_subset inside,sizeA,three]
  have cc : C.card=3 := by change (insert x Y).card=3; rw [card_insert_of_notMem xy,sy]
  let S := insert z A
  let R := (S∪C)ᶜ
  let M := insert z P
  let K := M∪C
  have ca {v} (m : v∈C) : v∉A := (mem_insert.mp m).elim (fun e => e ▸ loop x) yiA
  have cz {v} (m : v∈C) : v≠z := (mem_insert.mp m).elim (fun e => e ▸ xz) (fun h e => loop z (e ▸ yz h))
  have sc : Disjoint S C := Finset.disjoint_left.mpr fun v vs vc => (mem_insert.mp vs).elim (cz vc) (ca vc)
  have rc : R.card=10 := by
    change (S∪C)ᶜ.card=10
    rw [card_compl,order,card_union_of_disjoint sc,show S.card=9 from by
      change (insert z A).card=9; rw [card_insert_of_notMem za,sizeA],cc]
  have ms : M⊆S := insert_subset_insert z inside
  have mc := sc.mono_left ms
  have zp : z∉P := fun h => za (inside h)
  have four : M.card=4 := by change (insert z P).card=4; rw [card_insert_of_notMem zp,three]
  have dm (v) (vm : v∈M) : G.degree v=7 := (mem_insert.mp vm).elim (fun e => e ▸ dz) (low v)
  have dc (v) (vm : v∈C) : G.degree v=8 := by
    rcases mem_insert.mp vm with e|h
    · exact e ▸ dx
    · rw [←size,ny h,card_insert_of_notMem (fun t => za (mem_of_mem_erase t)),card_erase_of_mem ax,sizeA]
  have qs : Q⊆S := fun _ m => mem_insert_of_mem (mem_sdiff.mp m).1
  have qin {q} (m : q∈Q) : q∈A := (mem_sdiff.mp m).1
  have qz (q) (qm : q∈Q) : z∉N q := fun v =>
    (mem_sdiff.mp qm).2 (mem_singleton.mp (common ▸ mem_inter.mpr ⟨sym v,qin qm⟩) ▸ ap)
  have qout (q) (qm : q∈Q) : Disjoint (N q) S := Finset.disjoint_left.mpr fun v vn vs =>
    (mem_insert.mp vs).elim (fun e => qz q qm (e ▸ vn)) (fun va => ia q (qin qm) v va ((G.mem_neighborFinset _ _).mp vn))
  have qC (q) (qm : q∈Q) : C⊆N q := by
    intro c cm
    rcases mem_insert.mp cm with cx|cy
    · exact cx ▸ sym (qin qm)
    · exact sym ((ny cy).symm ▸ mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => (mem_sdiff.mp qm).2 (e ▸ ap),qin qm⟩))
  have row (q) (qm : q∈Q) : C∪mask G R q=N q := by
    apply Subset.antisymm (union_subset (qC q qm) inter_subset_left)
    intro v vn
    by_cases vc : v∈C
    · exact mem_union_left _ vc
    · exact mem_union_right _ (mem_inter.mpr ⟨vn,mem_compl.mpr fun vs =>
        (mem_union.mp vs).elim (Finset.disjoint_left.mp (qout q qm) vn) vc⟩)
  have five (q) (qm : q∈Q) : (mask G R q).card=5 := by
    have h := congrArg Finset.card (row q qm)
    have d : Disjoint C (mask G R q) := Finset.disjoint_left.mpr fun v vc vr =>
      mem_compl.mp (mem_inter.mp vr).2 (mem_union_right _ vc)
    rw [card_union_of_disjoint d,cc,size,full q qm] at h; omega
  have repeats (q) (qm : q∈Q) : ∃ v∈Q,v≠q ∧ N v=N q := by
    by_contra! single
    have uq (v) (eq : N v=N q) : v=q := by
      have vA : v∈A := sym (eq.symm ▸ sym (qin qm))
      have dv : G.degree v=8 := (size v).symm.trans ((congrArg Finset.card eq).trans ((size q).trans (full q qm)))
      exact Classical.byContradiction fun ne => single v (mem_sdiff.mpr ⟨vA,fun m => by have := low v m; omega⟩) ne eq
    let D := (N q).filter fun v => G.degree v=7
    have threeD := Double85.singleton_three_seven_85 G sat order mass cap floor q (full q qm) uq bad
    change 3≤D.card at threeD
    have dis : Disjoint D M := (qout q qm).mono (filter_subset _ _) ms
    have bound := sum_le_sum_of_subset (f:=fun v => 8-G.degree v) (subset_univ (D∪M))
    have ones (v) (m : v∈D∪M) : 8-G.degree v=1 := by
      have e : G.degree v=7 := (mem_union.mp m).elim (fun t => (mem_filter.mp t).2) (dm v)
      rw [e]
    rw [totalDeficit G order mass cap,sum_congr rfl ones,sum_const,Nat.nsmul_eq_mul,mul_one,
      card_union_of_disjoint dis,four] at bound
    omega
  have cover (r) (rm : r∈R) : ∃ q∈Q,r∈N q := by
    have nS : r∉S := fun rs => mem_compl.mp rm (mem_union_left _ rs)
    have touch : ¬Disjoint (N r) Q := by
      intro dis
      have h : r∈(Aᶜ.filter fun v => Disjoint (N v) Q) :=
        mem_filter.mpr ⟨mem_compl.mpr (fun ra => nS (mem_insert_of_mem ra)),dis⟩
      exact nS (mem_insert.mpr (Or.inl (mem_singleton.mp (ez ▸ h))))
    obtain ⟨q,qr,qm⟩ := Finset.not_disjoint_iff.mp touch
    exact ⟨q,qm,sym qr⟩
  have rq : Disjoint R Q := Finset.disjoint_left.mpr fun v vr vq => mem_compl.mp vr (mem_union_left _ (qs vq))
  obtain ⟨U,W,uw,uwform,iu,iw⟩ := two_rows G sat.prop Q R qc rc rq (fun i hi j hj => ia i (qin hi) j (qin hj))
    repeats five cover
  have qm : Disjoint Q M := Finset.disjoint_left.mpr fun v h m =>
    (mem_insert.mp m).elim (fun eq => za (eq ▸ qin h)) (mem_sdiff.mp h).2
  have sep : Disjoint (U∪W) K := by
    rw [uwform]
    exact disjoint_union_left.mpr ⟨(show Disjoint R (S∪C) from disjoint_compl_left).mono_right
      (union_subset (fun _ m => mem_union_left _ (ms m)) subset_union_right),disjoint_union_right.mpr ⟨qm,sc.mono_left qs⟩⟩
  have cov : (U∪W)∪K=univ := by
    have comb : Q∪M=S := by
      ext v
      simp only [Q,M,S,mem_union,mem_sdiff,mem_insert]
      constructor
      · rintro (h|e|p)
        · exact Or.inr h.1
        · exact Or.inl e
        · exact Or.inr (inside p)
      · rintro (e|m)
        · exact Or.inr (Or.inl e)
        · by_cases vp : v∈P
          · exact Or.inr (Or.inr vp)
          · exact Or.inl ⟨m,vp⟩
    rw [uwform]
    calc
      (R∪Q)∪K = R∪((Q∪M)∪C) := by unfold K; ac_rfl
      _ = univ := by rw [comb,union_comm]; exact union_compl _
  have iz : Independent G {z} := fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  have ip : Independent G P := fun i hi j hj => ia i (inside hi) j (inside hj)
  have mz : mask G P z={a} := by
    apply Subset.antisymm
    · exact fun v h => common ▸ (mem_inter.mpr ⟨(mem_inter.mp h).1,inside (mem_inter.mp h).2⟩)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨az,ap⟩)
  have volM : (∑ v∈M,(mask G M v).card)=2 := by
    have d : Disjoint P {z} := Finset.disjoint_right.mpr fun v vz vp => zp (mem_singleton.mp vz ▸ vp)
    have shape : M=P∪{z} := by simp [M]
    rw [shape,volume_union G P {z} d,independent_zero G P ip,independent_zero G {z} iz,sum_singleton,mz,card_singleton]
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by omega)
  have ic : Independent G C := fun i hi j hj => ni q i (qC q hq hi) j (qC q hq hj)
  have threeM (v) (m : v∈C) : (mask G M v).card=3 := by
    rcases mem_insert.mp m with e|y
    · subst v
      have meet : mask G M x=P := by
        apply Subset.antisymm
        · intro j jm
          exact (mem_insert.mp (mem_inter.mp jm).2).resolve_left (fun eq => za (eq ▸ (mem_inter.mp jm).1))
        · exact fun j jp => mem_inter.mpr ⟨inside jp,mem_insert_of_mem jp⟩
      rw [meet,three]
    · have meet : mask G M v=insert z (P.erase a) := by
        change N v∩insert z P=_
        rw [ny y]
        ext j
        simp only [mem_inter,mem_insert,mem_erase]
        by_cases eq : j=z
        · simp [eq]
        · simp only [eq,false_or]
          exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,inside h.2⟩,h.2⟩⟩
      rw [meet,card_insert_of_notMem (fun h => zp (mem_of_mem_erase h)),card_erase_of_mem ap,three]
  have volK : (∑ v∈K,(mask G K v).card)=20 := by
    change (∑ v∈M∪C,(mask G (M∪C) v).card)=20
    rw [volume_union G M C mc,volM,independent_zero G C ic,sum_congr rfl threeM,sum_const,Nat.nsmul_eq_mul,cc]
  have score : (∑ v∈K,G.degree v)=52 := by
    change (∑ v∈M∪C,G.degree v)=52
    rw [sum_union mc,sum_congr rfl dm,sum_congr rfl dc,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,four,cc]
  have parts (v) : G.degree v=(mask G (U∪W) v).card+(mask G K v).card := by
    have h := mask_add G v (U∪W) K sep
    rw [cov,show mask G univ v=N v by simp [mask,N],size] at h
    exact h
  rw [sum_congr rfl (fun v _ => parts v),sum_add_distrib,volK] at score
  obtain ⟨c,b⟩ := orient_one_edge G U W M C uw mc sep cov iu iw volM ic
  change lossOn G univ c≤2+∑ v∈K,(mask G (U∪W) v).card at b
  exact bad ⟨c,by omega⟩

#print axioms single_exterior_cut_85

/-- Any obstruction in this branch has exactly two exterior vertices avoiding
the full neighbours of the root, and the two are nonadjacent. -/
theorem forced_exterior_pair_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let E := Aᶜ.filter fun v => Disjoint (G.neighborFinset v) (A\P)
    E.card=2 ∧ ∀ i∈E,∀ j∈E,¬G.Adj i j := by
  classical
  intro A E
  obtain ⟨sizes,ind⟩ := FivePair85.independent_exterior_85 G sat order mass cap floor x dx unique P inside three low full bad
  refine ⟨sizes.resolve_left (fun one => ?_),ind⟩
  obtain ⟨z,ez⟩ := card_eq_one.mp one
  exact bad (single_exterior_cut_85 G sat order mass cap floor x dx unique P inside three low full z ez)

#print axioms forced_exterior_pair_85
end Erdos23AdjacentNine.FiveLow85
