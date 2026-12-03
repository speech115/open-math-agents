import PairTypes85

/-! The two full exterior vertices of a degree-eight singleton with three low neighbours. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PairHigh85
open private mono Independent mask mask_add mask_disjoint neighbor_independent maximum_family transfer
  equal_of_neighbor_subset volume_union volume_peel independent_zero loss_by_sides
  split_row_coloring FiveHighParts.induced_volume from AdjacentNine
open private ind_union from FiveAvoid85
open private six_low symm_mem from FivePair85
open private trace_product from PairTypes85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The attachments, degrees, and residual edge count of a putative full exterior pair. -/
theorem high_pair_frame_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (ne : i≠j)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let Q := A\P
    let F := univ.filter fun v => ∀ q∈Q,v∈G.neighborFinset q
    let S := A∪{i,j}
    let R := Sᶜ\F
    let I := G.neighborFinset i∩A
    let J := G.neighborFinset j∩A
    G.degree i=8 ∧ G.degree j=8 ∧ ¬G.Adj i j ∧
    ((I=P ∧ J=P) ∨ (I.card=2 ∧ J=P) ∨ (J.card=2 ∧ I=P)) ∧ F.card=4 ∧ R.card=8 ∧
    (∀ y∈F.erase x,G.degree y=7) ∧ (∀ r∈R,G.degree r=8) ∧
    (∀ t,G.degree t=7 → t∈P∪F.erase x) ∧ (∀ f∈F,G.neighborFinset f⊆S) ∧ F⊆Sᶜ ∧
    (∀ K⊆R,(∀ a∈K,∀ b∈K,¬G.Adj a b) → K.card≤4) ∧
    (∀ r∈R,∃ q∈Q,r∈G.neighborFinset q) ∧ (G.induce (R : Set V)).edgeFinset.card=8+I.card+J.card := by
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
  have hi : i∈E := mem_filter.mpr ⟨mem_compl.mpr oi,mi⟩
  have hj : j∈E := mem_filter.mpr ⟨mem_compl.mpr oj,mj⟩
  obtain ⟨ec,allfull,ind⟩ := PairTypes85.full_exterior_pair_85 G sat order mass cap floor x dx unique P inside three low full bad
  change E.card=2 at ec
  have pair : E={i,j} := by
    apply (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj)) ?_).symm
    rw [card_pair ne,ec]
  change ∀ u∈E,∀ v∈E,¬G.Adj u v at ind
  have non := ind i hi j hj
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
  let S := A∪{i,j}
  let R := Sᶜ\F
  have outs (v) (vf : v∈F) : v∉S := by
    have vq := (mem_filter.mp vf).2 q0 q0m
    have qv := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vq).symm
    intro h
    rcases mem_union.mp h with va|ve
    · exact ia _ va _ (mem_sdiff.mp q0m).1 ((G.mem_neighborFinset _ _).mp vq).symm
    · have ve' : v∈E := pair.symm ▸ ve
      exact Finset.disjoint_left.mp (mem_filter.mp ve').2 qv q0m
  have fs : F⊆Sᶜ := fun v h => mem_compl.mpr (outs v h)
  have inS (v) (vf : v∈F) : N v⊆S := by
    intro t tv
    by_cases va : v=x
    · subst v; exact mem_union_left _ tv
    · by_cases ta : t∈A
      · exact mem_union_left _ ta
      · exact mem_union_right _ (pair ▸ toE v (mem_erase.mpr ⟨va,vf⟩) tv ta)
  have dis : Disjoint A {i,j} := Finset.disjoint_left.mpr (by
    intro t h z
    rcases mem_insert.mp z with e|e
    · exact oi (e ▸ h)
    · exact oj (mem_singleton.mp e ▸ h))
  have sc : S.card=10 := by change (A∪{i,j}).card=10; rw [card_union_of_disjoint dis,card_pair ne,siz]
  have rc : R.card=12-F.card := by change (Sᶜ\F).card=_; rw [card_sdiff_of_subset fs,card_compl,order,sc]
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
  let I := mask G A i
  let J := mask G A j
  have di := allfull i hi
  have dj := allfull j hj
  have iy : Independent G ({i,j} : Finset V) := fun u hu v hv => ind u (pair.symm ▸ hu) v (pair.symm ▸ hv)
  have cut := transfer G A {i,j} dis ia iy
  rw [weight,sum_pair ne,sum_pair ne,di,dj,mass] at cut
  change lossOn G univ (fun v => decide (v∈S))+2*(61+(8+8))=2*85+4*(I.card+J.card) at cut
  have far : 34<lossOn G univ (fun v => decide (v∈S)) := Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  have minSum : 5≤I.card+J.card := by omega
  have ip : I⊆P := maskSub i hi
  have jp : J⊆P := maskSub j hj
  have ic := card_le_card ip
  have jc := card_le_card jp
  have forms : (I=P ∧ J=P) ∨ (I.card=2 ∧ J=P) ∨ (J.card=2 ∧ I=P) := by
    by_cases e : I.card=3
    · have h := eq_of_subset_of_card_le ip (by omega)
      by_cases g : J.card=3
      · exact Or.inl ⟨h,eq_of_subset_of_card_le jp (by omega)⟩
      · exact Or.inr (Or.inr ⟨by omega,h⟩)
    · exact Or.inr (Or.inl ⟨by omega,eq_of_subset_of_card_le jp (by omega)⟩)
  have yd (y) (hy : y∈Y) : G.degree y=7 := by
    by_contra h
    have dy : G.degree y=8 := by have := cap y; have := floor y; omega
    let T := A\N y
    have ysize : (N y).card=8 := (G.card_neighborFinset_eq_degree _).trans dy
    have ysplit := mask_add G y A {i,j} dis
    have whole : mask G S y=N y := inter_eq_left.mpr (inS y (mem_of_mem_erase hy))
    change (mask G S y).card=(mask G A y).card+(mask G {i,j} y).card at ysplit
    rw [whole,ysize] at ysplit
    have tsize : T.card=(mask G {i,j} y).card := by
      change (A\N y).card=_
      rw [card_sdiff,siz]
      change 8-(mask G A y).card=_; omega
    have blocked {z : V} (h : z∈N y) : mask G A z⊆T := fun v m => mem_sdiff.mpr ⟨(mem_inter.mp m).2,
      fun vy => neighbor_independent G sat.prop y z v h vy ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
    have cast (v : V) (h : v∈N y) : v∈G.neighborFinset y := h
    have meets := sees y hy
    rw [pair] at meets
    by_cases yi : i∈N y <;> by_cases yj : j∈N y
    · have ys : mask G {i,j} y={i,j} := inter_eq_right.mpr (insert_subset yi (singleton_subset_iff.mpr yj))
      rw [ys,card_pair ne] at tsize
      have ii := card_le_card (blocked yi); have jj := card_le_card (blocked yj)
      change I.card≤T.card at ii; change J.card≤T.card at jj; omega
    · have ys : mask G {i,j} y={i} := by ext v; simp [mask,inter_insert_of_mem (cast _ yi),show j∉G.neighborFinset y from yj]
      rw [ys,card_singleton] at tsize
      have t := card_le_card (blocked yi); change I.card≤T.card at t; omega
    · have ys : mask G {i,j} y={j} := by ext v; simp [mask,show i∉G.neighborFinset y from yi,cast _ yj]
      rw [ys,card_singleton] at tsize
      have t := card_le_card (blocked yj); change J.card≤T.card at t; omega
    · obtain ⟨t,ht⟩ := meets
      exact (mem_insert.mp (mem_inter.mp ht).2).elim (fun e => yi (e ▸ (mem_inter.mp ht).1))
        (fun m => yj (mem_singleton.mp m ▸ (mem_inter.mp ht).1))
  have py : Disjoint P Y := Finset.disjoint_left.mpr fun z zp zy => yout z zy (inside zp)
  have degrees (t) (tm : t∈P∪Y) : G.degree t=7 := (mem_union.mp tm).elim (low t) (yd t)
  have six := six_low G order mass cap (P∪Y) degrees
  have sixSize := card_union_of_disjoint py
  have ysize : Y.card=3 := by omega
  have fc : F.card=4 := by
    have e : Y.card=F.card-1 := card_erase_of_mem xF
    omega
  have only (t) (dt : G.degree t=7) : t∈P∪Y := by
    by_contra nt
    have b := six_low G order mass cap (insert t (P∪Y)) (fun v m => (mem_insert.mp m).elim (fun e => e ▸ dt) (degrees v))
    rw [card_insert_of_notMem nt] at b; omega
  have rd (t) (tm : t∈R) : G.degree t=8 := by
    by_contra no
    have dt : G.degree t=7 := by have := cap t; have := floor t; omega
    exact (mem_union.mp (only t dt)).elim (fun tp => mem_compl.mp (mem_sdiff.mp tm).1 (mem_union_left _ (inside tp)))
      (fun ty => (mem_sdiff.mp tm).2 (mem_of_mem_erase ty))
  have volS := volume_union G A {i,j} dis
  rw [independent_zero G A ia,independent_zero G {i,j} iy,sum_pair ne] at volS
  change (∑ t∈S,(mask G S t).card)=0+0+2*(I.card+J.card) at volS
  have loss := loss_by_sides G S
  have vt : (∑ r∈Sᶜ,(mask G Sᶜ r).card)=16+2*(I.card+J.card) := by omega
  have off (v) (vf : v∈F) : (mask G Sᶜ v).card=0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun t m =>
      mem_compl.mp (mem_inter.mp m).2 (inS v vf (mem_inter.mp m).1)
  have if' : Independent G F := fun v hv r hr e => outs r hr (inS v hv ((G.mem_neighborFinset _ _).mpr e))
  have peel := volume_peel G R F (Finset.disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m)
  have cover : R∪F=Sᶜ := sdiff_union_of_subset fs
  rw [cover,vt,independent_zero G F if',sum_congr rfl off,sum_const_zero] at peel
  have vol := FiveHighParts.induced_volume G R
  change (∑ r∈R,(mask G R r).card)=2*(G.induce (R : Set V)).edgeFinset.card at vol
  have edges : (G.induce (R : Set V)).edgeFinset.card=8+I.card+J.card := by omega
  have indepBound (K : Finset V) (kr : K⊆R) (ii : Independent G K) : K.card≤4 := by
    have fk : Disjoint F K := Finset.disjoint_left.mpr fun t tf tk => (mem_sdiff.mp (kr tk)).2 tf
    have h := bound (F∪K) (ind_union G F K if' ii (fun f fm t tm e =>
      mem_compl.mp (mem_sdiff.mp (kr tm)).1 (inS f fm ((G.mem_neighborFinset _ _).mpr e))))
    rw [card_union_of_disjoint fk,fc] at h; omega
  have cov (r) (rm : r∈R) : ∃ q∈Q,r∈N q := by
    have nS := mem_compl.mp (mem_sdiff.mp rm).1
    by_contra! no
    have rE : r∈E := mem_filter.mpr ⟨mem_compl.mpr (fun ra => nS (mem_union_left _ ra)),Finset.disjoint_left.mpr
      (fun q qr qm => no q qm (symm_mem G qr))⟩
    exact nS (mem_union_right _ (pair ▸ rE))
  refine ⟨di,dj,non,forms,fc,(show R.card=8 by omega),yd,rd,only,inS,fs,indepBound,cov,edges⟩

#print axioms high_pair_frame_85

/-- Six attachments from the two exterior vertices force the required cut. -/
theorem six_attachment_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (ne : i≠j)
    (ipAll : G.neighborFinset i∩G.neighborFinset x=P) (jpAll : G.neighborFinset j∩G.neighborFinset x=P) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A\P
  let Z : Finset V := {i,j}
  let S := A∪Z
  let F := univ.filter fun v => ∀ q∈Q,v∈N q
  let R := Sᶜ\F
  let I := mask G A i
  let J := mask G A j
  obtain ⟨di,dj,non,_,fc,rc,yd,_,_,inS,fs,indepBound,_,edges⟩ :=
    high_pair_frame_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj ne bad
  change I=P at ipAll; change J=P at jpAll
  change F.card=4 at fc; change R.card=8 at rc
  change ∀ y∈F.erase x,G.degree y=7 at yd
  change ∀ f∈F,N f⊆S at inS; change F⊆Sᶜ at fs
  change ∀ K⊆R,Independent G K → K.card≤4 at indepBound
  change (G.induce (R : Set V)).edgeFinset.card=8+I.card+J.card at edges
  rw [ipAll,jpAll,three] at edges
  have sym {t w} (h : t∈N w) : w∈N t := symm_mem G h
  have size (t) : (N t).card=G.degree t := G.card_neighborFinset_eq_degree _
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have iz : Independent G Z := by
    intro a ha b hb
    simp only [Z,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    all_goals first | exact G.loopless.irrefl _ | exact non | exact fun e => non e.symm
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun t h m =>
    (mem_insert.mp m).elim (fun e => oi (e ▸ h)) (fun e => oj (mem_singleton.mp e ▸ h))
  have xm : x∈F := mem_filter.mpr ⟨mem_univ _,fun t tm => sym (mem_sdiff.mp tm).1⟩
  have rf : Disjoint R F := sdiff_disjoint
  have rfcover : R∪F=Sᶜ := sdiff_union_of_subset fs
  have rs : Disjoint R S := Finset.disjoint_left.mpr fun _ m => mem_compl.mp (mem_sdiff.mp m).1
  have sees (f) (fm : f∈F) (nx : f≠x) : ∃ z∈Z,z∈N f := by
    obtain ⟨t,tf,ta⟩ := not_subset.mp (show ¬N f⊆A from fun h => nx (unique f (equal_of_neighbor_subset G sat h)))
    exact ⟨t,(mem_union.mp (inS f fm tf)).resolve_left ta,tf⟩
  have part (t) : G.degree t=(mask G A t).card+(mask G Z t).card+(mask G R t).card+(mask G F t).card := by
    have h := mask_add G t S Sᶜ disjoint_compl_right
    rw [union_compl,show mask G univ t=N t by simp [mask,N],size,←rfcover,mask_add G t R F rf] at h
    change _=(mask G (A∪Z) t).card+_ at h
    rw [mask_add G t A Z az] at h; omega
  have amask {t} (ta : t∈A) : mask G A t=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
    ia t ta w (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have zmask {t} (tz : t∈Z) : mask G Z t=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
    iz t tz w (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have ip : I⊆P := fun t tm => Classical.byContradiction fun np => Finset.disjoint_left.mp mi (mem_inter.mp tm).1
    (mem_sdiff.mpr ⟨(mem_inter.mp tm).2,np⟩)
  have jp : J⊆P := fun t tm => Classical.byContradiction fun np => Finset.disjoint_left.mp mj (mem_inter.mp tm).1
    (mem_sdiff.mpr ⟨(mem_inter.mp tm).2,np⟩)
  have zi : i∈Z := mem_insert_self _ _
  have zj : j∈Z := mem_insert_of_mem (mem_singleton_self _)
  have zd (z) (zm : z∈Z) : G.degree z=8 := (mem_insert.mp zm).elim (fun e => e ▸ di) (fun e => mem_singleton.mp e ▸ dj)
  have zbound (z) (zm : z∈Z) : (mask G A z).card≤3 := by
    rcases mem_insert.mp zm with rfl|e
    · exact (card_le_card ip).trans_eq three
    · rw [mem_singleton.mp e]; exact (card_le_card jp).trans_eq three
  have zpos (z) (zm : z∈Z) : 0<(mask G R z).card := by
    have sub : mask G F z⊆F.erase x := fun t m => mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp az (sym (e ▸ (mem_inter.mp m).1)) zm,(mem_inter.mp m).2⟩
    have b := card_le_card sub
    rw [card_erase_of_mem xm,fc] at b
    have h := part z; rw [zd z zm,zmask zm,card_empty] at h
    have := zbound z zm; omega
  have common4 (a) (ai : a∈I) (aj : a∈J) : (mask G R a).card=4 := by
    have aA := (mem_inter.mp ai).2
    have za : Z⊆N a := insert_subset (sym (mem_inter.mp ai).1) (singleton_subset_iff.mpr (sym (mem_inter.mp aj).1))
    have af : mask G F a={x} := by
      apply Subset.antisymm
      · intro f fm
        by_contra no
        obtain ⟨z,zm,zf⟩ := sees f (mem_inter.mp fm).2 (fun e => no (mem_singleton.mpr e))
        exact neighbor_independent G sat.prop a z f (za zm) (mem_inter.mp fm).1 ((G.mem_neighborFinset _ _).mp zf).symm
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨sym aA,xm⟩)
    have h := part a
    rw [low a (ip ai),amask aA,card_empty,show mask G Z a=Z from inter_eq_right.mpr za,show Z.card=2 from card_pair ne,
      af,card_singleton] at h
    omega

  obtain ⟨a,ap⟩ := card_pos.mp (show 0<P.card by omega)
  have ai : a∈I := ipAll.symm ▸ ap
  have aj : a∈J := jpAll.symm ▸ ap
  have vol0 := FiveHighParts.induced_volume G R
  change (∑ r∈R,(mask G R r).card)=2*(G.induce (R : Set V)).edgeFinset.card at vol0
  rw [edges] at vol0
  obtain ⟨q,_,v,_,qv,cov0⟩ := dense_eight_dominating_edge G sat.prop R rc vol0.ge
  let L0 := mask G R q
  let H0 := mask G R v
  change L0∪H0=R at cov0
  have dis0 : Disjoint L0 H0 := mask_disjoint G sat.prop R qv
  have indR (t) : Independent G (mask G R t) := fun u hu w hw => neighbor_independent G sat.prop t u w (mem_inter.mp hu).1 (mem_inter.mp hw).1

  have lc4 := indepBound L0 inter_subset_right (indR q)
  have hc4 := indepBound H0 inter_subset_right (indR v)
  have sum := card_union_of_disjoint dis0
  rw [cov0,rc] at sum
  have l0 : L0.card=4 := by omega
  have h0 : H0.card=4 := by omega
  have dens := volume_union G H0 L0 dis0.symm
  have vol := FiveHighParts.induced_volume G R
  change (∑ t∈R,(mask G R t).card)=2*(G.induce (R : Set V)).edgeFinset.card at vol
  rw [edges] at vol
  rw [union_comm H0 L0,cov0,vol,independent_zero G H0 (indR v),independent_zero G L0 (indR q)] at dens
  have prod0 (u) := trace_product G sat.prop L0 H0 l0 h0 (by omega) u
  have sides (t) (tt : (mask G R t).card=4) : mask G R t=L0 ∨ mask G R t=H0 := by
    have sum := mask_add G t L0 H0 dis0
    rw [cov0,tt] at sum
    have prod := prod0 t
    generalize aa : (mask G L0 t).card=l at sum prod
    generalize bb : (mask G H0 t).card=h at sum prod
    have small (u w : ℕ) (sum : u+w=4) (prod : u*w≤2) : u=4 ∨ w=4 := by
      have bound : u≤4 := by omega
      interval_cases u <;> omega
    have lh := small l h sum.symm prod
    have sub (K : Finset V) (inc : K⊆R) (e : K.card=4) (fullK : (mask G K t).card=4) : mask G R t=K := by
      have k : mask G K t=K := eq_of_subset_of_card_le inter_subset_right (by omega)
      have ss : K⊆mask G R t := k ▸ inter_subset_inter_left inc
      exact (eq_of_subset_of_card_le ss (by omega)).symm
    exact lh.elim (fun n => Or.inl (sub L0 (cov0 ▸ subset_union_left) l0 (aa.trans n)))
      (fun n => Or.inr (sub H0 (cov0 ▸ subset_union_right) h0 (bb.trans n)))
  obtain ⟨L,H,lc,hc,lh,join,il,ih,anchor,pure,prod⟩ :
      ∃ L H : Finset V,L.card=4 ∧ H.card=4 ∧ Disjoint L H ∧ L∪H=R ∧ Independent G L ∧ Independent G H ∧
        mask G R a=L ∧ (∀ t,(mask G R t).card=4 → mask G R t=L ∨ mask G R t=H) ∧
        (∀ t,(mask G L t).card*(mask G H t).card≤2) := by
    rcases sides a (common4 a ai aj) with e|e
    · exact ⟨L0,H0,l0,h0,dis0,cov0,indR q,indR v,e,sides,prod0⟩
    · exact ⟨H0,L0,h0,l0,dis0.symm,(union_comm _ _).trans cov0,indR v,indR q,e,
        fun t m => (sides t m).symm,fun t => (Nat.mul_comm _ _).trans_le (prod0 t)⟩
  have lr : L⊆R := join ▸ subset_union_left
  have hr : H⊆R := join ▸ subset_union_right
  have ar (z) (zm : z∈Z) : G.Adj a z := (mem_insert.mp zm).elim
    (fun e => e ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp ai).1).symm)
    (fun e => mem_singleton.mp e ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp aj).1).symm)
  have zH (z) (zm : z∈Z) : mask G R z⊆H := by
    intro t tm
    have tr := (mem_inter.mp tm).2
    exact (mem_union.mp (join.symm ▸ tr)).resolve_left fun tl =>
      Finset.disjoint_left.mp (mask_disjoint G sat.prop R (ar z zm)) (anchor.symm ▸ tl) tm
  have zh (z) (zm : z∈Z) : mask G H z=mask G R z :=
    Subset.antisymm (inter_subset_inter_left hr) (fun t tm => mem_inter.mpr ⟨(mem_inter.mp tm).1,zH z zm tm⟩)
  have rz : Disjoint R Z := rs.mono_right subset_union_right
  have la : Disjoint L Z := rz.mono_left lr
  have ha : Disjoint H Z := rz.mono_left hr
  have liz : Independent G (L∪Z) := ind_union G L Z il iz (fun u lu z zm e =>
    Finset.disjoint_left.mp lh lu (zH z zm (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,lr lu⟩)))
  have sep : Disjoint ((L∪Z)∪H) A := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨(rs.mono_left lr).mono_right subset_union_left,az.symm⟩,(rs.mono_left hr).mono_right subset_union_left⟩
  let pay (t : V) := min (mask G (L∪Z) t).card (mask G H t).card
  have sideH (t) (tl : mask G R t=L) : mask G H t=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
    Finset.disjoint_left.mp lh (tl ▸ (show w∈mask G R t from mem_inter.mpr ⟨(mem_inter.mp m).1,hr (mem_inter.mp m).2⟩)) (mem_inter.mp m).2
  have sideL (t) (th : mask G R t=H) : mask G L t=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
    Finset.disjoint_left.mp lh (mem_inter.mp m).2 (th ▸ (show w∈mask G R t from mem_inter.mpr ⟨(mem_inter.mp m).1,lr (mem_inter.mp m).2⟩))
  have commonZero (t) (ti : t∈I) (tj : t∈J) : pay t=0 := by
    rcases pure t (common4 t ti tj) with tl|th
    · simp [pay,sideH t tl]
    · obtain ⟨w,wm⟩ := card_pos.mp (zpos i zi)
      exact False.elim (Finset.disjoint_left.mp (mask_disjoint G sat.prop R ((G.mem_neighborFinset _ _).mp (mem_inter.mp ti).1))
        wm (th.symm ▸ zH i zi wm))
  have qzero (t) (tm : t∈Q) : pay t=0 := by
    have tz : mask G Z t=∅ := eq_empty_iff_forall_notMem.mpr fun w m => (mem_insert.mp (mem_inter.mp m).2).elim
      (fun e => Finset.disjoint_left.mp mi (sym (e ▸ (mem_inter.mp m).1)) tm)
      (fun e => Finset.disjoint_left.mp mj (sym (mem_singleton.mp e ▸ (mem_inter.mp m).1)) tm)
    have sz : (mask G R t).card=4 := by
      have h := part t
      have allF : mask G F t=F := inter_eq_right.mpr (fun f fm => (mem_filter.mp fm).2 t tm)
      rw [full t tm,amask (mem_sdiff.mp tm).1,tz,allF,fc,card_empty] at h
      omega
    rcases pure t sz with tl|th
    · simp [pay,sideH t tl]
    · simp [pay,mask_add G t L Z la,tz,sideL t th]
  have zero : ∀ t∈A,pay t=0 := by
    intro t tm
    by_cases tp : t∈P
    · exact commonZero t (ipAll.symm ▸ tp) (jpAll.symm ▸ tp)
    · exact qzero t (mem_sdiff.mpr ⟨tm,tp⟩)
  obtain ⟨c,cut⟩ := split_row_coloring G (L∪Z) H A (disjoint_union_left.mpr ⟨lh,ha.symm⟩) sep liz ia
  rw [independent_zero G H ih,zero_add] at cut
  change lossOn G (((L∪Z)∪H)∪A) c=2*(∑ t∈A,pay t) at cut
  have reform : ((L∪Z)∪H)∪A=R∪S := by rw [←join]; unfold S; ac_rfl
  rw [reform] at cut
  have clear : Disjoint (R∪S) F := disjoint_union_left.mpr ⟨rf,disjoint_compl_right.mono_right fs⟩
  obtain ⟨c',cut'⟩ := extend_cut G (R∪S) F c clear
  rw [union_right_comm,rfcover,union_comm,union_compl] at cut'
  rw [sum_eq_zero zero] at cut
  have budget := sum_erase_add F (fun t => 2*(G.degree t/2)) xm
  rw [sum_congr (s₁:=F.erase x) rfl (fun t m => show 2*(G.degree t/2)=6 by rw [yd t m]),
    sum_const,Nat.nsmul_eq_mul,card_erase_of_mem xm,fc,dx] at budget
  exact bad ⟨c',by omega⟩

#print axioms six_attachment_cut_85

/-- Five attachments force a triple of twins in the eight-vertex remainder. -/
theorem five_attachment_twins_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (ne : i≠j)
    (two : (G.neighborFinset i∩G.neighborFinset x).card=2) (jpAll : G.neighborFinset j∩G.neighborFinset x=P)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let Q := A\P
    let F := univ.filter fun v => ∀ q∈Q,v∈G.neighborFinset q
    let S := A∪{i,j}
    let R := Sᶜ\F
    let T := G.neighborFinset i∩R
    T.card=3 ∧ (∀ t∈T,∀ u∈T,G.neighborFinset t=G.neighborFinset u) ∧
    T⊆G.neighborFinset j ∧ (∃ a∈P,(G.neighborFinset a∩R).card=4 ∧ Disjoint (G.neighborFinset a∩R) T ∧
      Disjoint (G.neighborFinset a∩R) (G.neighborFinset j∩R)) ∧
    (∀ a∈A,2≤(G.neighborFinset a∩R).card) := by
  classical
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A\P
  let Z : Finset V := {i,j}
  let S := A∪Z
  let F := univ.filter fun v => ∀ q∈Q,v∈N q
  let R := Sᶜ\F
  let I := mask G A i
  let J := mask G A j
  obtain ⟨di,dj,non,_,fc,rc,yd,rd,only,inS,fs,indepBound,cov,edges⟩ :=
    high_pair_frame_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj ne bad
  change I.card=2 at two; change J=P at jpAll
  change F.card=4 at fc; change R.card=8 at rc
  change ∀ y∈F.erase x,G.degree y=7 at yd
  change ∀ f∈F,N f⊆S at inS; change F⊆Sᶜ at fs
  change ∀ K⊆R,Independent G K → K.card≤4 at indepBound
  change (G.induce (R : Set V)).edgeFinset.card=8+I.card+J.card at edges
  change ∀ r∈R,G.degree r=8 at rd
  change ∀ t,G.degree t=7 → t∈P∪F.erase x at only
  change ∀ r∈R,∃ q∈Q,r∈N q at cov
  have sym {t w} (h : t∈N w) : w∈N t := symm_mem G h
  have size (t) : (N t).card=G.degree t := G.card_neighborFinset_eq_degree _
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have iz : Independent G Z := by
    intro a ha b hb
    simp only [Z,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    all_goals first | exact G.loopless.irrefl _ | exact non | exact fun e => non e.symm
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun t h m =>
    (mem_insert.mp m).elim (fun e => oi (e ▸ h)) (fun e => oj (mem_singleton.mp e ▸ h))
  have xm : x∈F := mem_filter.mpr ⟨mem_univ _,fun t tm => sym (mem_sdiff.mp tm).1⟩
  have rf : Disjoint R F := sdiff_disjoint
  have rfcover : R∪F=Sᶜ := sdiff_union_of_subset fs
  have rs : Disjoint R S := Finset.disjoint_left.mpr fun _ m => mem_compl.mp (mem_sdiff.mp m).1
  have sees (f) (fm : f∈F) (nx : f≠x) : ∃ z∈Z,z∈N f := by
    obtain ⟨t,tf,ta⟩ := not_subset.mp (show ¬N f⊆A from fun h => nx (unique f (equal_of_neighbor_subset G sat h)))
    exact ⟨t,(mem_union.mp (inS f fm tf)).resolve_left ta,tf⟩
  have part (t) : G.degree t=(mask G A t).card+(mask G Z t).card+(mask G R t).card+(mask G F t).card := by
    have h := mask_add G t S Sᶜ disjoint_compl_right
    rw [union_compl,show mask G univ t=N t by simp [mask,N],size,←rfcover,mask_add G t R F rf] at h
    change _=(mask G (A∪Z) t).card+_ at h
    rw [mask_add G t A Z az] at h; omega
  have amask {t} (ta : t∈A) : mask G A t=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
    ia t ta w (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have zmask {t} (tz : t∈Z) : mask G Z t=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
    iz t tz w (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have ip : I⊆P := fun t tm => Classical.byContradiction fun np => Finset.disjoint_left.mp mi (mem_inter.mp tm).1
    (mem_sdiff.mpr ⟨(mem_inter.mp tm).2,np⟩)
  have jp : J⊆P := fun t tm => Classical.byContradiction fun np => Finset.disjoint_left.mp mj (mem_inter.mp tm).1
    (mem_sdiff.mpr ⟨(mem_inter.mp tm).2,np⟩)
  have zi : i∈Z := mem_insert_self _ _
  have zj : j∈Z := mem_insert_of_mem (mem_singleton_self _)
  have zd (z) (zm : z∈Z) : G.degree z=8 := (mem_insert.mp zm).elim (fun e => e ▸ di) (fun e => mem_singleton.mp e ▸ dj)
  have zbound (z) (zm : z∈Z) : (mask G A z).card≤3 := by
    rcases mem_insert.mp zm with rfl|e
    · exact (card_le_card ip).trans_eq three
    · rw [mem_singleton.mp e]; exact (card_le_card jp).trans_eq three
  have zpos (z) (zm : z∈Z) : 2≤(mask G R z).card := by
    have sub : mask G F z⊆F.erase x := fun t m => mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp az (sym (e ▸ (mem_inter.mp m).1)) zm,(mem_inter.mp m).2⟩
    have b := card_le_card sub
    rw [card_erase_of_mem xm,fc] at b
    have h := part z; rw [zd z zm,zmask zm,card_empty] at h
    have := zbound z zm; omega
  have common4 (a) (ai : a∈I) (aj : a∈J) : (mask G R a).card=4 := by
    have aA := (mem_inter.mp ai).2
    have za : Z⊆N a := insert_subset (sym (mem_inter.mp ai).1) (singleton_subset_iff.mpr (sym (mem_inter.mp aj).1))
    have af : mask G F a={x} := by
      apply Subset.antisymm
      · intro f fm
        by_contra no
        obtain ⟨z,zm,zf⟩ := sees f (mem_inter.mp fm).2 (fun e => no (mem_singleton.mpr e))
        exact neighbor_independent G sat.prop a z f (za zm) (mem_inter.mp fm).1 ((G.mem_neighborFinset _ _).mp zf).symm
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨sym aA,xm⟩)
    have h := part a
    rw [low a (ip ai),amask aA,card_empty,show mask G Z a=Z from inter_eq_right.mpr za,show Z.card=2 from card_pair ne,
      af,card_singleton] at h
    omega


  let T := mask G R i
  have xni : x∉N i := fun m => oi (sym m)
  have iF : mask G F i=F.erase x := by
    apply Subset.antisymm
    · intro t m; exact mem_erase.mpr ⟨fun e => xni (e ▸ (mem_inter.mp m).1),(mem_inter.mp m).2⟩
    · intro y ym
      have yf := mem_of_mem_erase ym
      apply mem_inter.mpr; refine ⟨sym ?_,yf⟩
      by_contra ni
      obtain ⟨z,zm,zy⟩ := sees y yf (ne_of_mem_erase ym)
      have jy : j∈N y := (mem_insert.mp zm).elim (fun e => False.elim (ni (e ▸ zy))) (fun e => mem_singleton.mp e ▸ zy)
      have yn : N y⊆Q∪{j} := by
        intro t tm
        rcases mem_union.mp (inS y yf tm) with ta|tz
        · exact mem_union_left _ (mem_sdiff.mpr ⟨ta,fun tp => neighbor_independent G sat.prop y j t jy tm
            ((G.mem_neighborFinset _ _).mp (mem_inter.mp (jpAll.symm ▸ tp)).1)⟩)
        · exact mem_union_right _ ((mem_insert.mp tz).resolve_left (fun e => ni (e ▸ tm)))
      have b := card_le_card yn
      have c : Q.card=5 := by change (A\P).card=5; rw [card_sdiff_of_subset inside,show A.card=8 from (size x).trans dx,three]
      have b2 := card_union_le Q ({j}:Finset V)
      rw [card_singleton,c] at b2; rw [size,yd y ym] at b; omega
  have tc : T.card=3 := by
    have h := part i
    rw [di,zmask zi,card_empty,iF,card_erase_of_mem xm,fc] at h
    change (mask G A i).card=2 at two
    change (mask G R i).card=3
    omega
  have twin (t) (tm : t∈T) : ∃ u∈T,u≠t ∧ N u=N t := by
    have tr := (mem_inter.mp tm).2
    have it := sym (mem_inter.mp tm).1
    have few : ((N t).filter fun v => G.degree v=7)⊆P\I := by
      intro u um
      obtain ⟨ut,du⟩ := mem_filter.mp um
      have up := (mem_union.mp (only u du)).resolve_right (fun uy => Finset.disjoint_left.mp rs tr
        (inS u (mem_of_mem_erase uy) (sym ut)))
      exact mem_sdiff.mpr ⟨up,fun ui => neighbor_independent G sat.prop t i u it ut
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp ui).1)⟩
    have c := card_le_card few; rw [card_sdiff_of_subset ip,three,two] at c
    by_contra! no
    apply (by omega : ¬3≤((N t).filter fun v => G.degree v=7).card)
    apply Double85.singleton_three_seven_85 G sat order mass cap floor t (rd t tr) _ bad
    intro u eq
    change N u=N t at eq
    by_contra diff
    have qt := cov t tr
    obtain ⟨q,qm,tq⟩ := qt
    have qu : q∈N u := eq.symm ▸ sym tq
    have us : u∉S := by
      intro m
      rcases mem_union.mp m with ua|uz
      · exact ia u ua q (mem_sdiff.mp qm).1 ((G.mem_neighborFinset _ _).mp qu)
      · exact (mem_insert.mp uz).elim (fun e => Finset.disjoint_left.mp mi (e ▸ qu) qm)
          (fun e => Finset.disjoint_left.mp mj (mem_singleton.mp e ▸ qu) qm)
    have ur : u∈R := mem_sdiff.mpr ⟨mem_compl.mpr us,fun uf => (mem_sdiff.mp tr).2
      (mem_filter.mpr ⟨mem_univ _,fun q hq => sym (eq ▸ sym ((mem_filter.mp uf).2 q hq))⟩)⟩
    exact no u (mem_inter.mpr ⟨sym (eq.symm ▸ it),ur⟩) diff eq
  have equal (t) (tm : t∈T) (u) (um : u∈T) : N t=N u := by
    by_contra diff
    obtain ⟨a,am,at',ea⟩ := twin t tm
    obtain ⟨b,bm,bu,eb⟩ := twin u um
    have d : Disjoint ({a,t}:Finset V) {b,u} := by
      apply Finset.disjoint_left.mpr
      intro v m n
      have l : N v=N t := (mem_insert.mp m).elim (fun e => e ▸ ea) (fun e => mem_singleton.mp e ▸ rfl)
      have r : N v=N u := (mem_insert.mp n).elim (fun e => e ▸ eb) (fun e => mem_singleton.mp e ▸ rfl)
      exact diff (l.symm.trans r)
    have bnd := card_le_card (union_subset (insert_subset am (singleton_subset_iff.mpr tm)) (insert_subset bm (singleton_subset_iff.mpr um)))
    rw [card_union_of_disjoint d,card_pair at',card_pair bu,tc] at bnd
    omega
  obtain ⟨a,ai⟩ := card_pos.mp (show 0<I.card by omega)
  have aj : a∈J := jpAll.symm ▸ ip ai
  let U := mask G R a
  have uc : U.card=4 := common4 a ai aj
  have ut : Disjoint U T := mask_disjoint G sat.prop R ((G.mem_neighborFinset _ _).mp (mem_inter.mp ai).1).symm
  have uj : Disjoint U (mask G R j) := mask_disjoint G sat.prop R ((G.mem_neighborFinset _ _).mp (mem_inter.mp aj).1).symm
  have meet : ∃ t∈T,t∈N j := by
    by_contra! no
    have inc : mask G R j ⊆ R\(U∪T) := fun t m => mem_sdiff.mpr ⟨(mem_inter.mp m).2,
      fun h => (mem_union.mp h).elim (fun u => Finset.disjoint_left.mp uj u m) (fun tT => no t tT (mem_inter.mp m).1)⟩
    have b := card_le_card inc
    rw [card_sdiff_of_subset (union_subset (show U⊆R from inter_subset_right) (show T⊆R from inter_subset_right)),rc,
      card_union_of_disjoint ut,uc,tc] at b
    have := zpos j zj; omega
  obtain ⟨t,tm,tj⟩ := meet
  refine ⟨tc,equal,(fun u um => sym (equal t tm u um ▸ sym tj)),⟨a,ip ai,uc,ut,uj⟩,?_⟩
  intro v vm
  have h := part v
  rw [amask vm,card_empty,zero_add] at h
  have f4 := (card_le_card (show mask G F v⊆F from inter_subset_right)).trans_eq fc
  by_cases vi : v∈I
  · change 2≤(mask G R v).card
    have := common4 v vi (jpAll.symm ▸ ip vi); omega
  · have zsub : mask G Z v⊆{j} := fun w m => (mem_insert.mp (mem_inter.mp m).2).resolve_left (fun e =>
      vi (mem_inter.mpr ⟨sym (e ▸ (mem_inter.mp m).1),vm⟩))
    have z1 := card_le_card zsub; rw [card_singleton] at z1
    have := floor v; change 2≤(mask G R v).card; omega

#print axioms five_attachment_twins_85

/-- A twin triple and the residual edge count give a cut for five attachments. -/
theorem five_attachment_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (ne : i≠j)
    (two : (G.neighborFinset i∩G.neighborFinset x).card=2) (jpAll : G.neighborFinset j∩G.neighborFinset x=P) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A\P
  let Z : Finset V := {i,j}
  let S := A∪Z
  let F := univ.filter fun v => ∀ q∈Q,v∈N q
  let R := Sᶜ\F
  let T := mask G R i
  obtain ⟨_,_,_,_,fc,rc,yd,_,_,_,fs,indepBound,_,edges⟩ :=
    high_pair_frame_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj ne bad
  obtain ⟨tc,equal,jT,a,aa⟩ :=
    five_attachment_twins_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj ne two jpAll bad
  obtain ⟨a,ap,uc,ut,uj⟩ := a
  let U := mask G R a
  change T.card=3 at tc; change U.card=4 at uc; change Disjoint U T at ut
  change F.card=4 at fc; change R.card=8 at rc; change F⊆Sᶜ at fs
  change ∀ y∈F.erase x,G.degree y=7 at yd
  change ∀ K⊆R,Independent G K → K.card≤4 at indepBound
  change ∀ v∈A,2≤(mask G R v).card at aa
  change ∀ t∈T,∀ u∈T,N t=N u at equal
  change T⊆N j at jT
  rw [two,jpAll,three] at edges
  change (G.induce (R : Set V)).edgeFinset.card=13 at edges
  have sym {t w} (h : t∈N w) : w∈N t := symm_mem G h
  have tr : T⊆R := inter_subset_right
  have ur : U⊆R := inter_subset_right
  have ir (v) : Independent G (mask G R v) := fun r rm s sm => neighbor_independent G sat.prop v r s (mem_inter.mp rm).1 (mem_inter.mp sm).1
  have ia : Independent G A := fun r rm s sm => neighbor_independent G sat.prop x r s rm sm
  have singleton (v : V) : Independent G {v} := by
    intro r rm s sm
    rw [mem_singleton.mp rm,mem_singleton.mp sm]; exact G.loopless.irrefl _
  obtain ⟨t,tm⟩ := card_pos.mp (show 0<T.card by omega)
  let B := N t
  have ib : Independent G B := fun r rm s sm => neighbor_independent G sat.prop t r s rm sm
  have same (v) (vm : v∈T) : N v=B := equal v vm t tm
  have zB : Z⊆B := insert_subset (sym (mem_inter.mp tm).1) (singleton_subset_iff.mpr (sym (jT tm)))
  let C := (A∪T)\B
  have avoid (v) (vb : v∉B) (r) (rm : r∈T) : ¬G.Adj r v := fun e => vb (same r rm ▸ ((G.mem_neighborFinset _ _).mpr e))
  have ic : Independent G C := by
    intro r rm s sm e
    rcases mem_union.mp (mem_sdiff.mp rm).1 with ra|rt
    · rcases mem_union.mp (mem_sdiff.mp sm).1 with sa|st
      · exact ia r ra s sa e
      · exact avoid r (mem_sdiff.mp rm).2 s st e.symm
    · exact avoid s (mem_sdiff.mp sm).2 r rt e
  have diff : (R\(U∪T)).card=1 := by
    rw [card_sdiff_of_subset (union_subset ur tr),rc,card_union_of_disjoint ut,uc,tc]
  obtain ⟨w,one⟩ := card_eq_one.mp diff
  have wm : w∈R\(U∪T) := one.symm ▸ mem_singleton_self w
  have wr := (mem_sdiff.mp wm).1
  have wout := (mem_sdiff.mp wm).2
  have cover : (U∪T)∪{w}=R := by rw [←one,union_sdiff_of_subset (union_subset ur tr)]
  let W := R∪S
  have coverW (v) (vm : v∈W) (vb : v∉B) : v∈C ∨ v∈U\B ∨ v=w := by
    rcases mem_union.mp vm with vr|vs
    · rcases mem_union.mp (cover.symm ▸ vr) with m|vw
      · exact (mem_union.mp m).elim (fun vu => Or.inr (Or.inl (mem_sdiff.mpr ⟨vu,vb⟩)))
          (fun vt => Or.inl (mem_sdiff.mpr ⟨mem_union_right _ vt,vb⟩))
      · exact Or.inr (Or.inr (mem_singleton.mp vw))
    · exact (mem_union.mp vs).elim (fun va => Or.inl (mem_sdiff.mpr ⟨mem_union_left _ va,vb⟩)) (fun vz => False.elim (vb (zB vz)))
  have xm : x∈F := mem_filter.mpr ⟨mem_univ _,fun q qm => sym (mem_sdiff.mp qm).1⟩
  have clear : Disjoint W F := disjoint_union_left.mpr ⟨sdiff_disjoint,disjoint_compl_right.mono_right fs⟩
  have coverAll : W∪F=univ := by
    change (R∪S)∪F=univ
    rw [union_right_comm,show R∪F=Sᶜ from sdiff_union_of_subset fs,union_comm,union_compl]
  have finish (d) (dr : d∈R) (D : Finset V) (indD : Independent G D)
      (ok : ∀ v∈W,v≠d → v∉B → v∈D) : False := by
    let c (v : V) := decide (v∈B)
    have cut : lossOn G (W.erase d) c=0 := by
      apply sum_eq_zero; intro v vm
      apply sum_eq_zero; intro r rm
      simp only [mono,ite_eq_right_iff,Nat.one_ne_zero,imp_false]
      rintro ⟨e,colors⟩
      by_cases vb : v∈B
      · have rb : r∈B := by simpa [c,vb] using colors
        exact ib v vb r rb e
      · have rb : r∉B := by simpa [c,vb] using colors
        exact indD v (ok v (mem_of_mem_erase vm) (ne_of_mem_erase vm) vb)
          r (ok r (mem_of_mem_erase rm) (ne_of_mem_erase rm) rb) e
    have dm : d∈W := mem_union_left _ dr
    obtain ⟨c',g⟩ := extend_cut G (W.erase d) {d} c (Finset.disjoint_left.mpr
      fun v hv m => ne_of_mem_erase hv (mem_singleton.mp m))
    have restore : W.erase d∪{d}=W := by ext v; simp only [mem_union,mem_erase,mem_singleton]; constructor <;> grind
    rw [restore,sum_singleton,cut,zero_add] at g
    obtain ⟨c'',gg⟩ := extend_cut G W F c' clear
    rw [coverAll] at gg
    have budget := sum_erase_add F (fun s => 2*(G.degree s/2)) xm
    rw [sum_congr (s₁:=F.erase x) rfl (fun y ym => show 2*(G.degree y/2)=6 by rw [yd y ym]),
      sum_const,Nat.nsmul_eq_mul,card_erase_of_mem xm,fc,dx] at budget
    exact bad ⟨c'',by have := cap d; omega⟩
  by_cases empty : U\B=∅
  · apply finish w wr C ic
    intro v vm neq vb
    rcases coverW v vm vb with m|m|e
    · exact m
    · exact False.elim (notMem_empty _ (empty ▸ m))
    · exact False.elim (neq e)
  obtain ⟨u,um⟩ := nonempty_iff_ne_empty.mpr empty
  have ur' := ur (mem_sdiff.mp um).1
  have itn : Independent G (T∪(U\B)) := ind_union G _ _ (ir i) (fun r rm s sm => ir a r (mem_sdiff.mp rm).1 s (mem_sdiff.mp sm).1)
    (fun r rm v vm => avoid v (mem_sdiff.mp vm).2 r rm)
  have bnd := indepBound _ (union_subset tr (sdiff_subset.trans ur)) itn
  rw [card_union_of_disjoint (ut.symm.mono_right sdiff_subset),tc] at bnd
  have ux : ∀ v∈U\B,v=u := fun v vm => card_le_one.mp (by omega) v vm u um
  have alt (v) (vm : v∈W) (nu : v≠u) (vb : v∉B) : v∈C ∨ v=w :=
    (coverW v vm vb).elim Or.inl (fun h => Or.inr (h.resolve_left fun m => nu (ux v m)))
  by_cases wb : w∈B
  · exact finish u ur' C ic (fun v vm nu vb => (alt v vm nu vb).resolve_right fun e => vb (e.symm ▸ wb))
  have noneT : mask G T w=∅ := eq_empty_iff_forall_notMem.mpr fun r rm =>
    avoid w wb r (mem_inter.mp rm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp rm).1).symm
  have allU : U⊆N w := by
    have s3 (r) (rm : r∈T) : (mask G U r).card≤3 := by
      have sub : mask G U r⊆U.erase u := fun v m => mem_erase.mpr ⟨fun e => (mem_sdiff.mp um).2
        (same r rm ▸ (e ▸ (mem_inter.mp m).1)),(mem_inter.mp m).2⟩
      have b := card_le_card sub
      rwa [card_erase_of_mem (mem_sdiff.mp um).1,uc] at b
    have b := sum_le_sum s3
    rw [sum_const,Nat.nsmul_eq_mul,tc] at b
    have vol := FiveHighParts.induced_volume G R
    change (∑ r∈R,(mask G R r).card)=2*(G.induce (R : Set V)).edgeFinset.card at vol
    rw [edges] at vol
    have inner := volume_union G U T ut
    rw [independent_zero G U (ir a),independent_zero G T (ir i)] at inner
    have outer := volume_union G (U∪T) {w} (Finset.disjoint_left.mpr fun v vm vw => wout (mem_singleton.mp vw ▸ vm))
    rw [cover,vol,independent_zero G {w} (singleton w),sum_singleton,mask_add G w U T ut,noneT,card_empty] at outer
    have eq : mask G U w=U := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact inter_eq_right.mp eq
  have safe (v) (vm : v∈C) : ¬G.Adj w v := by
    intro e
    have vb := (mem_sdiff.mp vm).2
    rcases mem_union.mp (mem_sdiff.mp vm).1 with va|vt
    · have sub : mask G R v⊆{w} := by
        intro r rm
        rcases mem_union.mp (cover.symm ▸ (mem_inter.mp rm).2) with m|m
        · rcases mem_union.mp m with ru|rt
          · exact False.elim (neighbor_independent G sat.prop w v r ((G.mem_neighborFinset _ _).mpr e)
              (allU ru) ((G.mem_neighborFinset _ _).mp (mem_inter.mp rm).1))
          · exact False.elim (avoid v vb r rt ((G.mem_neighborFinset _ _).mp (mem_inter.mp rm).1).symm)
        · exact m
      have b := card_le_card sub
      rw [card_singleton] at b
      have := aa v va; omega
    · exact avoid w wb v vt e.symm
  exact finish u ur' ({w}∪C) (ind_union G _ _ (singleton w) ic (fun v vm r rm => mem_singleton.mp vm ▸ safe r rm))
    (fun v vm nu vb => (alt v vm nu vb).elim (mem_union_right _) (fun e => mem_union_left _ (mem_singleton.mpr e)))

#print axioms five_attachment_cut_85

/-- A singleton root with three degree-seven neighbours gives the desired cut. -/
theorem three_low_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := G.neighborFinset x
  let E := Aᶜ.filter fun v => Disjoint (G.neighborFinset v) (A\P)
  obtain ⟨ec,_⟩ := FiveLow85.forced_exterior_pair_85 G sat order mass cap floor x dx unique P inside three low full bad
  change E.card=2 at ec
  obtain ⟨i,im⟩ := card_pos.mp (show 0<E.card by omega)
  obtain ⟨j,jm,ji⟩ := Finset.exists_mem_ne (s:=E) (by omega) i
  have oi := mem_compl.mp (mem_filter.mp im).1
  have oj := mem_compl.mp (mem_filter.mp jm).1
  have mi := (mem_filter.mp im).2
  have mj := (mem_filter.mp jm).2
  obtain ⟨_,_,_,shape,_⟩ := high_pair_frame_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj ji.symm bad
  apply bad
  rcases shape with ⟨eq1,eq2⟩|⟨n,eq⟩|⟨n,eq⟩
  · exact six_attachment_cut_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj ji.symm eq1 eq2
  · exact five_attachment_cut_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj ji.symm n eq
  · exact five_attachment_cut_85 G sat order mass cap floor x dx unique P inside three low full j i oj oi mj mi ji n eq

#print axioms three_low_cut_85

/-- Every full-degree vertex of unique neighbourhood type in an obstruction sees four or more low vertices. -/
theorem singleton_four_seven_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    4≤((G.neighborFinset x).filter fun v => G.degree v=7).card := by
  classical
  let P := (G.neighborFinset x).filter fun v => G.degree v=7
  change 4≤P.card
  have atLeast := Double85.singleton_three_seven_85 G sat order mass cap floor x dx unique bad
  change 3≤P.card at atLeast
  by_contra no
  have three : P.card=3 := by omega
  apply bad (three_low_cut_85 G sat order mass cap floor x dx unique P (filter_subset _ _) three (fun t m => (mem_filter.mp m).2) ?_)
  intro y ym
  have yn : G.degree y≠7 := fun eq => (mem_sdiff.mp ym).2 (mem_filter.mpr ⟨(mem_sdiff.mp ym).1,eq⟩)
  have := cap y; have := floor y; omega

#print axioms singleton_four_seven_85

/-- Two full vertices of unique neighbourhood type share at least two low neighbours in any obstruction. -/
theorem singleton_low_overlap_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x y : V) (dx : G.degree x=8) (dy : G.degree y=8)
    (ux : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (uy : ∀ v,G.neighborFinset v=G.neighborFinset y → v=y)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let lowRow (v : V) := (G.neighborFinset v).filter fun a => G.degree a=7
    2≤(lowRow x∩lowRow y).card ∧ ¬G.Adj x y := by
  classical
  intro lowRow
  have hx : 4≤(lowRow x).card := singleton_four_seven_85 G sat order mass cap floor x dx ux bad
  have hy : 4≤(lowRow y).card := singleton_four_seven_85 G sat order mass cap floor y dy uy bad
  have budget := six_low G order mass cap (lowRow x∪lowRow y) (fun a h => (mem_union.mp h).elim
    (fun m => (mem_filter.mp m).2) (fun m => (mem_filter.mp m).2))
  have eq := card_union_add_card_inter (lowRow x) (lowRow y)
  have overlap : 2≤(lowRow x∩lowRow y).card := by omega
  obtain ⟨a,am⟩ := card_pos.mp (show 0<(lowRow x∩lowRow y).card by omega)
  exact ⟨overlap,neighbor_independent G sat.prop a x y (symm_mem G (mem_filter.mp (mem_inter.mp am).1).1)
    (symm_mem G (mem_filter.mp (mem_inter.mp am).2).1)⟩

#print axioms singleton_low_overlap_85
end Erdos23AdjacentNine.PairHigh85
