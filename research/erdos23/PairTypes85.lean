import FiveLow85

/-! Independent exterior pairs with a degree-seven endpoint at 85 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PairTypes85
open private Independent mask mask_add mask_disjoint neighbor_independent maximum_family transfer
  equal_of_neighbor_subset complete_to_independent volume_union volume_peel independent_zero loss_by_sides
  split_row_coloring internal_sum FiveHighParts.induced_volume from AdjacentNine
open private ind_union from FiveAvoid85
open private six_low symm_mem from FivePair85
open private fiberSum from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A low exterior endpoint in an obstruction forces a second low endpoint,
one of two attachment patterns, and a four-by-four remainder with fourteen edges. -/
theorem low_pair_profile_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (ne : i≠j) (di : G.degree i=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let Q := A\P
    let F := univ.filter fun v => ∀ q∈Q,v∈G.neighborFinset q
    let S := A∪{i,j}
    let R := Sᶜ\F
    let I := G.neighborFinset i∩A
    let J := G.neighborFinset j∩A
    G.degree j=7 ∧ ¬G.Adj i j ∧
    ((I.card=1 ∧ J=P) ∨ (J.card=1 ∧ I=P) ∨ (I.card=2 ∧ I=J)) ∧
    F.card=4 ∧ (∀ f∈F,G.neighborFinset f⊆S) ∧ (G.induce (R : Set V)).edgeFinset.card=14 ∧
    ∃ q∈Q,∃ v∈Q,
      (∀ t∈Q,G.neighborFinset t=G.neighborFinset q ∨ G.neighborFinset t=G.neighborFinset v) ∧
      let L := G.neighborFinset q∩R
      let H := G.neighborFinset v∩R
      L.card=4 ∧ H.card=4 ∧ Disjoint L H ∧ L∪H=R := by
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
  obtain ⟨ec,ind⟩ := FiveLow85.forced_exterior_pair_85 G sat order mass cap floor x dx unique P inside three low full bad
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
  let M := insert i P
  have im : M⊆S := insert_subset (mem_union_right _ (mem_insert_self _ _)) (inside.trans subset_union_left)
  have four : M.card=4 := by change (insert i P).card=4; rw [card_insert_of_notMem (fun h => oi (inside h)),three]
  have dm (v) (m : v∈M) : G.degree v=7 := (mem_insert.mp m).elim (fun e => e ▸ di) (low v)
  have yd : Disjoint Y M := Finset.disjoint_left.mpr fun v vy vm => outs v (mem_of_mem_erase vy) (im vm)
  obtain ⟨y,hy,dy⟩ : ∃ y∈Y,G.degree y=8 := by
    by_contra! no
    have all := six_low G order mass cap (Y∪M) (fun v h => (mem_union.mp h).elim (fun vy => by
      have := no v vy; have := floor v; have := cap v; omega) (dm v))
    rw [card_union_of_disjoint yd,four] at all
    omega
  have iy : Independent G ({i,j} : Finset V) := fun u hu v hv => ind u (pair.symm ▸ hu) v (pair.symm ▸ hv)
  have cut := transfer G A {i,j} dis ia iy
  rw [weight,sum_pair ne,sum_pair ne,di,mass] at cut
  change lossOn G univ (fun v => decide (v∈S))+2*(61+(7+G.degree j))=2*85+4*(I.card+J.card) at cut
  have far : 34<lossOn G univ (fun v => decide (v∈S)) := Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  have ji := floor j
  have minSum : 4≤I.card+J.card := by omega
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
  have ip : I⊆P := maskSub i hi
  have jp : J⊆P := maskSub j hj
  have ic := card_le_card ip
  have jc := card_le_card jp
  have cast (v : V) (h : v∈N y) : v∈G.neighborFinset y := h
  have possible : (I.card=1 ∧ J=P) ∨ (J.card=1 ∧ I=P) ∨ (I.card=2 ∧ I=J) := by
    have meets := sees y hy
    rw [pair] at meets
    by_cases yi : i∈N y <;> by_cases yj : j∈N y
    · have ys : mask G {i,j} y={i,j} := inter_eq_right.mpr (insert_subset yi (singleton_subset_iff.mpr yj))
      rw [ys,card_pair ne] at tsize
      have ii := card_le_card (blocked yi); have jj := card_le_card (blocked yj)
      change I.card≤T.card at ii; change J.card≤T.card at jj
      have ei : I=T := eq_of_subset_of_card_le (blocked yi) (show T.card≤I.card by omega)
      have ej : J=T := eq_of_subset_of_card_le (blocked yj) (show T.card≤J.card by omega)
      exact Or.inr (Or.inr ⟨by omega,ei.trans ej.symm⟩)
    · have ys : mask G {i,j} y={i} := by ext v; simp [mask,inter_insert_of_mem (cast _ yi),show j∉G.neighborFinset y from yj]
      rw [ys,card_singleton] at tsize
      have h := card_le_card (blocked yi); change I.card≤T.card at h
      exact Or.inl ⟨by omega,eq_of_subset_of_card_le jp (by omega)⟩
    · have ys : mask G {i,j} y={j} := by ext v; simp [mask,show i∉G.neighborFinset y from yi,cast _ yj]
      rw [ys,card_singleton] at tsize
      have h := card_le_card (blocked yj); change J.card≤T.card at h
      exact Or.inr (Or.inl ⟨by omega,eq_of_subset_of_card_le ip (by omega)⟩)
    · obtain ⟨t,ht⟩ := meets
      exact False.elim ((mem_insert.mp (mem_inter.mp ht).2).elim (fun e => yi (e ▸ (mem_inter.mp ht).1))
        (fun m => yj (mem_singleton.mp m ▸ (mem_inter.mp ht).1)))
  have add : I.card+J.card=4 := by
    rcases possible with ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩
    · rw [h,e,three]
    · rw [h,e,three]
    · rw [←e,h]
  have dj : G.degree j=7 := by omega
  have cost : lossOn G univ (fun v => decide (v∈S))=36 := by omega
  have volS := volume_union G A {i,j} dis
  rw [independent_zero G A ia,independent_zero G {i,j} iy,sum_pair ne] at volS
  change (∑ t∈S,(mask G S t).card)=0+0+2*(I.card+J.card) at volS
  have loss := loss_by_sides G S
  have vt : (∑ r∈Sᶜ,(mask G Sᶜ r).card)=28 := by omega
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
  have edges : (G.induce (R : Set V)).edgeFinset.card=14 := by omega
  have qin {q} (h : q∈Q) : q∈A := (mem_sdiff.mp h).1
  have sym {v w} (h : v∈N w) : w∈N v := symm_mem G h
  have size (v) : (N v).card=G.degree v := G.card_neighborFinset_eq_degree _
  have qout (q) (hq : q∈Q) : Disjoint (N q) M := Finset.disjoint_left.mpr fun w wn wm =>
    (mem_insert.mp wm).elim (fun e => Finset.disjoint_left.mp mi (sym (e ▸ wn)) hq)
      (fun wp => ia q (qin hq) w (inside wp) ((G.mem_neighborFinset _ _).mp wn))
  have repeats (q) (qm : q∈Q) : ∃ v∈Q,v≠q ∧ N v=N q := by
    by_contra! single
    have uq (v) (eq : N v=N q) : v=q := by
      have vA : v∈A := sym (eq.symm ▸ sym (qin qm))
      have dv : G.degree v=8 := (size v).symm.trans ((congrArg Finset.card eq).trans ((size q).trans (full q qm)))
      exact Classical.byContradiction fun ne => single v (mem_sdiff.mpr ⟨vA,fun m => by have := low v m; omega⟩) ne eq
    let D := (N q).filter fun v => G.degree v=7
    have threeD := Double85.singleton_three_seven_85 G sat order mass cap floor q (full q qm) uq bad
    change 3≤D.card at threeD
    have dis : Disjoint D M := (qout q qm).mono_left (filter_subset _ _)
    have bound := six_low G order mass cap (D∪M) (fun v h => (mem_union.mp h).elim (fun vd => (mem_filter.mp vd).2) (dm v))
    rw [card_union_of_disjoint dis,four] at bound
    omega
  let D := Q.image N
  have mult (d) (hd : d∈D) : 2≤(Q.filter fun v => N v=d).card := by
    obtain ⟨q,qm,rfl⟩ := mem_image.mp hd
    obtain ⟨v,vm,vq,same⟩ := repeats q qm
    have sub : {v,q}⊆Q.filter (fun t => N t=N q) := insert_subset (mem_filter.mpr ⟨vm,same⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨qm,rfl⟩))
    simpa only [card_pair vq] using card_le_card sub
  have multiBound := sum_le_sum mult
  rw [sum_const,Nat.nsmul_eq_mul] at multiBound
  have total := fiberSum G Q
  change (∑ d∈D,(Q.filter fun v => N v=d).card)=Q.card at total
  have two : D.card≤2 := by omega
  have bsize : B.card=12 := by omega
  let q := q0
  have qm : q∈Q := q0m
  have qsize : (N q).card=8 := (G.card_neighborFinset_eq_degree _).trans (full q qm)
  have outside : ¬ B⊆N q := fun s => by have := card_le_card s; omega
  obtain ⟨r,rb,notq⟩ := not_subset.mp outside
  obtain ⟨v,vm,rv⟩ := mem_biUnion.mp rb
  have vs : (N v).card=8 := (G.card_neighborFinset_eq_degree _).trans (full v vm)
  have diff : N q≠N v := fun e => notq (e.symm ▸ rv)
  have form : D={N q,N v} := by
    apply (eq_of_subset_of_card_le (insert_subset (mem_image_of_mem _ qm)
      (singleton_subset_iff.mpr (mem_image_of_mem _ vm))) ?_).symm
    rwa [card_pair diff]
  have either (t) (tm : t∈Q) : N t=N q ∨ N t=N v := by
    have dt : N t∈D := mem_image_of_mem _ tm
    simpa only [form,mem_insert,mem_singleton] using dt
  have bform : N q∪N v=B := by
    apply Subset.antisymm (union_subset (subset_biUnion_of_mem N qm) (subset_biUnion_of_mem N vm))
    intro t tb
    obtain ⟨w,wm,tw⟩ := mem_biUnion.mp tb
    exact (either w wm).elim (fun e => mem_union_left _ (e ▸ tw)) (fun e => mem_union_right _ (e ▸ tw))
  have fform : F=N q∩N v := by
    ext t
    constructor
    · intro h; exact mem_inter.mpr ⟨(mem_filter.mp h).2 q qm,(mem_filter.mp h).2 v vm⟩
    · intro h
      refine mem_filter.mpr ⟨mem_univ _,fun w wm => ?_⟩
      exact (either w wm).elim (fun e => e.symm ▸ (mem_inter.mp h).1) (fun e => e.symm ▸ (mem_inter.mp h).2)
  have counted := card_union_add_card_inter (N q) (N v)
  rw [bform,←fform,qsize,vs,bsize] at counted
  have fc : F.card=4 := by omega
  have bs : B=Sᶜ := by
    apply eq_of_subset_of_card_le ?_ (by rw [card_compl,order,sc,bsize])
    intro t tm
    refine mem_compl.mpr (fun h => ?_)
    rcases mem_union.mp h with ta|te
    · exact mem_compl.mp (subB tm) ta
    · have e : t∈E := pair.symm ▸ te
      rw [be] at e; exact (mem_sdiff.mp e).2 tm
  have sides (t) (tm : t∈Q) : N t∩R=N t\F := by
    ext w
    constructor
    · exact fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).2⟩
    · intro h
      have wb : w∈B := mem_biUnion.mpr ⟨t,tm,(mem_sdiff.mp h).1⟩
      exact mem_inter.mpr ⟨(mem_sdiff.mp h).1,mem_sdiff.mpr ⟨bs ▸ wb,(mem_sdiff.mp h).2⟩⟩
  have sidecard (t) (tm : t∈Q) : (N t∩R).card=4 := by
    have sub : F⊆N t := fun f m => (mem_filter.mp m).2 t tm
    rw [sides t tm,card_sdiff_of_subset sub,size,full t tm,fc]
  refine ⟨dj,non,possible,fc,inS,edges,q,qm,v,vm,either,sidecard q qm,sidecard v vm,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro t hl hh
    exact (show t∉F from (mem_sdiff.mp (mem_inter.mp hl).2).2) (fform.symm ▸ mem_inter.mpr ⟨(mem_inter.mp hl).1,(mem_inter.mp hh).1⟩)
  · change (N q∩R)∪(N v∩R)=R
    rw [←union_inter_distrib_right,bform,bs]
    exact inter_eq_right.mpr sdiff_subset

#print axioms low_pair_profile_85

private theorem trace_product (ht : G.CliqueFree 3) (L H : Finset V) (lc : L.card=4) (hc : H.card=4)
    (density : (∑ l∈L,(mask G H l).card)=14) (v : V) : (mask G L v).card*(mask G H v).card≤2 := by
  classical
  let a (v : V) := (mask G L v).card
  let b (v : V) := (mask G H v).card
  let pay (l : V) := 4-b l
  have b4 (v) : b v≤4 := (card_le_card (show mask G H v⊆H from inter_subset_right)).trans_eq hc
  have holes : (∑ l∈L,pay l)=2 := by
    have h := sum_congr (s₁:=L) rfl (fun l _ => show pay l+b l=4 from Nat.sub_add_cancel (b4 l))
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,lc] at h
    change (∑ l∈L,b l)=14 at density
    omega
  have charge (v) : a v*b v≤∑ l∈mask G L v,pay l := by
    have h := sum_le_sum (s:=mask G L v) (fun l hl => show b v≤pay l by
      have k := card_le_card (show mask G H v ∪ mask G H l ⊆ H from union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint (mask_disjoint G ht H ((G.mem_neighborFinset _ _).mp (mem_inter.mp hl).1)),hc] at k
      change (mask G H v).card≤4-(mask G H l).card
      omega)
    rwa [sum_const,Nat.nsmul_eq_mul] at h
  have budget (T : Finset V) (sub : T⊆L) : (∑ l∈T,pay l)≤2 := by
    rw [←holes]; exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  exact (charge v).trans (budget _ inter_subset_right)

/-- A pair of nonadjacent exterior vertices with a degree-seven endpoint gives a cut. -/
theorem low_exterior_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (ne : i≠j) (di : G.degree i=7)
    : ∃ c : V → Bool,lossOn G univ c≤34 := by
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
  obtain ⟨dj,non,shape,fc,inS,edges,q,qm,v,vm,either,l0,h0,dis0,cov0⟩ :=
    low_pair_profile_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj ne di bad
  change (I.card=1 ∧ J=P) ∨ (J.card=1 ∧ I=P) ∨ (I.card=2 ∧ I=J) at shape
  change F.card=4 at fc
  change ∀ f∈F,N f⊆S at inS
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
  have fs : F⊆Sᶜ := by
    intro f fm
    have fq : f∈N q := (mem_filter.mp fm).2 q qm
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with a|z
    · exact ia q (mem_sdiff.mp qm).1 f a ((G.mem_neighborFinset _ _).mp fq)
    · rcases mem_insert.mp z with eq|eq
      · exact Finset.disjoint_left.mp mi (eq ▸ sym fq) qm
      · exact Finset.disjoint_left.mp mj (mem_singleton.mp eq ▸ sym fq) qm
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
  have zd (z) (zm : z∈Z) : G.degree z=7 := (mem_insert.mp zm).elim (fun e => e ▸ di) (fun e => mem_singleton.mp e ▸ dj)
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
  obtain ⟨a,ai,aj⟩ : ∃ a,a∈I ∧ a∈J := by
    rcases shape with ⟨one,eq⟩|⟨one,eq⟩|⟨two,eq⟩
    · obtain ⟨a,h⟩ := card_pos.mp (show 0<I.card by omega); exact ⟨a,h,eq.symm ▸ ip h⟩
    · obtain ⟨a,h⟩ := card_pos.mp (show 0<J.card by omega); exact ⟨a,eq.symm ▸ jp h,h⟩
    · obtain ⟨a,h⟩ := card_pos.mp (show 0<I.card by omega); exact ⟨a,h,eq ▸ h⟩
  let L0 := mask G R q
  let H0 := mask G R v
  change L0.card=4 at l0; change H0.card=4 at h0; change Disjoint L0 H0 at dis0; change L0∪H0=R at cov0
  have indR (t) : Independent G (mask G R t) := fun u hu w hw => neighbor_independent G sat.prop t u w (mem_inter.mp hu).1 (mem_inter.mp hw).1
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
      rcases either t tm with e|e
      · change (G.neighborFinset t∩R).card=4
        rw [e]; exact l0
      · change (G.neighborFinset t∩R).card=4
        rw [e]; exact h0
    rcases pure t sz with tl|th
    · simp [pay,sideH t tl]
    · simp [pay,mask_add G t L Z la,tz,sideL t th]
  let D := F.filter fun f => G.degree f=7
  have dsub : D⊆F := filter_subset _ _
  have dd (f) (fm : f∈D) : G.degree f=7 := (mem_filter.mp fm).2
  have eLow : ∀ t∈P∪Z,G.degree t=7 := fun t tm => (mem_union.mp tm).elim (low t) (zd t)
  have pm : P∪Z⊆S := union_subset (inside.trans subset_union_left) subset_union_right
  have pd : Disjoint (P∪Z) D := Finset.disjoint_left.mpr fun t tm td => mem_compl.mp (fs (dsub td)) (pm tm)
  have few := six_low G order mass cap ((P∪Z)∪D) (fun t tm => (mem_union.mp tm).elim (eLow t) (dd t))
  rw [card_union_of_disjoint pd,card_union_of_disjoint (az.mono_left inside),three,show Z.card=2 from card_pair ne] at few
  have fullZ (z) (zm : z∈Z) (allP : mask G A z=P) (t) (tp : t∈P) : pay t≤D.card := by
    have sub : mask G F z⊆D := by
      intro f fm
      have fmem := (mem_inter.mp fm).2
      have fn : N f⊆Q∪Z := by
        intro w wf
        rcases mem_union.mp (inS f fmem wf) with wa|wz
        · exact mem_union_left _ (mem_sdiff.mpr ⟨wa,fun wp => neighbor_independent G sat.prop f z w (sym (mem_inter.mp fm).1)
            wf ((G.mem_neighborFinset _ _).mp (mem_inter.mp (allP.symm ▸ wp)).1)⟩)
        · exact mem_union_right _ wz
      have bound := (card_le_card fn).trans (card_union_le Q Z)
      have qs : Q.card=5 := by change (A\P).card=5; rw [card_sdiff_of_subset inside,size,dx,three]
      rw [size,qs,show Z.card=2 from card_pair ne] at bound
      exact mem_filter.mpr ⟨fmem,le_antisymm bound (floor f)⟩
    have fbound := card_le_card sub
    have deg := part z
    rw [zd z zm,allP,three,zmask zm,card_empty] at deg
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp (allP.symm ▸ tp)).1
    have le := card_le_card (show mask G H z∪mask G H t⊆H from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop H e),hc,zh z zm] at le
    exact (min_le_right _ _).trans (by omega)
  have totalP : (∑ t∈P,pay t)≤1+D.card := by
    have ap := ip ai
    have cs : (P.erase a).card=2 := by rw [card_erase_of_mem ap,three]
    have add := sum_erase_add P pay ap
    rw [commonZero a ai aj,add_zero] at add
    rcases shape with ⟨_,eq⟩|⟨_,eq⟩|⟨two,eq⟩
    · have b := sum_le_sum (s:=P.erase a) (fun t m => fullZ j zj eq t (mem_of_mem_erase m))
      rw [sum_const,Nat.nsmul_eq_mul,cs,add] at b; omega
    · have b := sum_le_sum (s:=P.erase a) (fun t m => fullZ i zi eq t (mem_of_mem_erase m))
      rw [sum_const,Nat.nsmul_eq_mul,cs,add] at b; omega
    · have rest : (P\I).card=1 := by rw [card_sdiff_of_subset ip,three,two]
      have paid (t) (tm : t∈P\I) : pay t≤1 := by
        have nt : t∉I := (mem_sdiff.mp tm).2
        have ta := inside (mem_sdiff.mp tm).1
        have tz : mask G Z t=∅ := eq_empty_iff_forall_notMem.mpr fun w m => (mem_insert.mp (mem_inter.mp m).2).elim
          (fun e => nt (mem_inter.mpr ⟨sym (e ▸ (mem_inter.mp m).1),ta⟩))
          (fun e => nt (eq.symm ▸ (show t∈J from mem_inter.mpr ⟨sym (mem_singleton.mp e ▸ (mem_inter.mp m).1),ta⟩)))
        have b := prod t
        change min (mask G (L∪Z) t).card (mask G H t).card≤1
        rw [mask_add G t L Z la,tz,card_empty,add_zero]
        by_contra! big
        have n := Nat.mul_le_mul (show 2≤(mask G L t).card by omega) (show 2≤(mask G H t).card by omega)
        omega
      have b := sum_le_sum paid
      rw [sum_const,Nat.nsmul_eq_mul,rest] at b
      have sum := sum_sdiff ip (f:=pay)
      rw [sum_eq_zero (s:=I) (fun t m => commonZero t m (eq ▸ m)),add_zero] at sum
      omega
  have totalA := sum_sdiff inside (f:=pay)
  change (∑ q∈Q,pay q)+_=∑ q∈A,pay q at totalA
  rw [sum_eq_zero qzero,zero_add] at totalA
  obtain ⟨c,cut⟩ := split_row_coloring G (L∪Z) H A (disjoint_union_left.mpr ⟨lh,ha.symm⟩) sep liz ia
  rw [independent_zero G H ih,zero_add] at cut
  change lossOn G (((L∪Z)∪H)∪A) c=2*(∑ t∈A,pay t) at cut
  have reform : ((L∪Z)∪H)∪A=R∪S := by rw [←join]; unfold S; ac_rfl
  rw [reform] at cut
  have clear : Disjoint (R∪S) F := disjoint_union_left.mpr ⟨rf,disjoint_compl_right.mono_right fs⟩
  obtain ⟨c',cut'⟩ := extend_cut G (R∪S) F c clear
  rw [union_right_comm,rfcover,union_comm,union_compl] at cut'
  have max (t) (tm : t∈F\D) : 2*(G.degree t/2)≤8 := by have := cap t; omega
  have b := sum_le_sum max
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset dsub,fc] at b
  have su := sum_sdiff dsub (f:=fun t => 2*(G.degree t/2))
  rw [sum_congr (s₁:=D) rfl (fun t m => show 2*(G.degree t/2)=6 by rw [dd t m]),sum_const,Nat.nsmul_eq_mul] at su
  exact bad ⟨c',by omega⟩

#print axioms low_exterior_cut_85

/-- Every remaining exterior vertex in this branch has full degree. -/
theorem full_exterior_pair_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let E := Aᶜ.filter fun z => Disjoint (G.neighborFinset z) (A\P)
    E.card=2 ∧ (∀ z∈E,G.degree z=8) ∧ (∀ i∈E,∀ j∈E,¬G.Adj i j) := by
  classical
  intro A E
  obtain ⟨two,ind⟩ := FiveLow85.forced_exterior_pair_85 G sat order mass cap floor x dx unique P inside three low full bad
  refine ⟨two,?_,ind⟩
  intro i hi
  by_contra no
  have di : G.degree i=7 := by have := floor i; have := cap i; omega
  obtain ⟨j,hj,ji⟩ := Finset.exists_mem_ne (s:=E) (by rw [show E.card=2 from two]; decide) i
  exact bad (low_exterior_cut_85 G sat order mass cap floor x dx unique P inside three low full i j
    (mem_compl.mp (mem_filter.mp hi).1) (mem_compl.mp (mem_filter.mp hj).1)
    (mem_filter.mp hi).2 (mem_filter.mp hj).2 ji.symm di)

#print axioms full_exterior_pair_85
end Erdos23AdjacentNine.PairTypes85
