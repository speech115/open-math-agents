import FiveAvoid85

/-! Two adjacent exterior vertices at a degree-eight singleton with three low neighbours. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FivePair85
open private Independent mask mask_add mask_disjoint neighbor_independent maximum_family
  equal_of_neighbor_subset complete_to_independent volume_union volume_peel independent_zero
  loss_by_sides FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A common neighbour through one endpoint of an exterior edge has a forced open neighbourhood. -/
private theorem row_at (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (A : Finset V) (ia : Independent G A) (a b v : V) (oa : a∉A) (ab : G.Adj a b)
    (va : G.Adj v a) (env : G.neighborFinset v ⊆ A∪{a,b}) :
    G.neighborFinset v=insert a (A\G.neighborFinset a) := by
  classical
  let T := insert a (A\G.neighborFinset a)
  have ind : Independent G T := by
    intro t ht z hz
    rcases mem_insert.mp ht with rfl|h <;> rcases mem_insert.mp hz with rfl|k
    · exact G.loopless.irrefl _
    · exact fun e => (mem_sdiff.mp k).2 ((G.mem_neighborFinset _ _).mpr e)
    · exact fun e => (mem_sdiff.mp h).2 ((G.mem_neighborFinset _ _).mpr e.symm)
    · exact ia _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1
  apply complete_to_independent G sat ind (fun hv => ind _ hv _ (mem_insert_self _ _) va)
  intro t ht
  rcases mem_union.mp (env ht) with h|h
  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨h,fun ha => neighbor_independent G sat.prop v a t
      ((G.mem_neighborFinset _ _).mpr va) ht ((G.mem_neighborFinset _ _).mp ha)⟩)
  · rcases mem_insert.mp h with h|h
    · exact h ▸ mem_insert_self _ _
    · rw [mem_singleton.mp h] at ht
      exact False.elim (neighbor_independent G sat.prop v a b ((G.mem_neighborFinset _ _).mpr va) ht ab)

/-- Exactly four common neighbours lie over the five full neighbours. Outside
the root, their rows are the two exchanges along the exterior edge. The
eight vertices beyond these rows span fourteen edges. -/
theorem adjacent_exterior_frame_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (edge : G.Adj i j)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let Q := A\P
    let F := univ.filter fun v => ∀ q∈Q,v∈G.neighborFinset q
    let S := A∪{i,j}
    let R := Sᶜ\F
    F.card=4 ∧ R.card=8 ∧ (G.induce (R : Set V)).edgeFinset.card=14 ∧
    (∀ f∈F,G.neighborFinset f⊆S) ∧ (∀ f∈F,f≠x →
      G.neighborFinset f=insert i (A\G.neighborFinset i) ∨
      G.neighborFinset f=insert j (A\G.neighborFinset j)) := by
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
  have profile := FiveAvoid85.five_exterior_profile_85 G sat order mass cap floor x dx unique P inside three low full bad
  obtain ⟨pair,di,dj,partition,cost⟩ := profile.2.2 i hi j hj edge
  change E={i,j} at pair
  have ec : E.card=2 := by rw [pair,card_pair edge.ne]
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
  have rows (v) (vf : v∈F) (vx : v≠x) : N v=insert i (A\N i) ∨ N v=insert j (A\N j) := by
    obtain ⟨t,tm⟩ := sees v (mem_erase.mpr ⟨vx,vf⟩)
    have te := (mem_inter.mp tm).2
    rw [pair] at te
    rcases mem_insert.mp te with ti|tj
    · left; apply row_at G sat A ia i j v oi edge _ (inS v vf)
      exact ti ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1
    · right; apply row_at G sat A ia j i v oj edge.symm
      · exact mem_singleton.mp tj ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1
      · simpa only [pair_comm j i] using inS v vf
  have dis : Disjoint A {i,j} := Finset.disjoint_left.mpr (by
    intro t h z
    rcases mem_insert.mp z with e|e
    · exact oi (e ▸ h)
    · exact oj (mem_singleton.mp e ▸ h))
  have sc : S.card=10 := by change (A∪{i,j}).card=10; rw [card_union_of_disjoint dis,card_pair edge.ne,siz]
  have rc : R.card=12-F.card := by change (Sᶜ\F).card=_; rw [card_sdiff_of_subset fs,card_compl,order,sc]
  have yi := card_erase_of_mem xF
  change Y.card=F.card-1 at yi
  have ga : Disjoint A {i} := dis.mono_right (by simp)
  have gd : Disjoint (A∪{i}) {j} := Finset.disjoint_left.mpr (by
    intro t h k
    rw [mem_singleton.mp k] at h
    rcases mem_union.mp h with h|h
    · exact oj h
    · exact edge.ne (mem_singleton.mp h).symm)
  have vi (v : V) : Independent G {v} := fun a ha b hb => by
    rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.loopless.irrefl _
  have split : (A∪{i})∪{j}=S := by ext; simp [S]
  have va := volume_union G A {i} ga
  have vb := volume_union G (A∪{i}) {j} gd
  rw [independent_zero G A ia,independent_zero G {i} (vi i),sum_singleton] at va
  rw [split,independent_zero G {j} (vi j),sum_singleton,mask_add G j A {i} ga] at vb
  have one : mask G {i} j={i} := inter_eq_right.mpr (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr edge.symm))
  rw [one,card_singleton] at vb
  change mask G A i∪mask G A j=P at partition
  have traces := congrArg Finset.card partition
  rw [card_union_of_disjoint (mask_disjoint G sat.prop A edge),three] at traces
  have loss := loss_by_sides G S
  rw [split] at cost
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
  have tr : (G.induce (R : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr sat.prop.cliqueFreeOn
  have mantel := tr.card_edgeFinset_le
  have nR : Fintype.card (R : Set V)=R.card := Fintype.card_coe _
  have atMost : R.card≤8 := by omega
  have eight : R.card=8 := by
    rw [nR,edges] at mantel
    generalize nr : R.card=n at mantel atMost ⊢
    interval_cases n <;> first | rfl | (exfalso; revert mantel; decide)
  have fc : F.card=4 := by omega
  exact ⟨fc,eight,edges,inS,rows⟩

#print axioms adjacent_exterior_frame_85

open private totalDeficit from Deficit85
open private ind_union from FiveAvoid85

private theorem six_low (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ v,G.degree v≤8) (T : Finset V) (low : ∀ v∈T,G.degree v=7) : T.card≤6 := by
  classical
  have h := sum_le_univ_sum_of_nonneg (s:=T) (f:=fun v => 8-G.degree v) (fun v => Nat.zero_le _)
  rw [totalDeficit G order mass cap,sum_congr rfl (fun v hv => show 8-G.degree v=1 by rw [low v hv]),
    sum_const,Nat.nsmul_eq_mul,mul_one] at h
  exact h

private theorem symm_mem {a b : V} (h : a∈G.neighborFinset b) : b∈G.neighborFinset a :=
  (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm

/-- Orient the exterior edge from the endpoint with one low attachment to the
endpoint with two. The alternate common neighbours consist of two identical
degree-eight rows and one degree-seven row. This also fixes every trace size
on the eight-vertex remainder. -/
theorem adjacent_exterior_counts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (edge : G.Adj i j)
    (one : (G.neighborFinset i∩G.neighborFinset x).card=1)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let Q := A\P
    let F := univ.filter fun v => ∀ q∈Q,v∈G.neighborFinset q
    let R := (A∪{i,j})ᶜ\F
    (G.neighborFinset i∩F).card=2 ∧ (G.neighborFinset j∩F).card=1 ∧
    (∀ v∈G.neighborFinset j∩F,G.degree v=7) ∧
    (∀ q∈Q,(G.neighborFinset q∩R).card=4) ∧
    (∀ p∈G.neighborFinset i∩A,(G.neighborFinset p∩R).card=4) ∧
    (∀ p∈G.neighborFinset j∩A,(G.neighborFinset p∩R).card=3) ∧
    (G.neighborFinset i∩R).card=3 ∧ (G.neighborFinset j∩R).card=3 := by
  classical
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A\P
  let F := univ.filter fun v => ∀ q∈Q,v∈N q
  let S := A∪{i,j}
  let R := Sᶜ\F
  let U := mask G A i
  let W := mask G A j
  let I := mask G F i
  let J := mask G F j
  obtain ⟨fc,rc,_,env,rows⟩ := adjacent_exterior_frame_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj edge bad
  change F.card=4 at fc
  change ∀ f∈F,N f⊆S at env
  change ∀ f∈F,f≠x → N f=insert i (A\N i) ∨ N f=insert j (A\N j) at rows
  have profile := FiveAvoid85.five_exterior_profile_85 G sat order mass cap floor x dx unique P inside three low full bad
  obtain ⟨_,di,dj,parts,_⟩ := profile.2.2 i (mem_filter.mpr ⟨mem_compl.mpr oi,mi⟩)
    j (mem_filter.mpr ⟨mem_compl.mpr oj,mj⟩) edge
  change U∪W=P at parts
  have uw : Disjoint U W := mask_disjoint G sat.prop A edge
  have uc : U.card=1 := one
  have wc : W.card=2 := by have h := card_union_of_disjoint uw; rw [parts,three,uc] at h; omega
  have subU : U⊆P := parts ▸ subset_union_left
  have subW : W⊆P := parts ▸ subset_union_right
  have siz : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have qc : Q.card=5 := by change (A\P).card=_; rw [card_sdiff_of_subset inside,siz,three]
  obtain ⟨q0,qm⟩ := card_pos.mp (show 0<Q.card by omega)
  have xf : x∈F := mem_filter.mpr ⟨mem_univ _,fun q h => symm_mem G (mem_sdiff.mp h).1⟩
  have fs : F⊆Sᶜ := by
    intro f hf
    have fq := (mem_filter.mp hf).2 q0 qm
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with a|p
    · exact neighbor_independent G sat.prop x f q0 a (mem_sdiff.mp qm).1 ((G.mem_neighborFinset _ _).mp fq).symm
    · rcases mem_insert.mp p with e|e
      · apply Finset.disjoint_left.mp mi _ qm; exact e ▸ symm_mem G fq
      · apply Finset.disjoint_left.mp mj _ qm; exact mem_singleton.mp e ▸ symm_mem G fq
  have irow {v} (hv : v∈I) : N v=insert i (A\N i) := by
    obtain ⟨vi,vf⟩ := mem_inter.mp hv
    have vx : v≠x := fun h => oi (h ▸ symm_mem G vi)
    refine (rows v vf vx).resolve_right ?_
    intro eq
    have hit : i∈insert j (A\N j) := eq ▸ symm_mem G vi
    exact (mem_insert.mp hit).elim edge.ne (fun h => oi (mem_sdiff.mp h).1)
  have jrow {v} (hv : v∈J) : N v=insert j (A\N j) := by
    obtain ⟨vj,vf⟩ := mem_inter.mp hv
    have vx : v≠x := fun h => oj (h ▸ symm_mem G vj)
    refine (rows v vf vx).resolve_left ?_
    intro eq
    have hit : j∈insert i (A\N i) := eq ▸ symm_mem G vj
    exact (mem_insert.mp hit).elim edge.ne.symm (fun h => oj (mem_sdiff.mp h).1)
  have ij : Disjoint I J := mask_disjoint G sat.prop F edge
  have xil : x∉I := fun h => oi (symm_mem G (mem_inter.mp h).1)
  have xjl : x∉J := fun h => oj (symm_mem G (mem_inter.mp h).1)
  have cover : insert x (I∪J)=F := by
    ext v
    constructor
    · intro m
      rcases mem_insert.mp m with h|h
      · exact h ▸ xf
      · exact (mem_union.mp h).elim (fun k => (mem_inter.mp k).2) (fun k => (mem_inter.mp k).2)
    · intro vf
      by_cases vx : v=x
      · exact vx ▸ mem_insert_self _ _
      apply mem_insert_of_mem
      rcases rows v vf vx with e|e
      · exact mem_union_left _ (mem_inter.mpr ⟨symm_mem G (show _∈N v by rw [e]; exact mem_insert_self _ _),vf⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨symm_mem G (show _∈N v by rw [e]; exact mem_insert_self _ _),vf⟩)
  have jf (v) (hv : v∈J) : G.degree v=7 := by
    have sz := congrArg Finset.card (jrow hv)
    rw [card_insert_of_notMem (fun h => oj (mem_sdiff.mp h).1),card_sdiff] at sz
    change (N v).card=(A.card-W.card)+1 at sz
    change (G.neighborFinset v).card=_ at sz
    rw [G.card_neighborFinset_eq_degree] at sz; omega
  have ijc : I.card+J.card=3 := by
    have h := congrArg Finset.card cover
    rw [card_insert_of_notMem (by simpa only [mem_union,not_or] using And.intro xil xjl),card_union_of_disjoint ij,fc] at h
    omega
  have dis : Disjoint A {i,j} := Finset.disjoint_left.mpr fun t h z =>
    (mem_insert.mp z).elim (fun e => oi (e ▸ h)) (fun e => oj (mem_singleton.mp e ▸ h))
  have lowset : J.card≤1 := by
    let T := P∪{i,j}
    have ts : T⊆S := union_subset_union_left inside
    have tj : Disjoint T J := Finset.disjoint_left.mpr fun _ h m => mem_compl.mp (fs (mem_inter.mp m).2) (ts h)
    have lim := six_low G order mass cap (T∪J) (fun v hv => (mem_union.mp hv).elim (fun h =>
      (mem_union.mp h).elim (low v) (fun z => (mem_insert.mp z).elim (fun e => e ▸ di) (fun e => mem_singleton.mp e ▸ dj))) (jf v))
    rw [card_union_of_disjoint tj,show T.card=5 by dsimp only [T]; rw [card_union_of_disjoint (dis.mono_left inside),three,card_pair edge.ne]] at lim
    omega
  have sumD (v : V) : (mask G S v).card+(mask G F v).card+(mask G R v).card=G.degree v := by
    have e := mask_add G v S Sᶜ disjoint_compl_right
    have f := mask_add G v R F (Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 k)
    rw [show R∪F=Sᶜ from sdiff_union_of_subset fs] at f
    rw [union_compl,show (mask G univ v).card=G.degree v by simp [mask],f] at e
    omega
  have neutral (p) (hp : p∈A) : Disjoint (N p) A := Finset.disjoint_left.mpr fun q h k =>
    neighbor_independent G sat.prop x p q hp k ((G.mem_neighborFinset _ _).mp h)
  have zeroA (p) (hp : p∈A) : mask G A p=∅ := Finset.disjoint_iff_inter_eq_empty.mp (neutral p hp)
  have leaf (p a b : V) (ap : p∈N a) (bp : p∉N b) (pa : p∈A) (oa : a∉A) (ob : b∉A)
      (M L : Finset V) (cv : insert x (M∪L)=F) (xL : x∉L) (lf : L⊆F)
      (mrow : ∀ f∈M,N f=insert a (A\N a)) (lrow : ∀ f∈L,N f=insert b (A\N b))
      (pair : ({a,b} : Finset V)={i,j}) :
      (mask G S p).card=1 ∧ (mask G F p).card=1+L.card := by
    have am := symm_mem G ap
    have notB : b∉N p := fun h => bp (symm_mem G h)
    have single : mask G {a,b} p={a} := by
      ext t
      simp only [mask,mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,e|e⟩
        · exact e
        · exact False.elim (notB (e ▸ h))
      · rintro rfl; exact ⟨am,Or.inl rfl⟩
    have fset : mask G F p=insert x L := by
      ext t
      simp only [mask,mem_inter,mem_insert]
      constructor
      · rintro ⟨tp,tf⟩
        rcases mem_insert.mp (cv.symm ▸ tf) with e|e
        · exact Or.inl e
        · rcases mem_union.mp e with m|l
          · have h : p∈insert a (A\N a) := mrow t m ▸ symm_mem G tp
            exact False.elim ((mem_insert.mp h).elim (fun k => oa (k ▸ pa)) (fun k => (mem_sdiff.mp k).2 ap))
          · exact Or.inr l
      · rintro (rfl|l)
        · exact ⟨symm_mem G pa,xf⟩
        · have h : p∈N t := by rw [lrow t l]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨pa,bp⟩)
          exact ⟨symm_mem G h,lf l⟩
    rw [fset,card_insert_of_notMem xL,mask_add G p A {i,j} dis,zeroA p pa,←pair,single,card_singleton,card_empty]; omega
  have traceCap (v : V) : (mask G R v).card≤4 := by
    have fi : Independent G F := fun a ha b hb => neighbor_independent G sat.prop q0 a b
      ((mem_filter.mp ha).2 q0 qm) ((mem_filter.mp hb).2 q0 qm)
    have ri : Independent G (mask G R v) := fun a ha b hb =>
      neighbor_independent G sat.prop v a b (mem_inter.mp ha).1 (mem_inter.mp hb).1
    have ir := ind_union G F (mask G R v) fi ri (fun f hf t ht e =>
      mem_compl.mp (mem_sdiff.mp (mem_inter.mp ht).2).1 (env f hf ((G.mem_neighborFinset _ _).mpr e)))
    have bound := (show G.IsIndepSet ((F∪mask G R v : Finset V) : Set V) from fun _ ha _ hb _ => ir _ ha _ hb).card_le_indepNum
    have alpha := Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad
    rw [alpha,card_union_of_disjoint (show Disjoint F (mask G R v) from Finset.disjoint_left.mpr (fun t ft h => (mem_sdiff.mp (mem_inter.mp h).2).2 ft)),fc] at bound
    omega
  have urow (p) (h : p∈U) : (mask G R p).card+J.card=5 := by
    obtain ⟨s,f⟩ := leaf p i j (mem_inter.mp h).1 (fun pj => Finset.disjoint_left.mp uw h (mem_inter.mpr ⟨pj,(mem_inter.mp h).2⟩))
      (mem_inter.mp h).2 oi oj I J cover xjl inter_subset_right (fun _ => irow) (fun _ => jrow) rfl
    have sum := sumD p; rw [s,f,low p (subU h)] at sum; omega
  have wrow (p) (h : p∈W) : (mask G R p).card+I.card=5 := by
    obtain ⟨s,f⟩ := leaf p j i (mem_inter.mp h).1 (fun pi => Finset.disjoint_left.mp uw (mem_inter.mpr ⟨pi,(mem_inter.mp h).2⟩) h)
      (mem_inter.mp h).2 oj oi J I (by rwa [union_comm]) xil inter_subset_right (fun _ => jrow) (fun _ => irow) (pair_comm j i)
    have sum := sumD p; rw [s,f,low p (subW h)] at sum; omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<U.card by omega)
  have he := urow p hp; have hc := traceCap p
  have jc : J.card=1 := by omega
  have ic : I.card=2 := by omega
  have both (v w : V) (e : G.Adj v w) : mask G {v,w} v={w} := by
    ext t
    simp only [mask,mem_inter,mem_insert,mem_singleton,G.mem_neighborFinset]
    constructor
    · rintro ⟨a,h|h⟩
      · exact False.elim (a.ne h.symm)
      · exact h
    · rintro rfl; exact ⟨e,Or.inr rfl⟩
  have eind : (mask G S i).card=2 := by
    rw [mask_add G i A {i,j} dis,both i j edge,card_singleton]
    change U.card+1=2; omega
  have ejnd : (mask G S j).card=3 := by
    rw [mask_add G j A {i,j} dis,pair_comm i j,both j i edge.symm,card_singleton]
    change W.card+1=3; omega
  have si := sumD i; have sj := sumD j
  change (mask G S i).card+I.card+(mask G R i).card=G.degree i at si
  change (mask G S j).card+J.card+(mask G R j).card=G.degree j at sj
  refine ⟨ic,jc,jf,?_,fun p h => ?_,fun p h => ?_,?_,?_⟩
  · intro q hq
    have all : mask G F q=F := inter_eq_right.mpr (fun t tf => (mem_filter.mp tf).2 q hq)
    have empty : mask G {i,j} q=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      rcases mem_insert.mp (mem_inter.mp ht).2 with e|e
      · exact Finset.disjoint_left.mp mi (e ▸ symm_mem G (mem_inter.mp ht).1) hq
      · exact Finset.disjoint_left.mp mj (mem_singleton.mp e ▸ symm_mem G (mem_inter.mp ht).1) hq
    have z := sumD q; rw [mask_add G q A {i,j} dis,zeroA q (mem_sdiff.mp hq).1,empty,all,fc,full q hq,card_empty] at z
    change (mask G R q).card=4; omega
  · have h' := urow p h; change (mask G R p).card=4; omega
  · have h' := wrow p h; change (mask G R p).card=3; omega
  · change (mask G R i).card=3; omega
  · change (mask G R j).card=3; omega

#print axioms adjacent_exterior_counts_85

open private mono arc loss_on_union from AdjacentNine

/-- Majority colouring of the rows meeting a balanced eight-vertex bipartite
graph with two missing edges. A mixed row pays one edge. Mixed rows are
mutually nonadjacent and avoid every adjacent four-vertex row. -/
private theorem majority_cut (ht : G.CliqueFree 3) (L H S : Finset V)
    (lc : L.card=4) (hc : H.card=4) (lh : Disjoint L H) (sep : Disjoint (L∪H) S)
    (il : Independent G L) (ih : Independent G H)
    (density : (∑ l∈L,(mask G H l).card)=14)
    (floor : ∀ v∈S,3≤(mask G (L∪H) v).card)
    (ceiling : ∀ M⊆S,Independent G M →
      (∀ v∈M,(mask G (L∪H) v).card=3 ∧ ∀ w∈S,(mask G (L∪H) w).card=4 → ¬G.Adj v w) →
      M.card≤2) : ∃ c : V → Bool,lossOn G ((L∪H)∪S) c≤4 := by
  classical
  let a (v : V) := (mask G L v).card
  let b (v : V) := (mask G H v).card
  let pay (l : V) := 4-b l
  have a4 (v) : a v≤4 := (card_le_card (show mask G L v⊆L from inter_subset_right)).trans_eq lc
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
  have prod (v) : a v*b v≤2 := (charge v).trans (budget _ inter_subset_right)
  have size (v) (hv : v∈S) : 3≤a v+b v := by simpa only [mask_add G _ _ _ lh] using floor v hv
  let M := S.filter fun v => 0<a v ∧ 0<b v
  have ms : M⊆S := filter_subset _ _
  have mixed (v) (hv : v∈M) : (a v=1 ∧ b v=2) ∨ (a v=2 ∧ b v=1) := by
    obtain ⟨vs,ap,bp⟩ := mem_filter.mp hv
    have p := prod v; have lo := size v vs; have ac := a4 v; have bc := b4 v
    generalize e : a v=z at p lo ap ac ⊢
    interval_cases z <;> omega
  have im : Independent G M := by
    intro v hv w hw edge
    have m := budget _ (show mask G L v ∪ mask G L w⊆L from union_subset inter_subset_right inter_subset_right)
    rw [sum_union (mask_disjoint G ht L edge)] at m
    have c := charge v; have d := charge w
    rcases mixed v hv with ⟨p,q⟩|⟨p,q⟩ <;> rcases mixed w hw with ⟨r,s⟩|⟨r,s⟩ <;>
      rw [p,q] at c <;> rw [r,s] at d <;> omega
  have pure (v) (vs : v∈S) (vm : v∉M) : (a v=0 ∧ 3≤b v) ∨ (3≤a v ∧ b v=0) := by
    have h : ¬(0<a v ∧ 0<b v) := fun h => vm (mem_filter.mpr ⟨vs,h⟩)
    have n := size v vs; omega
  have limits (v w : V) (e : G.Adj v w) : a v+a w≤4 ∧ b v+b w≤4 := by
    have k (T : Finset V) (tc : T.card=4) : (mask G T v).card+(mask G T w).card≤4 := by
      rw [←card_union_of_disjoint (mask_disjoint G ht T e),←tc]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    exact ⟨k L lc,k H hc⟩
  have szM := ceiling M ms im (fun v hv => by
    have k := mixed v hv
    rw [mask_add G _ _ _ lh]
    change a v+b v=3 ∧ _
    refine ⟨by omega,?_⟩
    intro w ws four e
    rw [mask_add G _ _ _ lh] at four
    change a w+b w=4 at four
    have out : w∉M := fun h => by have := mixed w h; omega
    have p := pure w ws out; have lim := limits v w e; omega)
  let c (v : V) := if v∈S then decide (a v≤b v) else decide (v∈L)
  have cp (v) (vl : v∈L) : c v=true := by simp [c,vl,Finset.disjoint_left.mp sep (mem_union_left _ vl)]
  have cq (v) (vh : v∈H) : c v=false := by simp [c,Finset.disjoint_left.mp sep (mem_union_right _ vh),Finset.disjoint_right.mp lh vh]
  have split (v) (vs : v∈S) (w) (ws : w∈S) (e : G.Adj v w) : c v≠c w := by
    have lim := limits v w e
    have opposite : ¬((a v≤b v) ↔ (a w≤b w)) := by
      by_cases vm : v∈M
      · have k := mixed v vm; have p := pure w ws (fun wm => im v vm w wm e); omega
      · have p := pure v vs vm
        by_cases wm : w∈M
        · have k := mixed w wm; omega
        · have k := pure w ws wm; omega
    simpa [c,vs,ws] using opposite
  have row (T : Finset V) (x : V) : (∑ y∈T,arc G x y)=(mask G T x).card := by
    rw [show mask G T x=T.filter (G.Adj x) by ext; simp [mask,and_comm]]
    simp [arc]
  have mix (x) (hx : x∈S) : (∑ y∈L∪H,mono G c x y)=min (a x) (b x) := by
    rw [sum_union lh]
    by_cases le : a x≤b x
    · have cx : c x=true := by simp [c,hx,le]
      rw [min_eq_left le,show a x=∑ y∈L,arc G x y from (row L x).symm,
        sum_eq_zero (s:=H) (fun y hy => by simp [mono,cx,cq y hy]),add_zero]
      exact sum_congr rfl fun y hy => by simp [mono,arc,cx,cp y hy]
    · have cx : c x=false := by simp [c,hx,le]
      rw [min_eq_right (by omega),show b x=∑ y∈H,arc G x y from (row H x).symm,
        sum_eq_zero (s:=L) (fun y hy => by simp [mono,cx,cp y hy]),zero_add]
      exact sum_congr rfl fun y hy => by simp [mono,arc,cx,cq y hy]
  have total : (∑ x∈S,min (a x) (b x))=M.card := by
    have h := sum_filter (s:=S) (p:=fun v => 0<a v ∧ 0<b v) (f:=fun _ => (1:ℕ))
    change (∑ _∈M,(1:ℕ))=_ at h
    rw [sum_const,Nat.nsmul_eq_mul,mul_one] at h
    rw [h]
    apply sum_congr rfl
    intro v hv
    by_cases m : v∈M
    · rw [if_pos (mem_filter.mp m).2]; have := mixed v m; omega
    · rw [if_neg (fun h => m (mem_filter.mpr ⟨hv,h⟩))]; have := pure v hv m; omega
  have zero (T : Finset V) (it : Independent G T) : lossOn G T c=0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [mono,it x hx y hy]
  have zS : lossOn G S c=0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => by
      simp only [mono,ite_eq_right_iff,Nat.one_ne_zero,imp_false]
      exact fun h => split x hx y hy h.1 h.2
  have zLH (v) (vh : v∈H) : (∑ y∈L,mono G c v y)=0 :=
    sum_eq_zero fun y hy => by simp [mono,cq v vh,cp y hy]
  refine ⟨c,?_⟩
  rw [loss_on_union G _ _ sep,loss_on_union G _ _ lh,zero L il,zero H ih,sum_eq_zero zLH,zS,sum_congr rfl mix,total]
  omega

open private stable from Residual85

private theorem oriented_cut (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (edge : G.Adj i j)
    (one : (G.neighborFinset i∩G.neighborFinset x).card=1)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) : False := by
  classical
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A\P
  let F := univ.filter fun v => ∀ q∈Q,v∈N q
  let S := A∪{i,j}
  let R := Sᶜ\F
  let U := mask G A i
  let W := mask G A j
  obtain ⟨fc,rc,edges,env,_⟩ := adjacent_exterior_frame_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj edge bad
  change F.card=4 at fc
  change R.card=8 at rc
  change (G.induce (R : Set V)).edgeFinset.card=14 at edges
  obtain ⟨_,jc,jlow,q4,u4,w3,i3,j3⟩ := adjacent_exterior_counts_85 G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj edge one bad
  change (mask G F j).card=1 at jc
  change ∀ v∈mask G F j,G.degree v=7 at jlow
  change ∀ q∈Q,(mask G R q).card=4 at q4
  change ∀ q∈U,(mask G R q).card=4 at u4
  change ∀ q∈W,(mask G R q).card=3 at w3
  change (mask G R i).card=3 at i3
  change (mask G R j).card=3 at j3
  have profile := FiveAvoid85.five_exterior_profile_85 G sat order mass cap floor x dx unique P inside three low full bad
  obtain ⟨_,_,_,parts,cost⟩ := profile.2.2 i (mem_filter.mpr ⟨mem_compl.mpr oi,mi⟩)
    j (mem_filter.mpr ⟨mem_compl.mpr oj,mj⟩) edge
  change U∪W=P at parts
  have reform : (G.neighborFinset x ∪ {i}) ∪ {j}=S := by ext; simp [S,A,N]
  rw [reform] at cost
  have uw : Disjoint U W := mask_disjoint G sat.prop A edge
  have uc : U.card=1 := one
  have wc : W.card=2 := by have h := card_union_of_disjoint uw; rw [parts,three,uc] at h; omega
  have siz : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have five : Q.card=5 := by change (A\P).card=_; rw [card_sdiff_of_subset inside,siz,three]
  obtain ⟨q0,qm⟩ := card_pos.mp (show 0<Q.card by omega)
  have fs : F⊆Sᶜ := by
    intro f hf
    have fq := (mem_filter.mp hf).2 q0 qm
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with a|p
    · exact neighbor_independent G sat.prop x f q0 a (mem_sdiff.mp qm).1 ((G.mem_neighborFinset _ _).mp fq).symm
    · rcases mem_insert.mp p with e|e
      · apply Finset.disjoint_left.mp mi _ qm; exact e ▸ symm_mem G fq
      · apply Finset.disjoint_left.mp mj _ qm; exact mem_singleton.mp e ▸ symm_mem G fq
  have vol := FiveHighParts.induced_volume G R
  change (∑ r∈R,(mask G R r).card)=2*(G.induce (R : Set V)).edgeFinset.card at vol
  rw [edges] at vol
  obtain ⟨l,lr,h,hr,adj,covered⟩ := dense_eight_dominating_edge G sat.prop R rc vol.ge
  let L := mask G R l
  let H := mask G R h
  change L∪H=R at covered
  have lh : Disjoint L H := mask_disjoint G sat.prop R adj
  have ind (v : V) : Independent G (mask G R v) := fun a ha b hb =>
    neighbor_independent G sat.prop v a b (mem_inter.mp ha).1 (mem_inter.mp hb).1
  have degR (v) (vr : v∈R) : (mask G R v).card≤4 := by
    have bound := stable G S cost bad (mem_compl.mp (mem_sdiff.mp vr).1) (floor v)
    have eq := mask_add G v S Sᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ v).card=G.degree v by simp [mask]] at eq
    have inc : mask G R v ⊆ mask G Sᶜ v := fun _ ht => mem_inter.mpr ⟨(mem_inter.mp ht).1,(mem_sdiff.mp (mem_inter.mp ht).2).1⟩
    have d := card_le_card inc; have k := cap v; omega
  have lc4 : L.card≤4 := degR l lr
  have hc4 : H.card≤4 := degR h hr
  have sum := card_union_of_disjoint lh
  rw [covered,rc] at sum
  have lc : L.card=4 := by omega
  have hc : H.card=4 := by omega
  have dens := volume_union G H L lh.symm
  rw [union_comm H L,covered,vol,independent_zero G H (ind h),independent_zero G L (ind l)] at dens
  have rs : Disjoint R S := Finset.disjoint_left.mpr fun _ a b => mem_compl.mp (mem_sdiff.mp a).1 b
  have classify (v) (vs : v∈S) : v∈Q ∨ v∈U ∨ v∈W ∨ v=i ∨ v=j := by
    rcases mem_union.mp vs with a|z
    · by_cases p : v∈P
      · exact (mem_union.mp (parts.symm ▸ p)).elim (fun u => Or.inr (Or.inl u)) (fun w => Or.inr (Or.inr (Or.inl w)))
      · exact Or.inl (mem_sdiff.mpr ⟨a,p⟩)
    · exact Or.inr (Or.inr (Or.inr (by simpa only [mem_insert,mem_singleton] using z)))
  obtain ⟨c,good⟩ := majority_cut G sat.prop L H S lc hc lh (covered.symm ▸ rs) (ind l) (ind h) (by omega) (by
    rw [covered]
    intro v vs
    rcases classify v vs with k|k|k|e|e
    · exact (q4 v k).ge.trans' (by decide)
    · exact (u4 v k).ge.trans' (by decide)
    · exact (w3 v k).ge
    · exact e ▸ i3.ge
    · exact e ▸ j3.ge) (by
    rw [covered]
    intro M ms im mixed
    obtain ⟨p,pu⟩ := card_pos.mp (show 0<U.card by omega)
    have ps : p∈S := mem_union_left _ (mem_inter.mp pu).2
    have inc : M⊆insert j W := by
      intro v vm
      have k := mixed v vm
      rcases classify v (ms vm) with e|e|e|e|e
      · have eq := q4 v e; omega
      · have eq := u4 v e; omega
      · exact mem_insert_of_mem e
      · subst v; exact False.elim (k.2 p ps (u4 p pu) ((G.mem_neighborFinset _ _).mp (mem_inter.mp pu).1))
      · exact e ▸ mem_insert_self _ _
    by_cases jm : j∈M
    · have small : M⊆{j} := by
        intro v vm
        rcases mem_insert.mp (inc vm) with e|e
        · exact mem_singleton.mpr e
        · exact False.elim (im j jm v vm ((G.mem_neighborFinset _ _).mp (mem_inter.mp e).1))
      have k := card_le_card small; rw [card_singleton] at k; omega
    · exact (card_le_card (show M⊆W from fun v vm => (mem_insert.mp (inc vm)).resolve_left (fun eq => jm (eq ▸ vm)))).trans_eq wc)
  rw [covered] at good
  have rf : Disjoint (R∪S) F := Finset.disjoint_left.mpr (fun v hv vf => (mem_union.mp hv).elim
    (fun vr => (mem_sdiff.mp vr).2 vf) (fun vs => mem_compl.mp (fs vf) vs))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(mask G F j).card by omega)
  have zf : z∈F := (mem_inter.mp hz).2
  have dz := jlow z hz
  have upper := sum_le_sum (s:=F.erase z) (fun v _ => show 2*(G.degree v/2)≤8 by have := cap v; omega)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem zf,fc] at upper
  have sumF := sum_erase_add F (fun v => 2*(G.degree v/2)) zf
  rw [dz] at sumF
  obtain ⟨d,cut⟩ := extend_cut G (R∪S) F c rf
  have cover : (R∪S)∪F=univ := by
    rw [union_right_comm,show R∪F=Sᶜ from sdiff_union_of_subset fs,union_comm,union_compl]
  rw [cover] at cut
  exact bad ⟨d,by omega⟩

/-- An adjacent pair avoiding all five full-degree neighbours yields a cut with
at most seventeen monochromatic undirected edges. -/
theorem adjacent_exterior_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (i j : V) (oi : i∉G.neighborFinset x) (oj : j∉G.neighborFinset x)
    (mi : Disjoint (G.neighborFinset i) (G.neighborFinset x\P))
    (mj : Disjoint (G.neighborFinset j) (G.neighborFinset x\P)) (edge : G.Adj i j) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := G.neighborFinset x
  have profile := FiveAvoid85.five_exterior_profile_85 G sat order mass cap floor x dx unique P inside three low full bad
  obtain ⟨_,_,_,parts,_⟩ := profile.2.2 i (mem_filter.mpr ⟨mem_compl.mpr oi,mi⟩)
    j (mem_filter.mpr ⟨mem_compl.mpr oj,mj⟩) edge
  have sum := congrArg Finset.card parts
  change (mask G A i ∪ mask G A j).card=P.card at sum
  rw [card_union_of_disjoint (mask_disjoint G sat.prop A edge),three] at sum
  have pos (v) (va : v∉A) : 0<(mask G A v).card := by
    by_contra! zero
    have no : ∀ a∈A,¬G.Adj v a := fun a ha e => by
      have p := card_pos.mpr (show (mask G A v).Nonempty from ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ha⟩⟩)
      omega
    have single : Independent G {v} := fun a ha b hb => by
      rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.loopless.irrefl _
    have ind := ind_union G {v} A single (fun a ha b hb => neighbor_independent G sat.prop x a b ha hb)
      (fun t h => mem_singleton.mp h ▸ no)
    have b := (show G.IsIndepSet (({v}∪A : Finset V) : Set V) from fun _ ha _ hb _ => ind _ ha _ hb).card_le_indepNum
    rw [Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad,singleton_union,card_insert_of_notMem va,
      show A.card=8 from (G.card_neighborFinset_eq_degree _).trans dx] at b
    omega
  have pi := pos i oi; have pj := pos j oj
  rcases (show (mask G A i).card=1 ∨ (mask G A j).card=1 by omega) with e|e
  · exact oriented_cut G sat order mass cap floor x dx unique P inside three low full i j oi oj mi mj edge e bad
  · exact oriented_cut G sat order mass cap floor x dx unique P inside three low full j i oj oi mj mi edge.symm e bad

#print axioms adjacent_exterior_cut_85

/-- The only remaining exterior configurations are a singleton and an independent pair. -/
theorem independent_exterior_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let E := Aᶜ.filter fun v => Disjoint (G.neighborFinset v) (A\P)
    (E.card=1 ∨ E.card=2) ∧ ∀ i∈E,∀ j∈E,¬G.Adj i j := by
  classical
  refine ⟨FiveAvoid85.one_or_two_exterior_85 G sat order mass cap floor x dx unique P inside three low full bad,?_⟩
  intro i hi j hj edge
  exact bad (adjacent_exterior_cut_85 G sat order mass cap floor x dx unique P inside three low full i j
    (mem_compl.mp (mem_filter.mp hi).1) (mem_compl.mp (mem_filter.mp hj).1) (mem_filter.mp hi).2 (mem_filter.mp hj).2 edge)

#print axioms independent_exterior_85

end Erdos23AdjacentNine.FivePair85
