import OverlapFour85

/-! Excluding four common neighbours in the 85-edge minimum-seven branch. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.QuietFour85
open private Independent mask mask_add mask_disjoint neighbor_independent volume_union independent_zero
  volume_peel shift_into loss_by_sides equal_of_neighbor_subset from AdjacentNine
open private six_low symm_mem from FivePair85
open private ind_union from FiveAvoid85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem trace_product_bound (ht : G.CliqueFree 3) (L H : Finset V) (lc : L.card=4) (hc : H.card=4)
    (density : 14≤∑ l∈L,(mask G H l).card) (v : V) : (mask G L v).card*(mask G H v).card≤2 := by
  classical
  let a (v : V) := (mask G L v).card
  let b (v : V) := (mask G H v).card
  let pay (l : V) := 4-b l
  have b4 (v) : b v≤4 := (card_le_card (show mask G H v⊆H from inter_subset_right)).trans_eq hc
  have holes : (∑ l∈L,pay l)≤2 := by
    have h := sum_congr (s₁:=L) rfl (fun l _ => show pay l+b l=4 from Nat.sub_add_cancel (b4 l))
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,lc] at h
    change 14≤∑ l∈L,b l at density
    omega
  have charge (v) : a v*b v≤∑ l∈mask G L v,pay l := by
    have h := sum_le_sum (s:=mask G L v) (fun l hl => show b v≤pay l by
      have k := card_le_card (show mask G H v ∪ mask G H l ⊆ H from union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint (mask_disjoint G ht H ((G.mem_neighborFinset _ _).mp (mem_inter.mp hl).1)),hc] at k
      change (mask G H v).card≤4-(mask G H l).card
      omega)
    rwa [sum_const,Nat.nsmul_eq_mul] at h
  have budget (T : Finset V) (sub : T⊆L) : (∑ l∈T,pay l)≤2 := by
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans holes
  exact (charge v).trans (budget _ inter_subset_right)

private theorem common_of_missing {a b : V} (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (ne : a≠b) (no : ¬G.Adj a b) : ∃ t,t∈G.neighborFinset a ∧ t∈G.neighborFinset b := by
  classical
  obtain ⟨s,ha,hb,ca,cb⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
  have one : s.card=1 := by have h := ca.2; rw [card_insert_of_notMem ha] at h; omega
  obtain ⟨t,rfl⟩ := card_eq_one.mp one
  exact ⟨t,(G.mem_neighborFinset _ _).mpr (ca.1 (by simp) (by simp) (by simpa using ha)),
    (G.mem_neighborFinset _ _).mpr (cb.1 (by simp) (by simp) (by simpa using hb))⟩

/-- Two nonadjacent exterior vertices also give the seventeen-deletion cut. -/
theorem independent_exterior_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (full : ∀ t∈G.neighborFinset x\P,G.degree t=8)
    (q r : V) (qm : q∈G.neighborFinset x\P) (rm : r∈G.neighborFinset x\P)
    (diff : G.neighborFinset q≠G.neighborFinset r)
    (rows : ∀ t∈G.neighborFinset x\P,G.neighborFinset t=G.neighborFinset q ∨ G.neighborFinset t=G.neighborFinset r)
    (fc : (G.neighborFinset q∩G.neighborFinset r).card=4)
    (i j : V) (pair : (G.neighborFinset x)ᶜ\(G.neighborFinset q∪G.neighborFinset r)={i,j})
    (ne : i≠j) (non : ¬G.Adj i j) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := G.neighborFinset x
  let F := G.neighborFinset q∩G.neighborFinset r
  let E : Finset V := {i,j}
  let S := A∪E
  let R := Sᶜ\F
  let N (v : V) := G.neighborFinset v
  let B := N q∪N r
  let I (a : V) := mask G A a
  let T (a : V) := mask G F a
  have sym {t w} (h : t∈N w) : w∈N t := symm_mem G h
  have size (v) : (N v).card=G.degree v := G.card_neighborFinset_eq_degree _
  change Aᶜ\B=E at pair
  change ∀ t∈A\P,N t=N q ∨ N t=N r at rows
  have dq := full q qm; have dr := full r rm
  have ac : A.card=8 := (size x).trans dx
  have ay := (mem_sdiff.mp qm).1
  have ia : Independent G A := fun a ma b mb => neighbor_independent G sat.prop x a b ma mb
  have xF : x∈F := mem_inter.mpr ⟨sym (mem_sdiff.mp qm).1,sym (mem_sdiff.mp rm).1⟩
  have out (a) (am : a∈E) := mem_compl.mp (mem_sdiff.mp (pair.symm ▸ am)).1
  have avoidB (a) (am : a∈E) := (mem_sdiff.mp (pair.symm ▸ am)).2
  have dis : Disjoint A E := Finset.disjoint_left.mpr fun a m e => out a e m
  have ip (a) (am : a∈E) : I a⊆P := by
    intro t m; by_contra np
    have at' := sym (mem_inter.mp m).1
    rcases rows t (mem_sdiff.mpr ⟨(mem_inter.mp m).2,np⟩) with e|e
    · exact avoidB a am (mem_union_left _ (e ▸ at'))
    · exact avoidB a am (mem_union_right _ (e ▸ at'))
  have ine (a) (am : a∈E) : (I a).Nonempty := by
    have nx : a≠x := fun e => avoidB a am (mem_union_left _ (e.symm ▸ sym (mem_sdiff.mp qm).1))
    obtain ⟨t,ta,tx⟩ := common_of_missing G sat nx (fun e => out a am ((G.mem_neighborFinset _ _).mpr e.symm))
    exact ⟨t,mem_inter.mpr ⟨ta,tx⟩⟩
  obtain ⟨_,_,_,env0⟩ := RowBound85.two_pair_intersection_85 G sat order x dx unique q r (mem_sdiff.mp qm).1 (mem_sdiff.mp rm).1 dq dr diff
  have env (f) (fm : f∈F) : N f⊆S := by have h := env0 f fm; rw [show (G.neighborFinset x)ᶜ\(G.neighborFinset q∪G.neighborFinset r)=E from pair] at h; exact h
  have fs : F⊆Sᶜ := by
    intro f fm; apply mem_compl.mpr; intro h
    rcases mem_union.mp h with fa|fe
    · exact ia q ay f fa ((G.mem_neighborFinset _ _).mp (mem_inter.mp fm).1)
    · exact avoidB f fe (mem_union_left _ (mem_inter.mp fm).1)
  have coverR : R∪F=Sᶜ := sdiff_union_of_subset fs
  have rf : Disjoint R F := sdiff_disjoint
  have fi : Independent G F := fun a ma b mb => neighbor_independent G sat.prop q a b (mem_inter.mp ma).1 (mem_inter.mp mb).1
  have bound (K : Finset V) (ik : Independent G K) : K.card≤8 :=
    (show G.IsIndepSet K from fun _ h _ m _ => ik _ h _ m).card_le_indepNum.trans
      (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have rcap (a) : (mask G R a).card≤4 := by
    have h := bound _ (ind_union G F (mask G R a) fi
      (fun v m w n => neighbor_independent G sat.prop a v w (mem_inter.mp m).1 (mem_inter.mp n).1)
      (fun f fm v vm e => mem_compl.mp (mem_sdiff.mp (mem_inter.mp vm).2).1 (env f fm ((G.mem_neighborFinset _ _).mpr e))))
    have dd : Disjoint F (mask G R a) := rf.symm.mono_right inter_subset_right
    rw [card_union_of_disjoint dd,fc] at h; omega
  have part (a) : G.degree a=(I a).card+(mask G E a).card+(T a).card+(mask G R a).card := by
    have h := mask_add G a S Sᶜ disjoint_compl_right
    have h' := mask_add G a R F rf; rw [coverR] at h'
    rw [union_compl,show (mask G univ a).card=G.degree a by simp [mask],h',show S=A∪E from rfl,mask_add G a A E dis] at h
    change G.degree a=(mask G A a).card+(mask G E a).card+(mask G F a).card+(mask G R a).card
    omega
  have weight : (∑ a∈A,G.degree a)=60 := by
    have h := sum_sdiff inside (f:=fun t => G.degree t)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
      card_sdiff_of_subset inside,four,show (G.neighborFinset x).card=8 from ac] at h
    exact h.symm
  have ie : Independent G E := by
    intro a am b bm e
    rcases mem_insert.mp am with h|h <;> rcases mem_insert.mp bm with k|k
    · exact e.ne (h.trans k.symm)
    · exact non (h ▸ mem_singleton.mp k ▸ e)
    · exact non (mem_singleton.mp h ▸ k ▸ e.symm)
    · exact e.ne ((mem_singleton.mp h).trans (mem_singleton.mp k).symm)
  have zerE (a) (am : a∈E) : mask G E a=∅ := eq_empty_iff_forall_notMem.mpr fun t m =>
    ie a am t (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  let loss := lossOn G univ (fun t => decide (t∈S))
  have start := independent_identity G A ia
  rw [weight,mass] at start
  have cost := shift_into G A E dis ie
  change loss+2*(∑ a∈({i,j}:Finset V),G.degree a)=_ at cost
  rw [sum_pair ne,show E=({i,j}:Finset V) from rfl,sum_pair ne] at cost
  change loss+2*(G.degree i+G.degree j)=_+4*((I i).card+(I j).card) at cost
  have far : 34<loss := Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  have attach : 4≤(I i).card+(I j).card := by have := floor i; have := floor j; omega
  have volS := volume_union G A E dis
  rw [independent_zero G A ia,independent_zero G E ie,show E=({i,j}:Finset V) from rfl,sum_pair ne] at volS
  change (∑ t∈S,(mask G S t).card)=0+0+2*((I i).card+(I j).card) at volS
  have lossSides := loss_by_sides G S
  change loss=(∑ t∈S,(mask G S t).card)+∑ t∈Sᶜ,(mask G Sᶜ t).card at lossSides
  have off (t) (tm : t∈F) : (mask G Sᶜ t).card=0 := by
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun a m =>
      mem_compl.mp (mem_inter.mp m).2 (env t tm (mem_inter.mp m).1))
  have peel := volume_peel G R F rf
  rw [coverR,independent_zero G F fi,sum_eq_zero off] at peel
  let L := N q\N r
  let H := N r\N q
  have outside {t : V} (tm : t∈N q∪N r) : t∉A := fun ta =>
    (mem_union.mp tm).elim (fun m => ia q (mem_sdiff.mp qm).1 t ta ((G.mem_neighborFinset _ _).mp m))
      (fun m => ia r (mem_sdiff.mp rm).1 t ta ((G.mem_neighborFinset _ _).mp m))
  have cov0 : L∪H=R := by
    ext t
    have oq : t∈N q → t∉A := fun m => outside (mem_union_left _ m)
    have or' : t∈N r → t∉A := fun m => outside (mem_union_right _ m)
    change t∈(N q\N r)∪(N r\N q) ↔ t∈(A∪E)ᶜ\(N q∩N r)
    rw [←pair]
    by_cases tq : t∈N q
    · simp [B,tq,oq tq]
    · by_cases tr : t∈N r
      · simp [B,tq,tr,or' tr]
      · simp [B,tq,tr]
  have dis0 : Disjoint L H := Finset.disjoint_left.mpr fun _ l h => (mem_sdiff.mp l).2 (mem_sdiff.mp h).1
  have l0 : L.card=4 := by
    change (N q\N r).card=4
    rw [card_sdiff,inter_comm (N r) (N q),fc,show (N q).card=8 from (G.card_neighborFinset_eq_degree _).trans (full q qm)]
  have h0 : H.card=4 := by
    change (N r\N q).card=4
    rw [card_sdiff,fc,show (N r).card=8 from (G.card_neighborFinset_eq_degree _).trans (full r rm)]
  have indL : Independent G L := fun a ma b mb => neighbor_independent G sat.prop q a b (mem_sdiff.mp ma).1 (mem_sdiff.mp mb).1
  have indH : Independent G H := fun a ma b mb => neighbor_independent G sat.prop r a b (mem_sdiff.mp ma).1 (mem_sdiff.mp mb).1
  have dens := volume_union G H L dis0.symm
  rw [union_comm H L,cov0,independent_zero G H indH,independent_zero G L indL] at dens
  have density : 14≤∑ t∈L,(mask G H t).card := by have := cap i; have := cap j; omega
  have sides (u) (wu : (mask G R u).card=4) : mask G R u=L ∨ mask G R u=H := by
    have prod := trace_product_bound G sat.prop L H l0 h0 density u
    have sum := mask_add G u L H dis0
    rw [cov0,wu] at sum
    generalize aa : (mask G L u).card=l at sum prod
    generalize bb : (mask G H u).card=h at sum prod
    have small (a b : ℕ) (s : a+b=4) (p : a*b≤2) : a=4 ∨ b=4 := by
      have hi : a≤4 := by omega
      interval_cases a <;> omega
    have subside (K : Finset V) (inc : K⊆R) (c : K.card=4) (mc : (mask G K u).card=4) : mask G R u=K := by
      have k : mask G K u=K := eq_of_subset_of_card_le inter_subset_right (by omega)
      have ss : K⊆mask G R u := k ▸ inter_subset_inter_left inc
      exact (eq_of_subset_of_card_le ss (by omega)).symm
    exact (small l h sum.symm prod).elim
      (fun n => Or.inl (subside L (cov0 ▸ subset_union_left) l0 (aa.trans n)))
      (fun n => Or.inr (subside H (cov0 ▸ subset_union_right) h0 (bb.trans n)))
  -- An attachment exclusive to one endpoint forces a singleton trace at the other.
  let D := F.erase x
  have dc : D.card=3 := by change (F.erase x).card=3; rw [card_erase_of_mem xF,fc]
  have dF {t} (m : t∈D) : t∈F := (mem_erase.mp m).2
  have sees (t) (m : t∈D) : (mask G E t).Nonempty := by
    obtain ⟨a,at',no⟩ := not_subset.mp (show ¬N t⊆A from fun s =>
      (mem_erase.mp m).1 (unique t (equal_of_neighbor_subset G sat s)))
    exact ⟨a,mem_inter.mpr ⟨at',(mem_union.mp (env t (dF m) at')).resolve_left no⟩⟩
  have PD : Disjoint P D := Finset.disjoint_left.mpr fun _ pm dm =>
    mem_compl.mp (fs (dF dm)) (mem_union_left _ (inside pm))
  have highD : ∃ f∈D,G.degree f=8 := by
    by_contra! no
    have h := six_low G order mass cap (P∪D) (fun a m => (mem_union.mp m).elim (low a)
      (fun m => by have := no a m; have := cap a; have := floor a; omega))
    rw [card_union_of_disjoint PD,four,dc] at h; omega
  have rowBound (f) (fm : f∈F) (C : Finset V) (cs : C⊆A) (ban : Disjoint C (N f)) :
      G.degree f≤(mask G E f).card+(8-C.card) := by
    have sub : N f ⊆ mask G E f∪(A\C) := by
      intro t m
      rcases mem_union.mp (env f fm m) with h|h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun c => Finset.disjoint_left.mp ban c m⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨m,h⟩)
    exact (size f).symm.le.trans ((card_le_card sub).trans ((card_union_le _ _).trans_eq
      (by rw [card_sdiff_of_subset cs,ac])))
  have block {f a} (fa : a∈N f) : Disjoint (I a) (N f) := Finset.disjoint_left.mpr fun t m tf =>
    neighbor_independent G sat.prop f a t fa tf ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have maskOne {a b f : V} (ep : ({a,b}:Finset V)=E) (fa : a∈N f) (fb : b∉N f) : mask G E f={a} := by
    rw [←ep]; ext t
    simp only [mask,mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,e|e⟩; exact e; exact False.elim (fb (e ▸ h))
    · rintro rfl; exact ⟨fa,Or.inl rfl⟩
  have oneOf (a b) (ep : ({a,b}:Finset V)=E) (exc : ¬I a⊆I b) :
      ∃ f∈D,b∈N f ∧ a∉N f := by
    obtain ⟨p,pa,pb⟩ := not_subset.mp exc
    have pA := (mem_inter.mp pa).2
    have ap := sym (mem_inter.mp pa).1
    have bp : b∉N p := fun m => pb (mem_inter.mpr ⟨sym m,pA⟩)
    have p0 : I p=∅ := eq_empty_iff_forall_notMem.mpr fun t m =>
      ia p pA t (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have h := part p
    rw [p0,maskOne ep ap bp,card_empty,card_singleton] at h
    have big : 1<(T p).card := by have := rcap p; have := floor p; omega
    obtain ⟨f,fp,nx⟩ := exists_mem_ne big x
    have fm : f∈D := mem_erase.mpr ⟨nx,(mem_inter.mp fp).2⟩
    have na : a∉N f := fun af => neighbor_independent G sat.prop p a f ap (mem_inter.mp fp).1
      ((G.mem_neighborFinset _ _).mp af).symm
    obtain ⟨t,tm⟩ := sees f fm
    have te : t∈({a,b}:Finset V) := ep.symm ▸ (mem_inter.mp tm).2
    have tb : t=b := mem_singleton.mp ((mem_insert.mp te).resolve_left
      (fun e => na (e ▸ (mem_inter.mp tm).1)))
    exact ⟨f,fm,tb ▸ (mem_inter.mp tm).1,na⟩
  have sameE : ({i,j}:Finset V)=E := rfl
  have revE : ({j,i}:Finset V)=E := pair_comm ..
  have smallOne (a b) (ep : ({a,b}:Finset V)=E) (exc : ¬I a⊆I b) : (I b).card≤2 := by
    obtain ⟨f,fm,bf,af⟩ := oneOf a b ep exc
    have h := rowBound f (dF fm) (I b) inter_subset_right (block bf)
    rw [maskOne ((pair_comm b a).trans ep) bf af,card_singleton] at h
    have := floor f; omega
  -- Incomparable attachments would make every member of F other than x low.
  have nested : I i⊆I j ∨ I j⊆I i := by
    by_contra! h
    obtain ⟨hi,hj⟩ := h
    have bi := smallOne j i revE hj; have bj := smallOne i j sameE hi
    obtain ⟨p,pi,pj⟩ := not_subset.mp hi
    have sub : insert p (I j)⊆I i∪I j := insert_subset (mem_union_left _ pi) subset_union_right
    have un := card_le_card sub; rw [card_insert_of_notMem pj] at un
    obtain ⟨f,fm,df⟩ := highD
    have capE : (mask G E f).card≤2 := (card_le_card (show mask G E f⊆E from inter_subset_right)).trans_eq (card_pair ne)
    by_cases fi : i∈N f
    · by_cases fj : j∈N f
      · have b := rowBound f (dF fm) (I i∪I j) (union_subset inter_subset_right inter_subset_right)
          (disjoint_union_left.mpr ⟨block fi,block fj⟩)
        omega
      · have b := rowBound f (dF fm) (I i) inter_subset_right (block fi)
        rw [maskOne sameE fi fj,card_singleton] at b; omega
    · obtain ⟨t,m⟩ := sees f fm
      have fj : j∈N f := by
        rcases mem_insert.mp (mem_inter.mp m).2 with e|k
        · exact False.elim (fi (e ▸ (mem_inter.mp m).1))
        · exact mem_singleton.mp k ▸ (mem_inter.mp m).1
      have b := rowBound f (dF fm) (I j) inter_subset_right (block fj)
      rw [maskOne revE fj fi,card_singleton] at b; omega
  obtain ⟨a,b,ep,ab,sub,attach'⟩ : ∃ a b : V,({a,b}:Finset V)=E ∧ a≠b ∧ I a⊆I b ∧ 4≤(I a).card+(I b).card := by
    rcases nested with h|h
    · exact ⟨i,j,sameE,ne,h,attach⟩
    · exact ⟨j,i,revE,ne.symm,h,by omega⟩
  have am : a∈E := ep ▸ mem_insert_self _ _
  have bm : b∈E := ep ▸ mem_insert_of_mem (mem_singleton_self _)
  have af (f) (fm : f∈D) : a∈N f := by
    by_contra no
    obtain ⟨t,tm⟩ := sees f fm
    have te : t∈({a,b}:Finset V) := ep.symm ▸ (mem_inter.mp tm).2
    have bf : b∈N f := (mem_singleton.mp ((mem_insert.mp te).resolve_left (fun e => no (e ▸ (mem_inter.mp tm).1)))) ▸ (mem_inter.mp tm).1
    have nfa : f≠a := fun e => mem_compl.mp (fs (dF fm)) (mem_union_right _ (e ▸ am))
    obtain ⟨p,pf,pa⟩ := common_of_missing G sat nfa (fun e => no ((G.mem_neighborFinset _ _).mpr e))
    rcases mem_union.mp (env f (dF fm) pf) with pA|pE
    · exact Finset.disjoint_left.mp (block bf) (sub (mem_inter.mpr ⟨pa,pA⟩)) pf
    · exact ie a am p pE ((G.mem_neighborFinset _ _).mp pa)
  have atr : T a=D := by
    apply Subset.antisymm
    · intro t tm; exact mem_erase.mpr ⟨fun e => out a am (sym (e ▸ (mem_inter.mp tm).1)),(mem_inter.mp tm).2⟩
    · intro t tm; exact mem_inter.mpr ⟨sym (af t tm),dF tm⟩
  obtain ⟨f,fm,df⟩ := highD
  have cutrow := rowBound f (dF fm) (I a) inter_subset_right (block (af f fm))
  have ce : (mask G E f).card≤2 := (card_le_card (show mask G E f⊆E from inter_subset_right)).trans_eq (card_pair ne)
  have slim : (I a).card≤2 := by omega
  have paCount := part a
  rw [atr,dc,zerE a am,card_empty] at paCount
  obtain ⟨z,zm⟩ : (mask G R a).Nonempty := card_pos.mp (by have := floor a; omega)
  -- A shared attachment sees four vertices in R, hence an entire side.
  have shared (p) (pm : p∈I a) : (mask G R p).card=4 := by
    have pA := (mem_inter.mp pm).2
    have p0 : I p=∅ := eq_empty_iff_forall_notMem.mpr fun t m =>
      ia p pA t (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have pE : mask G E p=E := inter_eq_right.mpr (ep ▸ insert_subset (sym (mem_inter.mp pm).1)
      (singleton_subset_iff.mpr (sym (mem_inter.mp (sub pm)).1)))
    have pF : T p={x} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨sym pA,xF⟩))
      intro t tm
      by_contra no
      have td : t∈D := mem_erase.mpr ⟨fun h => no (mem_singleton.mpr h),(mem_inter.mp tm).2⟩
      exact Finset.disjoint_left.mp (block (af t td)) pm (sym (mem_inter.mp tm).1)
    have h := part p
    rw [low p (ip a am pm),p0,pE,pF,card_empty,card_singleton,show E.card=2 from card_pair ne] at h
    omega
  obtain ⟨Y,O,zY,pure,cY,indY,cover,sep⟩ : ∃ Y O : Finset V,z∈Y ∧
      (∀ p∈I a,mask G R p=Y ∨ mask G R p=O) ∧ Y.card=4 ∧ Independent G Y ∧ Y∪O=R ∧ Disjoint Y O := by
    rcases mem_union.mp (cov0.symm ▸ (mem_inter.mp zm).2) with m|m
    · exact ⟨L,H,m,fun p pm => sides p (shared p pm),l0,indL,cov0,dis0⟩
    · exact ⟨H,L,m,fun p pm => (sides p (shared p pm)).symm,h0,indH,(union_comm H L).trans cov0,dis0.symm⟩
  have rr (p) (pm : p∈I a) : mask G R p=O := (pure p pm).resolve_left (fun e =>
    neighbor_independent G sat.prop a p z (mem_inter.mp pm).1 (mem_inter.mp zm).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (show z∈mask G R p from e.symm ▸ zY)).1))
  have res : mask G R a⊆Y := by
    obtain ⟨p,pm⟩ := ine a am
    intro t tm
    rcases mem_union.mp (cover.symm ▸ (mem_inter.mp tm).2) with y|o
    · exact y
    · exact False.elim (neighbor_independent G sat.prop a p t (mem_inter.mp pm).1 (mem_inter.mp tm).1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp (show t∈mask G R p from (rr p pm).symm ▸ o)).1))
  have yR : Y⊆R := cover ▸ subset_union_left
  -- Maximality now fills the opposite side in the smaller endpoint's row.
  have all : Y⊆mask G R a := by
    intro y ym
    apply mem_inter.mpr ⟨?_,yR ym⟩
    by_contra no
    have outsideS := mem_compl.mp (mem_sdiff.mp (yR ym)).1
    have ay : a≠y := fun e => outsideS (mem_union_right _ (e ▸ am))
    obtain ⟨t,ta,ty⟩ := common_of_missing G sat ay (fun e => no ((G.mem_neighborFinset _ _).mpr e))
    by_cases ts : t∈S
    · rcases mem_union.mp ts with h|h
      · have yo : y∈O := rr t (mem_inter.mpr ⟨ta,h⟩) ▸ (mem_inter.mpr ⟨sym ty,yR ym⟩ : y∈mask G R t)
        exact Finset.disjoint_left.mp sep ym yo
      · exact ie a am t h ((G.mem_neighborFinset _ _).mp ta)
    · by_cases tf : t∈F
      · exact outsideS (env t tf (sym ty))
      · exact indY y ym t (res (mem_inter.mpr ⟨ta,mem_sdiff.mpr ⟨mem_compl.mpr ts,tf⟩⟩)) ((G.mem_neighborFinset _ _).mp ty)
  have sizeR : (mask G R a).card=4 := (congrArg Finset.card (Subset.antisymm res all)).trans cY
  have aPos := card_pos.mpr (ine a am)
  have one : (I a).card=1 := by have := cap a; omega
  have da : G.degree a=8 := by omega
  have uniq (v) (eq : N v=N a) : v=a := by
    obtain ⟨p,pm⟩ := ine a am
    have va : v∉A := fun h => ia v h p (mem_inter.mp pm).2 ((G.mem_neighborFinset _ _).mp
      (show p∈N v by rw [eq]; exact (mem_inter.mp pm).1))
    have vb : v∉B := fun h => (mem_union.mp h).elim
      (fun h => avoidB a am (mem_union_left _ (sym (eq ▸ sym h))))
      (fun h => avoidB a am (mem_union_right _ (sym (eq ▸ sym h))))
    have ve : v∈({a,b}:Finset V) := ep.symm ▸ (pair ▸ (mem_sdiff.mpr ⟨mem_compl.mpr va,vb⟩ : v∈Aᶜ\B))
    rcases mem_insert.mp ve with e|m
    · exact e
    · have same : I b=I a := by
        have ha : N b=N a := mem_singleton.mp m ▸ eq
        change N b∩A=N a∩A; rw [ha]
      have h := congrArg Finset.card same; omega
  let K := (N a).filter fun t => G.degree t=7
  have many : 4≤K.card := PairHigh85.singleton_four_seven_85 G sat order mass cap floor a da uniq bad
  have budget := six_low G order mass cap (P∪K) (fun t m => (mem_union.mp m).elim (low t) (fun k => (mem_filter.mp k).2))
  have hit : P∩K⊆I a := fun t h => mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp h).2).1,inside (mem_inter.mp h).1⟩
  have h := card_le_card hit
  have eq := card_union_add_card_inter P K
  omega

#print axioms independent_exterior_cut_85

/-- The two full twin pairs have five, six, or seven common neighbours. -/
theorem five_common_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (full : ∀ t∈G.neighborFinset x\P,G.degree t=8) :
    let A := G.neighborFinset x
    let Q := A\P
    ∃ q∈Q,∃ r∈Q,G.neighborFinset q≠G.neighborFinset r ∧
      (∀ t∈Q,G.neighborFinset t=G.neighborFinset q ∨ G.neighborFinset t=G.neighborFinset r) ∧
      (Q.filter fun t => G.neighborFinset t=G.neighborFinset q).card=2 ∧
      (Q.filter fun t => G.neighborFinset t=G.neighborFinset r).card=2 ∧
      let F := G.neighborFinset q∩G.neighborFinset r
      let E := Aᶜ\(G.neighborFinset q∪G.neighborFinset r)
      5≤F.card ∧ F.card≤7 ∧ E.card+2=F.card ∧
      ∀ f∈F,let T := G.neighborFinset f∩E
            G.neighborFinset f=T∪(A\T.biUnion fun t => G.neighborFinset t) := by
  classical
  intro A Q
  obtain ⟨q,qm,r,rm,diff,rows,qc,rc,lb,ub,ec,ind,shape⟩ := OverlapFour85.four_low_exterior_frontier_85
    G sat order mass cap floor bad x dx unique P inside four low full
  refine ⟨q,qm,r,rm,diff,rows,qc,rc,?_,ub,ec,shape⟩
  by_contra! small
  have fc : (G.neighborFinset q∩G.neighborFinset r).card=4 := by omega
  let E := Aᶜ\(G.neighborFinset q∪G.neighborFinset r)
  have two : E.card=2 := by change E.card+2=_ at ec; omega
  obtain ⟨i,j,ne,pair⟩ := card_eq_two.mp two
  have no := ind fc i (show i∈E from pair.symm ▸ mem_insert_self _ _) j
    (show j∈E from pair.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  exact bad (independent_exterior_cut_85 G sat order mass cap floor x dx unique P inside four low full
    q r qm rm diff rows fc i j pair ne no)

#print axioms five_common_frontier_85

/-- Four common neighbours for any distinct full rows at this root give a cut. -/
theorem four_overlap_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (full : ∀ t∈G.neighborFinset x\P,G.degree t=8)
    (q r : V) (qm : q∈G.neighborFinset x\P) (rm : r∈G.neighborFinset x\P)
    (diff : G.neighborFinset q≠G.neighborFinset r) (fc : (G.neighborFinset q∩G.neighborFinset r).card=4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨a,_,b,_,_,rows,_,_,lb,_⟩ := five_common_frontier_85 G sat order mass cap floor bad x dx unique P inside four low full
  rcases rows q qm with qa|qb <;> rcases rows r rm with ra|rb
  · exact diff (qa.trans ra.symm)
  · rw [qa,rb] at fc; omega
  · rw [qb,ra,inter_comm] at fc; omega
  · exact diff (qb.trans rb.symm)

#print axioms four_overlap_cut_85
end Erdos23AdjacentNine.QuietFour85
