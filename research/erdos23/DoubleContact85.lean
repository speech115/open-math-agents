import DeficientPath85

/-! A singleton touching exactly two deficient vertices forces a seventeen-edge cut. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.DoubleContact85
open private N symN totalDeficit from Deficit85
open private mask mask_add mask_disjoint transfer shift_into neighbor_independent Independent volume_union volume_peel independent_zero insert_independent_vertex from AdjacentNine
open private minimum_loss from ExchangeTwins85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem switches (D J S : Finset V) (js : J⊆Dᶜ) (sj : S⊆J) (ind : Independent G S)
    (rows : ∀ v∈J,(mask G J v).card+(mask G D v).card=G.degree v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    36+4*(∑ v∈S,(mask G J v).card)≤lossOn G univ (fun v => decide (v∈D))+2*(∑ v∈S,G.degree v) ∧
    ∀ i∈D,(mask G (D.erase i) i).card=1 → (∀ v∈S,i∈N G v) →
      36+4*(∑ v∈S,(mask G J v).card)+4*S.card+4≤
        lossOn G univ (fun v => decide (v∈D))+2*G.degree i+2*(∑ v∈S,G.degree v) := by
  classical
  have r := sum_congr (s₁:=S) rfl (fun v m => rows v (sj m))
  rw [sum_add_distrib] at r
  have dis : Disjoint D S := Finset.disjoint_left.mpr fun _ md sm => mem_compl.mp (js (sj sm)) md
  constructor
  · have move := shift_into G D S dis ind
    have bound := minimum_loss G bad (D∪S)
    omega
  · intro i id inside adj
    let I := D.erase i
    have single : Independent G {i} := by
      intro a am b bm; rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl _
    have di : Disjoint I {i} := Finset.disjoint_left.mpr fun _ m e => (ne_of_mem_erase m) (mem_singleton.mp e)
    have undo := shift_into G I {i} di single
    have join : I∪{i}=D := by rw [union_singleton,insert_erase id]
    rw [join,sum_singleton,sum_singleton,inside] at undo
    have move := shift_into G I S (dis.mono_left (erase_subset _ _)) ind
    have bound := minimum_loss G bad (I∪S)
    have count (v) (vm : v∈S) : (mask G D v).card=(mask G I v).card+1 := by
      have part := mask_add G v I {i} di
      have eq : mask G {i} v={i} := inter_eq_right.mpr (singleton_subset_iff.mpr (adj v vm))
      rwa [join,eq,card_singleton] at part
    have total := sum_congr (s₁:=S) rfl count
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one] at total
    omega

set_option maxHeartbeats 1400000 in
/-- A degree-eight replacement for a deficient neighbour at a double contact yields a cut, even when the omitted deficient vertex is not adjacent to the removed neighbour. -/
theorem full_double_exchange_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (x p q z : V) (dx : G.degree x=8) (dp : 5≤G.degree p) (pmax : G.degree p≤7)
    (qmin : 5≤G.degree q) (dq : G.degree q≤7) (dz : G.degree z=8) (px : p∈G.neighborFinset x) (qx : q∉G.neighborFinset x)
    (pz : G.Adj p z) (weight : (∑ v∈G.neighborFinset x,G.degree v)+G.degree q=66)
    (full : ∀ v,v∉G.neighborFinset x → v≠q → G.degree v=8)
    (common : G.neighborFinset z∩G.neighborFinset x={p})
    (pair : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G x
  let D := A∪{z}
  obtain ⟨J,jc,outside,wc,zc,includeLow,rows,hits,volume⟩ :=
    DeficientPath85.path_exchange_residual G sat order x p z dx dz px pz common pair
  let W := N G p∩J
  let Z := N G z∩J
  let H := J\(W∪Z)
  change J⊆Dᶜ at outside
  change W.card+2=G.degree p at wc
  change Z.card=5 at zc
  change ∀ h∈H,1≤(mask G W h).card at hits
  change ∀ v∈J,(mask G J v).card+(mask G D v).card=G.degree v at rows
  change (∑ v∈J,(mask G J v).card)+2=lossOn G univ (fun v => decide (v∈D)) at volume
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have za : z∉A := fun m => ia p px z m pz
  have az : Disjoint A {z} := Finset.disjoint_left.mpr fun _ m h => za (mem_singleton.mp h ▸ m)
  have single (v : V) : Independent G {v} := by
    intro a am b bm; rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl _
  have base := transfer G A {z} az ia (single z)
  have one : (mask G A z).card=1 := by change (N G z∩N G x).card=1; rw [common,card_singleton]
  change (∑ v∈A,G.degree v)+G.degree q=66 at weight
  rw [sum_singleton,sum_singleton,one,dz,mass] at base
  change lossOn G univ (fun v => decide (v∈D))+_= _ at base
  have qz : q≠z := by rintro rfl; omega
  have qj := includeLow q (by simpa [A,qz] using qx) (by omega)
  by_cases pq : G.Adj p q
  · exact bad (DeficientPath85.path_exchange_cut_85 G sat order mass x p q z dx dp pmax dq dz px qx pz pq weight full common pair)
  have qw : q∉W := fun m => pq ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  by_cases five : G.degree q=5 ∧ 6≤G.degree p
  · exact bad (SixSeven85.six_seven_exchange_cut_85 G sat.prop order mass x p q z dx five.2 five.1 dz px pz
      (by change (∑ i∈A,G.degree i)=61; omega) full common pair)
  have ws : W⊆J := inter_subset_right
  have zs : Z⊆J := inter_subset_right
  have wz : Disjoint W Z := Finset.disjoint_left.mpr fun i wi zi => neighbor_independent G sat.prop i p z
    (symN G (mem_inter.mp wi).1) (symN G (mem_inter.mp zi).1) pz
  have iw : Independent G W := fun a am b bm => neighbor_independent G sat.prop p a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  have iz : Independent G Z := fun a am b bm => neighbor_independent G sat.prop z a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  have high (v) (vj : v∈J) := full v (fun m => mem_compl.mp (outside vj) (mem_union_left _ m))

  -- Deleting W leaves the five independent vertices Z and at most two further vertices.
  let K := Z∪H
  have hs : H⊆J := sdiff_subset
  have wh : Disjoint W H := Finset.disjoint_left.mpr fun i wi hi => (mem_sdiff.mp hi).2 (mem_union_left _ wi)
  have zh : Disjoint Z H := Finset.disjoint_left.mpr fun i zi hi => (mem_sdiff.mp hi).2 (mem_union_right _ zi)
  have wk : Disjoint W K := disjoint_union_right.mpr ⟨wz,wh⟩
  have join : W∪K=J := by
    rw [show W∪K=(W∪Z)∪H from (union_assoc _ _ _).symm,union_sdiff_of_subset (union_subset ws zs)]
  have hc : H.card+G.degree p=7 := by
    rw [show H=J\(W∪Z) from rfl,card_sdiff_of_subset (union_subset ws zs),card_union_of_disjoint wz,jc,zc]
    omega
  have fullW (i) (wi : i∈W) := high i (ws wi) (fun e => qw (e ▸ wi))
  have totalW := sum_congr (s₁:=W) rfl fullW
  rw [sum_const,Nat.nsmul_eq_mul] at totalW
  have pD : (mask G (D.erase p) p).card=1 := by
    have eq : mask G (D.erase p) p={z} := by
      apply Subset.antisymm
      · intro w m
        exact (mem_union.mp (mem_of_mem_erase (mem_inter.mp m).2)).resolve_left fun wa =>
          ia p px w wa ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pz,
          mem_erase.mpr ⟨pz.ne.symm,mem_union_right _ (mem_singleton_self _)⟩⟩)
    rw [eq,card_singleton]
  have moveW := (switches G D J W outside ws iw rows bad).2 p (mem_union_left _ px) pD
    (fun v vm => symN G (mem_inter.mp vm).1)
  have sumW := volume_peel G K W wk.symm
  rw [union_comm K W,join,independent_zero G W iw,add_zero] at sumW
  have kVol := volume_union G Z H zh
  change (∑ i∈K,(mask G K i).card)=_ at kVol
  rw [independent_zero G Z iz,zero_add] at kVol
  have necessary : 50+G.degree q<7*G.degree p+(∑ i∈K,(mask G K i).card)+8 := by omega
  by_cases empty : H=∅
  · have jw : W∪Z=J := by simpa [K,empty] using join
    have qk : q∈W∪Z := jw.symm ▸ qj
    have qmem := (mem_union.mp qk).resolve_left qw
    have sumZ := sum_erase_add Z (fun i => G.degree i) qmem
    rw [sum_congr rfl (fun i (m : i∈Z.erase q) => high i (zs (mem_of_mem_erase m)) (ne_of_mem_erase m)),
      sum_const,Nat.nsmul_eq_mul,card_erase_of_mem qmem,zc] at sumZ
    have zD : mask G (D.erase z) z={p} := by
      have eq : D.erase z=A := by rw [show D=insert z A from by simp [D],erase_insert za]
      rw [eq]; exact common
    have moveZ := (switches G D J Z outside zs iz rows bad).2 z (mem_union_right _ (mem_singleton_self _))
      (by rw [zD,card_singleton]) (fun v vm => symN G (mem_inter.mp vm).1)
    have balZ := volume_peel G W Z wz
    rw [jw,independent_zero G Z iz,independent_zero G W iw] at balZ
    omega
  have bound (S : Finset V) (sj : S⊆J) (ind : Independent G S) (sf : ∀ i∈S,G.degree i=8) :
      2*(∑ i∈S,(mask G J i).card)+5≤8*S.card+G.degree q := by
    have move := (switches G D J S outside sj ind rows bad).1
    rw [sum_congr rfl sf,sum_const,Nat.nsmul_eq_mul] at move
    omega
  have pos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  by_cases ih : Independent G H
  · have minHits := sum_le_sum hits
    rw [sum_const,Nat.nsmul_eq_mul,mul_one] at minHits
    have count (i : V) : (mask G J i).card=(mask G W i).card+((mask G Z i).card+(mask G H i).card) := by
      rw [←join,mask_add G i W K wk,show K=Z∪H from rfl,mask_add G i Z H zh]
    have split := sum_congr (s₁:=H) rfl (fun i _ => count i)
    simp only [sum_add_distrib,independent_zero G H ih,zero_add,add_zero] at split kVol
    have totH := sum_le_sum (s:=H) (f:=fun i => G.degree i) (g:=fun _ => 8) (by
      intro i im; by_cases e : i=q
      · rw [e]; omega
      · exact (high i (hs im) e).le)
    rw [sum_const,Nat.nsmul_eq_mul] at totH
    have moveH := (switches G D J H outside hs ih rows bad).1
    have p6 : G.degree p=6 := by omega
    have h1 : H.card=1 := by omega
    obtain ⟨h,heq⟩ := card_eq_one.mp h1
    have hm : h∈H := heq.symm ▸ mem_singleton_self h
    have hj := hs hm
    simp only [heq,sum_singleton] at moveH
    rw [heq,sum_singleton,sum_singleton,sum_singleton] at split
    rw [heq,sum_singleton] at kVol
    have hit := hits h hm
    by_cases hq : h=q
    · rw [hq] at moveH split kVol hit
      omega
    have dh := high h hj hq
    have q7 : G.degree q=7 := by omega
    have hz4 : (mask G Z h).card=4 := by omega
    have hw1 : (mask G W h).card=1 := by omega
    obtain ⟨w,weq⟩ := card_eq_one.mp hw1
    have ⟨adj,wm⟩ := mem_inter.mp (show w∈mask G W h from weq.symm ▸ mem_singleton_self _)
    have edge := (G.mem_neighborFinset _ _).mp adj
    have dist := card_le_card (union_subset (show mask G Z h⊆Z from inter_subset_right) (show mask G Z w⊆Z from inter_subset_right))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop Z edge),zc,hz4] at dist
    have noW : (mask G W w).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i m =>
      iw w wm i (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
    have wh1 := card_le_card (show mask G H w⊆H from inter_subset_right)
    have cw := count w; rw [noW] at cw
    let S := insert h (W.erase w)
    have hw : h∉W := fun m => Finset.disjoint_left.mp wh m hm
    have dis : h∉W.erase w := fun m => hw (mem_of_mem_erase m)
    have ic : Independent G S := insert_independent_vertex G _ (fun a am b bm => iw a (mem_of_mem_erase am) b (mem_of_mem_erase bm)) h (by
      intro i im ei
      have mem : i∈mask G W h := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ei,mem_of_mem_erase im⟩
      exact ne_of_mem_erase im (mem_singleton.mp (weq ▸ mem)))
    have sc : S.card=4 := by
      rw [show S=insert h (W.erase w) from rfl,card_insert_of_notMem dis,card_erase_of_mem wm]; omega
    have sub : S⊆J := insert_subset hj ((erase_subset _ _).trans ws)
    have lim := bound S sub ic (fun i im => (mem_insert.mp im).elim (fun e => e.symm ▸ dh) (fun e => fullW _ (mem_of_mem_erase e)))
    rw [sc,show S=insert h (W.erase w) from rfl,sum_insert dis] at lim
    have add := sum_erase_add W (fun i => (mask G J i).card) wm
    omega
  · obtain ⟨i,im,j,jm,edge⟩ : ∃ i∈H,∃ j∈H,G.Adj i j := by by_contra! no; exact ih no
    have eq : ({i,j} : Finset V)=H := eq_of_subset_of_card_le (insert_subset im (singleton_subset_iff.mpr jm))
      (by rw [card_pair edge.ne]; omega)
    have inner (a b : V) (e : G.Adj a b) : (mask G {a,b} a).card=1 := by
      change (G.neighborFinset a∩{a,b}).card=1
      have m := (G.mem_neighborFinset _ _).mpr e
      simp [inter_insert_of_notMem,m,inter_singleton_of_mem]
    have no := card_le_card (union_subset (show mask G Z i⊆Z from inter_subset_right) (show mask G Z j⊆Z from inter_subset_right))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop Z edge),zc] at no
    have inside : (∑ v∈H,(mask G H v).card)=2 := by
      rw [←eq,sum_pair edge.ne,inner i j edge,show ({i,j}:Finset V)={j,i} from pair_comm i j,inner j i edge.symm]
    have count := congrArg card eq
    rw [card_pair edge.ne] at count
    rw [inside,←eq,sum_pair edge.ne] at kVol
    omega

#print axioms full_double_exchange_cut_85

private theorem profile_full (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ i,G.degree i≤8) (u v t : V) (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7) :
    ∀ i,i≠u → i≠v → i≠t → G.degree i=8 := by
  classical
  have uv : u≠v := by rintro rfl; omega
  have ut : u≠t := by rintro rfl; omega
  have vt : v≠t := by rintro rfl; omega
  have full (w) (wu : w≠u) (wv : w≠v) (wt : w≠t) : G.degree w=8 := by
    have lim := sum_le_sum_of_subset_of_nonneg (f:=fun i => 8-G.degree i)
      (show ({w,u,v,t} : Finset V)⊆univ from subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [wu,wv,wt]),sum_insert (by simp [uv,ut]),sum_insert (by simpa using vt),
      sum_singleton,du,dv,dt,totalDeficit G order mass cap] at lim
    have top := cap w; omega
  exact full

/-- At every singleton seeing exactly two of the three deficient vertices,
the repeated row replaces a neighbour by the unique omitted deficient vertex. -/
theorem double_contact_forces_low_exchange_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (u v t : V) (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (two : (G.neighborFinset x∩{u,v,t}).card=2) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let L : Finset V := {u,v,t}
    ∃ p∈A∩L,∃ q,L\A={q} ∧ G.neighborFinset q∩A={p} ∧
      2≤(univ.filter fun y => G.neighborFinset y=insert q (A.erase p)).card := by
  classical
  intro A L
  have uv : u≠v := by rintro rfl; omega
  have ut : u≠t := by rintro rfl; omega
  have vt : v≠t := by rintro rfl; omega
  have full := profile_full G order mass cap u v t du dv dt
  have high (i) (im : i∉L) : G.degree i=8 := by
    simp only [L,mem_insert,mem_singleton,not_or] at im
    exact full i im.1 im.2.1 im.2.2
  have degrees (i) (im : i∈L) : 5≤G.degree i ∧ G.degree i≤7 := by
    simp only [L,mem_insert,mem_singleton] at im
    rcases im with rfl|rfl|rfl <;> omega
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have lc : L.card=3 := by simp [L,uv,ut,vt]
  change (A∩L).card=2 at two
  have diff := card_sdiff_add_card_inter L A
  rw [inter_comm L A,two,lc] at diff
  obtain ⟨q,qe⟩ := card_eq_one.mp (show (L\A).card=1 by omega)
  have ⟨ql,qx⟩ := mem_sdiff.mp (show q∈L\A from qe.symm ▸ mem_singleton_self _)
  have outer (i) (off : i∉A) (ne : i≠q) : G.degree i=8 := high i (fun m =>
    ne (mem_singleton.mp (qe ▸ (mem_sdiff.mpr ⟨m,off⟩ : i∈L\A))))
  have aCount := card_sdiff_add_card_inter A L
  have aHigh := sum_congr (s₁:=A\L) rfl (fun v m => high v (mem_sdiff.mp m).2)
  rw [sum_const,Nat.nsmul_eq_mul] at aHigh
  have rowSum := sum_union (f:=fun i => G.degree i) (show Disjoint (A\L) (A∩L) from
    Finset.disjoint_left.mpr fun i im il => (mem_sdiff.mp im).2 (mem_inter.mp il).2)
  rw [sdiff_union_inter,aHigh] at rowSum
  have lowSum := sum_union (f:=fun i => G.degree i) (show Disjoint (L\A) (L∩A) from
    Finset.disjoint_left.mpr fun i im il => (mem_sdiff.mp im).2 (mem_inter.mp il).2)
  rw [sdiff_union_inter,qe,sum_singleton,inter_comm L A] at lowSum
  have total : (∑ i∈L,G.degree i)=18 := by simp [L,uv,ut,vt,du,dv,dt]
  have weight : (∑ i∈A,G.degree i)+G.degree q=66 := by omega
  obtain ⟨Y,_,keep,eqs,_,_,sharp,pair⟩ :=
    Contact85.repeated_exchange_567_85 G sat order mass cap u v t du dv dt full x dx unique two.ge bad
  change A\L⊆Y at keep
  have one := sharp two
  obtain ⟨p,pm⟩ := card_eq_one.mp (eqs.trans one)
  obtain ⟨z,zm⟩ := card_eq_one.mp one
  change A\Y={p} at pm
  change Y\A={z} at zm
  have ⟨pa,py⟩ := mem_sdiff.mp (show p∈A\Y from pm.symm ▸ mem_singleton_self p)
  have ⟨zy,za⟩ := mem_sdiff.mp (show z∈Y\A from zm.symm ▸ mem_singleton_self z)
  have pl : p∈L := by by_contra n; exact py (keep (mem_sdiff.mpr ⟨pa,n⟩))
  have retained {i : V} (im : i∈A) (ip : i≠p) : i∈Y := by
    by_contra n
    exact ip (mem_singleton.mp (pm ▸ (mem_sdiff.mpr ⟨im,n⟩ : i∈A\Y)))
  have row : Y=insert z (A.erase p) := by
    apply Subset.antisymm
    · intro i im; by_cases m : i∈A
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => py (e ▸ im),m⟩)
      · exact mem_insert.mpr (.inl (mem_singleton.mp (zm ▸ (mem_sdiff.mpr ⟨im,m⟩ : i∈Y\A))))
    · exact insert_subset zy (fun i im => retained (mem_of_mem_erase im) (ne_of_mem_erase im))
  obtain ⟨y,ym⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) pair)
  have yr : G.neighborFinset y=Y := (mem_filter.mp ym).2
  have iy : Independent G Y := fun i im j jm => neighbor_independent G sat.prop y i j (yr.symm ▸ im) (yr.symm ▸ jm)
  have overlap : N G z∩A⊆{p} := by
    intro i m
    by_contra n
    have im := retained (mem_inter.mp m).2 (fun e => n (mem_singleton.mpr e))
    exact iy z zy i im ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have pz : G.Adj p z := by
    by_contra no
    have larger := insert_independent_vertex G A ia z (by
      intro i im edge
      have ip := mem_singleton.mp (overlap (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,im⟩))
      exact no (ip ▸ edge.symm))
    have independent : G.IsIndepSet (↑(insert z A) : Set V) := fun _ m _ n _ => larger _ m _ n
    have lim := independent.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    rw [card_insert_of_notMem za,ac] at lim
    omega
  have common : N G z∩A={p} := Subset.antisymm overlap
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pz.symm,pa⟩))
  rw [row] at pair
  by_cases e : z=q
  · exact ⟨p,mem_inter.mpr ⟨pa,pl⟩,q,qe,e ▸ common,e ▸ pair⟩
  have dp := degrees p pl
  have dq := degrees q ql
  exact (bad (full_double_exchange_cut_85 G sat order mass x p q z dx dp.1 dp.2 dq.1 dq.2
    (outer z za e) pa qx pz weight outer common pair)).elim

#print axioms double_contact_forces_low_exchange_567_85

open private hits insert_loss mono loss_by_sides from AdjacentNine
open private edge_sum from FourSevens85
open private ind_union from FiveAvoid85
open private even_loss from Singleton85

/-- On adding a vertex, at most half of its edges into the coloured set need be monochromatic. -/
private theorem extend_gain (S T : Finset V) (c : V → Bool) (dis : Disjoint S T) :
    ∃ f : V → Bool,2*lossOn G (S∪T) f+(∑ i∈S,(mask G S i).card)≤
      2*lossOn G S c+∑ i∈S∪T,(mask G (S∪T) i).card := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨c,by simp⟩
  | @insert x T fresh ih =>
    let U := S∪T
    obtain ⟨f,old⟩ := ih (dis.mono_right (subset_insert _ _))
    have xu : x∉U := fun m => (mem_union.mp m).elim (fun h => Finset.disjoint_left.mp dis h (mem_insert_self _ _)) fresh
    have total : hits G U f x false+hits G U f x true=(mask G U x).card := by
      unfold hits
      rw [←sum_add_distrib,←edge_sum]
      apply sum_congr rfl
      intro y _
      change ((if G.Adj x y ∧ false=f y then 1 else 0)+(if G.Adj x y ∧ true=f y then 1 else 0))=(if G.Adj y x then (1:ℕ) else 0)
      rw [G.adj_comm y x]
      cases f y <;> by_cases e : G.Adj x y <;> simp [e]
    obtain ⟨b,hb⟩ : ∃ b,2*hits G U f x b≤(mask G U x).card := by
      by_cases h : 2*hits G U f x false≤(mask G U x).card
      · exact ⟨false,h⟩
      · exact ⟨true,by omega⟩
    have inc := volume_union G U {x} (Finset.disjoint_left.mpr fun _ m e => xu (mem_singleton.mp e ▸ m))
    have iz : Independent G {x} := by intro i im j jm; rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
    rw [union_singleton,independent_zero G {x} iz,sum_singleton] at inc
    refine ⟨Function.update f x b,?_⟩
    rw [union_insert]
    change 2*lossOn G (insert x U) _+_≤_+∑ i∈insert x U,(mask G (insert x U) i).card
    rw [insert_loss G U f x xu b]
    change 2*lossOn G U f+_≤_+(∑ i∈U,(mask G U i).card) at old
    omega

/-- The independent five-sets covering the residual vertices are the two sides of a bipartition. -/
private theorem twenty_edge_split (tri : G.CliqueFree 3) (R Q : Finset V) (rc : R.card=10)
    (vol : (∑ i∈R,(mask G R i).card)=40) (rows : ∀ q∈Q,(mask G R q).card=5)
    (cover : ∀ r∈R,∃ q∈Q,r∈N G q)
    (localCut : ∀ S⊆R,Independent G S → (∑ v∈S,(mask G R v).card)≤4*S.card+1) :
    ∃ U B : Finset V,U∪B=R ∧ Disjoint U B ∧ U.card=5 ∧ B.card=5 ∧ Independent G U ∧ Independent G B ∧
      ∀ q∈Q,mask G R q=U ∨ mask G R q=B := by
  classical
  let d := fun i => (mask G R i).card
  have indRow (i : V) : Independent G (mask G R i) := fun a am b bm => neighbor_independent G tri i a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  have both : ∃ U B : Finset V,U∪B=R ∧ Disjoint U B ∧ U.card=5 ∧ B.card=5 ∧ Independent G U ∧ Independent G B := by
    obtain ⟨r,rm⟩ := card_pos.mp (show 0<R.card by omega)
    obtain ⟨q,qm,pick⟩ : ∃ q∈Q,(∃ r∈R,5≤d r) → ∃ r∈mask G R q,5≤d r := by
      by_cases h : ∃ r∈R,5≤d r
      · obtain ⟨i,im,di⟩ := h
        obtain ⟨q,qm,iq⟩ := cover i im
        exact ⟨q,qm,fun _ => ⟨i,mem_inter.mpr ⟨iq,im⟩,di⟩⟩
      · obtain ⟨q,qm,_⟩ := cover r rm
        exact ⟨q,qm,fun e => (h e).elim⟩
    let U := mask G R q
    let B := R\U
    have ur : U⊆R := inter_subset_right
    have bc : B.card=5 := by rw [show B=R\U from rfl,card_sdiff_of_subset ur,rc,show U.card=5 from rows q qm]
    have peel := volume_peel G B U sdiff_disjoint
    rw [sdiff_union_of_subset ur,vol,independent_zero G U (indRow _)] at peel
    by_cases s : 20≤∑ i∈U,d i
    · have zero : (∑ i∈B,(mask G B i).card)=0 := by dsimp only [d] at s; omega
      have ib : Independent G B := by
        intro i im j jm edge
        have le := single_le_sum (s:=B) (f:=fun i => (mask G B i).card) (fun _ _ => Nat.zero_le _) im
        have pos := card_pos.mpr (show (mask G B i).Nonempty from ⟨j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,jm⟩⟩)
        omega
      exact ⟨U,B,union_sdiff_of_subset ur,sdiff_disjoint.symm,rows q qm,bc,indRow _,ib⟩
    have parts := sum_sdiff ur (f:=d)
    have hvol : (∑ i∈R,d i)=40 := vol
    rw [hvol] at parts
    obtain ⟨b,bm,db⟩ : ∃ b∈B,5≤d b := by
      by_contra! no
      have ub := sum_le_sum (s:=B) (f:=d) (g:=fun _ => 4) (fun i im => Nat.le_of_lt_succ (no i im))
      rw [sum_const,Nat.nsmul_eq_mul,bc] at ub
      change (∑ i∈B,d i)+(∑ i∈U,d i)=40 at parts
      omega
    obtain ⟨a,am,da⟩ := pick ⟨b,(mem_sdiff.mp bm).1,db⟩
    have ne : a≠b := fun e => (mem_sdiff.mp bm).2 (e ▸ am)
    have edge : G.Adj a b := by
      by_contra no
      have ii : Independent G {a,b} := by
        intro i im j jm
        simp only [mem_insert,mem_singleton] at im jm
        rcases im with rfl|rfl <;> rcases jm with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact no | exact fun e => no e.symm
      have obs := localCut {a,b} (insert_subset (ur am) (singleton_subset_iff.mpr (mem_sdiff.mp bm).1)) ii
      rw [card_pair ne,sum_pair ne] at obs
      change d a+d b≤_ at obs
      omega
    have di := mask_disjoint G tri R edge
    have sub : mask G R a∪mask G R b⊆R := union_subset inter_subset_right inter_subset_right
    have size := card_le_card sub
    rw [card_union_of_disjoint di,rc] at size
    change d a+d b≤10 at size
    exact ⟨_,_,eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint di,rc]; change 10≤d a+d b; omega),
      di,(show d a=5 by omega),(show d b=5 by omega),indRow _,indRow _⟩
  obtain ⟨U,B,join,dis,uc,bc,iu,ib⟩ := both
  have ur : U⊆R := join ▸ subset_union_left
  have br : B⊆R := join ▸ subset_union_right
  have lower (S T : Finset V) (union : S∪T=R) (st : Disjoint S T) (ss : S.card=5)
      (is' : Independent G S) (it : Independent G T) (i) (im : i∈S) : 3≤d i := by
    have peel := volume_peel G T S st.symm
    rw [union_comm T S,union,independent_zero G S is',independent_zero G T it,vol] at peel
    have lim := localCut (S.erase i) ((erase_subset _ _).trans (show S⊆R from union ▸ subset_union_left))
      (fun a am b bm => is' a (mem_of_mem_erase am) b (mem_of_mem_erase bm))
    rw [card_erase_of_mem im,ss] at lim
    have sum := sum_erase_add S (fun x => (mask G R x).card) im
    dsimp only [d]; omega
  refine ⟨U,B,join,dis,uc,bc,iu,ib,?_⟩
  intro q qm
  let S := mask G R q
  have sr : S⊆R := inter_subset_right
  by_cases su : S⊆U
  · exact .inl (eq_of_subset_of_card_le su (by rw [uc]; exact (rows q qm).ge))
  by_cases sb : S⊆B
  · exact .inr (eq_of_subset_of_card_le sb (by rw [bc]; exact (rows q qm).ge))
  obtain ⟨a,am,na⟩ := not_subset.mp sb
  obtain ⟨b,bm,nb⟩ := not_subset.mp su
  have au := (mem_union.mp (show a∈U∪B from join.symm ▸ sr am)).resolve_right na
  have bb := (mem_union.mp (show b∈U∪B from join.symm ▸ sr bm)).resolve_left nb
  have opposite (i) (im : i∈S) (T P : Finset V) (iT : i∈T) (tp : T∪P=R) (ind : Independent G T) :
      mask G R i⊆P\S := by
    intro j jm
    have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    have inP := (mem_union.mp (show j∈T∪P from tp.symm ▸ (mem_inter.mp jm).2)).resolve_left (fun jt => ind i iT j jt edge)
    exact mem_sdiff.mpr ⟨inP,fun js => indRow q i im j js edge⟩
  have aR := opposite a am U B au join iu
  have rev : B∪U=R := (union_comm _ _).trans join
  have bR := opposite b bm B U bb rev ib
  have diff := card_le_card (show mask G R a∪mask G R b⊆R\S from union_subset
    (aR.trans (fun _ m => mem_sdiff.mpr ⟨br (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)) (bR.trans (fun _ m => mem_sdiff.mpr ⟨ur (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)))
  rw [card_union_of_disjoint (dis.symm.mono (aR.trans sdiff_subset) (bR.trans sdiff_subset)),
    card_sdiff_of_subset sr,rc,show S.card=5 from rows q qm] at diff
  have la := lower U B join dis uc iu ib a au
  have lb := lower B U rev dis.symm bc ib iu b bb
  change d a+d b≤_ at diff
  omega

set_option maxHeartbeats 1200000 in
/-- A degree-eight singleton adjacent to exactly two deficient vertices
already gives the required cut. -/
theorem double_contact_cut_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (u v t : V) (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (two : (G.neighborFinset x∩{u,v,t}).card=2) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G x
  let L : Finset V := {u,v,t}
  let Q := A\L
  obtain ⟨p,pm,q,qe,common,_⟩ := double_contact_forces_low_exchange_567_85 G sat order mass cap u v t du dv dt x dx unique two bad
  change p∈A∩L at pm
  change L\A={q} at qe
  change N G q∩A={p} at common
  have uv : u≠v := by rintro rfl; omega
  have ut : u≠t := by rintro rfl; omega
  have vt : v≠t := by rintro rfl; omega
  have full := profile_full G order mass cap u v t du dv dt
  have high (i) (im : i∉L) : G.degree i=8 := by
    simp only [L,mem_insert,mem_singleton,not_or] at im
    exact full i im.1 im.2.1 im.2.2
  have degrees (i) (im : i∈L) : 5≤G.degree i ∧ G.degree i≤7 := by
    simp only [L,mem_insert,mem_singleton] at im
    rcases im with rfl|rfl|rfl <;> omega
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  change (A∩L).card=2 at two
  have ⟨ql,qx⟩ := mem_sdiff.mp (show q∈L\A from qe.symm ▸ mem_singleton_self _)
  have outer (i) (off : i∉A) (ne : i≠q) : G.degree i=8 := high i (fun m =>
    ne (mem_singleton.mp (qe ▸ (mem_sdiff.mpr ⟨m,off⟩ : i∈L\A))))
  have aCount := card_sdiff_add_card_inter A L
  have aHigh := sum_congr (s₁:=A\L) rfl (fun v m => high v (mem_sdiff.mp m).2)
  rw [sum_const,Nat.nsmul_eq_mul] at aHigh
  have rowSum := sum_union (f:=fun i => G.degree i) (show Disjoint (A\L) (A∩L) from
    Finset.disjoint_left.mpr fun i im il => (mem_sdiff.mp im).2 (mem_inter.mp il).2)
  rw [sdiff_union_inter,aHigh] at rowSum
  have lowSum := sum_union (f:=fun i => G.degree i) (show Disjoint (L\A) (L∩A) from
    Finset.disjoint_left.mpr fun i im il => (mem_sdiff.mp im).2 (mem_inter.mp il).2)
  rw [sdiff_union_inter,qe,sum_singleton,inter_comm L A] at lowSum
  have total : (∑ i∈L,G.degree i)=18 := by simp [L,uv,ut,vt,du,dv,dt]
  have weight : (∑ i∈A,G.degree i)+G.degree q=66 := by omega
  have six : Q.card=6 := by change (A\L).card=6; omega
  have qa : Q⊆A := sdiff_subset
  have clean (i) (im : i∈Q) := high i (mem_sdiff.mp im).2
  have dq := degrees q ql
  let Z := Aᶜ.filter fun r => Disjoint (N G r) Q
  let F := univ.filter fun f => Q⊆N G f
  let D := A∪Z
  let R := Dᶜ\F
  have zc : Z.card=1 := Contact85.six_core_one_extension_85 G sat order mass cap x dx unique Q qa six clean (show (∑ i∈A,G.degree i)≤61 by omega) bad
  have qmem : q∈Z := mem_filter.mpr ⟨mem_compl.mpr qx,Finset.disjoint_left.mpr (by
    intro i iq im
    have ip := mem_singleton.mp (common ▸ (mem_inter.mpr ⟨iq,qa im⟩ : i∈N G q∩A))
    exact (mem_sdiff.mp im).2 (ip.symm ▸ (mem_inter.mp pm).2))⟩
  have zEq : Z={q} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr qmem) (by rw [zc,card_singleton])).symm
  obtain ⟨_,_,many,fside,_⟩ := Contact85.contact_window_85 G sat order mass cap x dx unique Q qa (Or.inr six) clean
    (show (∑ i∈A,G.degree i)≤61 by omega) (by omega) bad
  change Z.card+2≤F.card at many
  change ∀ f∈F,N G f⊆D at fside
  obtain ⟨q₀,q₀m⟩ := card_pos.mp (show 0<Q.card by omega)
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun z za zm => mem_compl.mp (mem_filter.mp zm).1 za
  have fd : F⊆Dᶜ := by
    intro f fm
    have qf := (mem_filter.mp fm).2 q₀m
    exact mem_compl.mpr fun m => (mem_union.mp m).elim
      (fun fa => ia f fa q₀ (qa q₀m) ((G.mem_neighborFinset _ _).mp qf))
      (fun fz => Finset.disjoint_left.mp (mem_filter.mp fz).2 qf q₀m)
  have fr : Disjoint F R := sdiff_disjoint.symm
  have rsub : R⊆Dᶜ := sdiff_subset
  have qd : Q⊆D := qa.trans subset_union_left
  have dis (S H : Finset V) (sd : S⊆D) (hd : H⊆Dᶜ) : Disjoint S H :=
    Finset.disjoint_left.mpr fun _ sm hm => mem_compl.mp (hd hm) (sd sm)
  have qr := dis Q R qd rsub
  have anti (r) (rm : r∈R) (f) (fm : f∈F) : ¬G.Adj r f := fun e =>
    mem_compl.mp (rsub rm) (fside f fm ((G.mem_neighborFinset _ _).mpr e.symm))
  have if' : Independent G F := fun f fm v vm e => mem_compl.mp (fd vm) (fside f fm ((G.mem_neighborFinset _ _).mpr e))
  have atMost (r) (_ : r∈R) : (mask G R r).card+F.card≤8 := by
    let S := mask G R r
    have sr : S⊆R := inter_subset_right
    have is' : Independent G S := fun i im j jm => neighbor_independent G sat.prop r i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    have ib := ind_union G S F is' if' (fun i im f fm => anti i (sr im) f fm)
    have h : G.IsIndepSet (↑(S∪F) : Set V) := fun _ m _ n _ => ib _ m _ n
    have bound := h.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    rwa [card_union_of_disjoint (fr.symm.mono_left sr)] at bound
  have dc : D.card=9 := by rw [show D=A∪Z from rfl,card_union_of_disjoint az,ac,zc]
  have rcount : R.card+F.card=13 := by
    change (Dᶜ\F).card+F.card=13
    rw [card_sdiff_of_subset fd,card_compl,dc,order]
    have h := card_le_card fd
    rw [card_compl,dc,order] at h; omega
  have iz : Independent G Z := by rw [zEq]; intro i im j jm; rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
  have one : (mask G A q).card=1 := by change (N G q∩A).card=1; rw [common,card_singleton]
  have inD := volume_union G A Z az
  rw [independent_zero G A ia,independent_zero G Z iz,show (∑ z∈Z,(mask G A z).card)=1 by rw [zEq,sum_singleton,one]] at inD
  change (∑ i∈D,(mask G D i).card)=_ at inD
  have base := transfer G A Z az ia iz
  change lossOn G univ (fun i => decide (i∈D))+_= _ at base
  rw [show (∑ z∈Z,G.degree z)=G.degree q by rw [zEq,sum_singleton],
    show (∑ z∈Z,(mask G A z).card)=1 by rw [zEq,sum_singleton,one],mass,weight] at base
  have empty (T : Finset V) (sub : T⊆Dᶜ) (f) (fm : f∈F) : (mask G T f).card=0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i m => mem_compl.mp (sub (mem_inter.mp m).2) (fside f fm (mem_inter.mp m).1))
  have split := volume_peel G R F fr.symm
  rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,sum_congr rfl (empty F fd),sum_const_zero,
    sum_congr rfl (empty Dᶜ Subset.rfl),sum_const_zero] at split
  have loss := loss_by_sides G D
  have vol : (∑ i∈R,(mask G R i).card)=40 := by omega
  have fc : F.card=3 := by
    by_contra no
    have too := sum_le_sum (s:=R) (g:=fun _ => 4) (fun i im => show (mask G R i).card≤4 by have h := atMost i im; omega)
    rw [sum_const,Nat.nsmul_eq_mul,vol] at too; omega
  have rc : R.card=10 := by omega
  have rows (q) (qm : q∈Q) : (mask G R q).card=5 := by
    have out : N G q⊆Dᶜ := by
      intro j jm
      exact mem_compl.mpr fun m => (mem_union.mp m).elim
        (fun ja => ia q (qa qm) j ja ((G.mem_neighborFinset _ _).mp jm))
        (fun jz => Finset.disjoint_left.mp (mem_filter.mp jz).2 (symN G jm) qm)
    have exact : mask G F q=F := inter_eq_right.mpr (fun f fm => symN G ((mem_filter.mp fm).2 qm))
    have z := mask_add G q R F fr.symm
    rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,exact,fc,show mask G Dᶜ q=N G q from inter_eq_left.mpr out,
      G.card_neighborFinset_eq_degree,clean q qm] at z
    omega
  have hit (r) (rm : r∈R) : ∃ q∈Q,r∈N G q := by
    by_contra! no
    have rd := mem_compl.mp (rsub rm)
    have rz : r∈Z := mem_filter.mpr ⟨mem_compl.mpr (fun m => rd (mem_union_left _ m)),
      Finset.disjoint_left.mpr fun q qr qm => no q qm (symN G qr)⟩
    exact rd (mem_union_right _ rz)
  have part (i) (im : i∈R) : (mask G R i).card+(mask G D i).card=G.degree i := by
    have iF : mask G F i=∅ := eq_empty_iff_forall_notMem.mpr fun f fm => anti i im f (mem_inter.mp fm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp fm).1)
    have a := mask_add G i R F fr.symm
    rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,iF,card_empty,add_zero] at a
    have b := mask_add G i Dᶜ D disjoint_compl_left
    rw [union_comm,union_compl,show (mask G univ i).card=G.degree i by simp [mask],a] at b; exact b.symm
  have fullR (r) (rm : r∈R) : G.degree r=8 := outer r (fun ra => mem_compl.mp (rsub rm) (mem_union_left _ ra))
    (fun e => mem_compl.mp (rsub rm) (mem_union_right _ (e.symm ▸ qmem)))
  have localCut (S : Finset V) (sr : S⊆R) (ii : Independent G S) : (∑ i∈S,(mask G R i).card)≤4*S.card+1 := by
    have h := (switches G D R S rsub sr ii part bad).1
    rw [sum_congr rfl (fun i im => fullR i (sr im)),sum_const,Nat.nsmul_eq_mul] at h; omega
  obtain ⟨U,B,join,dis,uc,bc,iu,ib,which⟩ := twenty_edge_split G sat.prop R Q rc vol rows hit localCut
  let P := Q.filter fun i => mask G R i=U
  let T := Q\P
  let f := fun i => decide (i∈T∪U)
  have iq : Independent G Q := fun i im j jm => ia i (qa im) j (qa jm)
  have tq : T⊆Q := sdiff_subset
  have pq : P⊆Q := filter_subset _ _
  have ur : U⊆R := join ▸ subset_union_left
  have br : B⊆R := join ▸ subset_union_right
  have uSide : Independent G (T∪U) := ind_union G T U (fun i im j jm => iq i (tq im) j (tq jm)) iu (by
    intro i im j jm edge
    have row := (which i (tq im)).resolve_left (fun e => (mem_sdiff.mp im).2 (mem_filter.mpr ⟨tq im,e⟩))
    exact Finset.disjoint_left.mp dis jm (row ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,ur jm⟩ : j∈mask G R i)))
  have bSide : Independent G (P∪B) := ind_union G P B (fun i im j jm => iq i (pq im) j (pq jm)) ib (by
    intro i im j jm edge
    have row := (mem_filter.mp im).2
    exact Finset.disjoint_left.mp dis (row ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,br jm⟩ : j∈mask G R i)) jm)
  have clear : Disjoint (T∪U) (P∪B) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨sdiff_disjoint,qr.mono tq br⟩,disjoint_union_right.mpr ⟨qr.symm.mono ur pq,dis⟩⟩
  have cover : (T∪U)∪(P∪B)=Q∪R := by
    calc
      _=(T∪P)∪(U∪B) := by ac_rfl
      _=Q∪R := by rw [show T∪P=Q from sdiff_union_of_subset pq,join]
  have zero : lossOn G (Q∪R) f=0 := by
    rw [←cover]
    apply sum_eq_zero
    intro i im
    apply sum_eq_zero
    intro j jm
    rcases mem_union.mp im with im|im <;> rcases mem_union.mp jm with jm|jm
    · simp [mono,uSide _ im _ jm]
    · have a : f i=true := decide_eq_true im
      have b : f j=false := decide_eq_false (fun h => Finset.disjoint_left.mp clear h jm)
      simp [mono,a,b]
    · have a : f j=true := decide_eq_true jm
      have b : f i=false := decide_eq_false (fun h => Finset.disjoint_left.mp clear h im)
      simp [mono,a,b]
    · simp [mono,bSide _ im _ jm]
  have dense := volume_union G R Q qr.symm
  rw [union_comm R Q,vol,independent_zero G Q iq,sum_congr rfl rows,sum_const,Nat.nsmul_eq_mul,six] at dense
  obtain ⟨c,cheap⟩ := extend_gain G (Q∪R) (Q∪R)ᶜ f disjoint_compl_right
  rw [union_compl,zero,dense] at cheap
  have allvol : (∑ i∈(univ : Finset V),(mask G univ i).card)=170 := by simp [mask,G.sum_degrees_eq_twice_card_edges,mass]
  rw [allvol] at cheap
  have low := Nat.lt_of_not_ge (fun h => bad ⟨c,h⟩)
  obtain ⟨k,hk⟩ := even_loss G c
  omega

#print axioms double_contact_cut_567_85

/-- An obstruction in this profile has a full vertex whose row occurs once and meets all three
deficient vertices. In particular they are pairwise nonadjacent. -/
theorem obstruction_has_triple_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (u v t : V)
    (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ x,G.degree x=8 ∧ (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧
      ({u,v,t}:Finset V)⊆G.neighborFinset x := by
  classical
  obtain ⟨x,dx,un,hit⟩ := PathLow85.double_contact_567_85 G sat order mass cap types u v t du dv dt
    (profile_full G order mass cap u v t du dv dt) bad
  refine ⟨x,dx,un,?_⟩
  let A := N G x
  let L : Finset V := {u,v,t}
  change 2≤(A∩L).card at hit
  have lc : L.card≤3 := by
    have j := card_insert_le u ({v,t}:Finset V)
    have k := card_insert_le v ({t}:Finset V)
    rw [card_singleton] at k
    change ({u,v,t}:Finset V).card≤3
    omega
  change L⊆A
  by_contra no
  have lt : (A∩L).card<L.card := by
    by_contra! ge
    have eq := eq_of_subset_of_card_le (show A∩L⊆L from inter_subset_right) ge
    exact no (eq ▸ (inter_subset_left : A∩L⊆A))
  exact bad (double_contact_cut_567_85 G sat order mass cap u v t du dv dt x dx un (show (A∩L).card=2 by omega))

#print axioms obstruction_has_triple_567_85

theorem adjacent_lows_cut_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (u v t : V)
    (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (edge : G.Adj u v ∨ G.Adj u t ∨ G.Adj v t) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨x,_,_,all⟩ := obstruction_has_triple_567_85 G sat order mass cap types u v t du dv dt bad
  have a := all (mem_insert_self u {v,t})
  have b := all (show v∈({u,v,t}:Finset V) by simp)
  have c := all (show t∈({u,v,t}:Finset V) by simp)
  rcases edge with e|e|e
  · exact neighbor_independent G sat.prop x u v a b e
  · exact neighbor_independent G sat.prop x u t a c e
  · exact neighbor_independent G sat.prop x v t b c e

#print axioms adjacent_lows_cut_567_85

end Erdos23AdjacentNine.DoubleContact85
