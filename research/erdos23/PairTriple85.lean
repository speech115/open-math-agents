import ThreeSevens85

/-! Triple contacts in the degree profile 5,7,7,7,8^18. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PairTriple85
open private N symN no_proper_containment sameSize from Deficit85
open private Independent mask mask_add volume_union volume_peel independent_zero maximum_family
  neighbor_independent transfer loss_by_sides mono from AdjacentNine
open private single_extension_row from Contact85
open private twenty_edge_split switches extend_gain from DoubleContact85
open private ind_union from FiveAvoid85
open private FiveHighParts.induced_volume internal_sum shift_into from AdjacentNine
open private totalDeficit from Deficit85
open private mantel_small from Contact85
open private minimum_loss from ExchangeTwins85
open private star_switch from TripleTwo85
open private complementary_four_sets from Contact85
open private insert_independent_vertex from AdjacentNine
open private even_loss from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem full_columns (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,N G v=N G x → v=x)
    (Q : Finset V) (qa : Q⊆N G x) (qc : 0<Q.card) (full : ∀ v∈Q,G.degree v=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := N G x
    let Z := Aᶜ.filter fun v => Disjoint (N G v) Q
    let F := univ.filter fun v => Q⊆N G v
    let D := A∪Z
    1≤Z.card ∧ Z.card+2≤F.card ∧ F⊆Dᶜ ∧ ∀ v∈F,N G v⊆D := by
  classical
  intro A Z F D
  let B := Q.biUnion (N G)
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have bound (I) (ind : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet (↑I : Set V) from fun _ m _ n _ => ind _ m _ n).card_le_indepNum.trans alpha
  have large := maximum_family G (N G) Q 8 (fun j h => (G.card_neighborFinset_eq_degree j).trans (full j h))
    (fun j _ a am b bm => neighbor_independent G sat.prop j a b am bm) bound (card_pos.mp (by omega))
  have ff : (univ.filter fun v => ∀ j∈Q,v∈N G j)=F := by
    ext v; simp only [F,mem_filter,mem_univ,true_and]; exact ⟨fun h j m => symN G (h j m),fun h j m => symN G (h m)⟩
  change 16≤B.card+(univ.filter fun v => ∀ j∈Q,v∈N G j).card at large
  rw [ff] at large
  have za {z} (zm : z∈Z) := mem_compl.mp (mem_filter.mp zm).1
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun _ m n => za n m
  have dc : D.card=8+Z.card := (card_union_of_disjoint az).trans (by rw [ac])
  have bd : B⊆Dᶜ := by
    intro v vm; obtain ⟨j,jm,vj⟩ := mem_biUnion.mp vm
    exact mem_compl.mpr fun vd => (mem_union.mp vd).elim
      (fun va => ia j (qa jm) v va ((G.mem_neighborFinset _ _).mp vj))
      (fun vz => Finset.disjoint_left.mp (mem_filter.mp vz).2 (symN G vj) jm)
  have bnd := card_le_card bd
  rw [card_compl,order,dc] at bnd
  have ds := card_le_univ D; rw [order,dc] at ds
  have many : Z.card+2≤F.card := by omega
  have covers (v) (vf : v∈F) : N G v⊆D := by
    intro w wm
    by_cases wa : w∈A
    · exact mem_union_left _ wa
    exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr wa,Finset.disjoint_left.mpr fun i iw iq =>
      neighbor_independent G sat.prop v w i wm ((mem_filter.mp vf).2 iq) ((G.mem_neighborFinset _ _).mp iw)⟩)
  obtain ⟨q,qm⟩ := card_pos.mp (show 0<Q.card by omega)
  have fd : F⊆Dᶜ := by
    intro v vf
    exact bd (mem_biUnion.mpr ⟨q,qm,symN G ((mem_filter.mp vf).2 qm)⟩)
  have pos : 1≤Z.card := by
    obtain ⟨v,vf,ne⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
    obtain ⟨w,wm,wa⟩ := not_subset.mp (show ¬N G v⊆A from fun s =>
      ne (unique v (no_proper_containment G sat s)))
    exact card_pos.mpr ⟨w,(mem_union.mp (covers v vf wm)).resolve_left wa⟩
  exact ⟨pos,many,fd,covers⟩

private theorem aligned_four (R U B S : Finset V) (join : U∪B=R) (dis : Disjoint U B)
    (uc : U.card=5) (bc : B.card=5) (iu : Independent G U) (ib : Independent G B)
    (vol : (∑ i∈R,(mask G R i).card)=40) (sr : S⊆R) (is' : Independent G S) (sc : S.card=4)
    (localCut : ∀ H⊆R,Independent G H → (∑ i∈H,(mask G R i).card)≤4*H.card+1) :
    S⊆U ∨ S⊆B := by
  classical
  let d := fun i => (mask G R i).card
  have side (T K : Finset V) (un : T∪K=R) (sep : Disjoint T K) (tc : T.card=5) (kc : K.card=5)
      (it : Independent G T) (ik : Independent G K) :
      4*(S∩T).card≤(S∩T).card*(5-(S∩K).card)+1 := by
    let W := S∩T
    let Z := S∩K
    have wt : W⊆T := inter_subset_right
    have zk : Z⊆K := inter_subset_right
    have tr : T⊆R := un ▸ subset_union_left
    have massT := volume_peel G K T sep.symm
    rw [union_comm K T,un,independent_zero G T it,independent_zero G K ik,vol] at massT
    change 40+0=0+2*(∑ i∈T,d i) at massT
    have upper := localCut (T\W) (sdiff_subset.trans tr) (fun i im j jm => it _ (mem_sdiff.mp im).1 _ (mem_sdiff.mp jm).1)
    have left := sum_sdiff wt (f:=d)
    have wlim := card_le_card wt
    rw [tc] at wlim
    change (∑ i∈T\W,d i)≤4*(T\W).card+1 at upper
    rw [card_sdiff_of_subset wt,tc] at upper
    have lower : 4*W.card≤(∑ i∈W,d i)+1 := by omega
    have small (i) (im : i∈W) : d i≤5-Z.card := by
      have sub : mask G R i⊆K\Z := by
        intro j jm
        have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
        have kj := (mem_union.mp (un.symm ▸ (mem_inter.mp jm).2)).resolve_left (fun jt => it _ (wt im) _ jt e)
        exact mem_sdiff.mpr ⟨kj,fun jz => is' _ (mem_inter.mp im).1 _ (mem_inter.mp jz).1 e⟩
      exact (card_le_card sub).trans_eq (by rw [card_sdiff_of_subset zk,kc])
    have h := sum_le_sum small
    rw [sum_const,Nat.nsmul_eq_mul] at h
    exact lower.trans (Nat.add_le_add_right h 1)
  have u := side U B join dis uc bc iu ib
  have b := side B U ((union_comm _ _).trans join) dis.symm bc uc ib iu
  have count := card_union_of_disjoint (dis.mono (show S∩U⊆U from inter_subset_right) (show S∩B⊆B from inter_subset_right))
  rw [←inter_union_distrib_left,join,inter_eq_left.mpr sr,sc] at count
  by_cases hs : (S∩U).card=4
  · exact Or.inl (show S⊆U from (eq_of_subset_of_card_le (show S∩U⊆S from inter_subset_left) (by omega)).symm ▸ (show S∩U⊆U from inter_subset_right))
  by_cases ht : (S∩B).card=4
  · exact Or.inr (show S⊆B from (eq_of_subset_of_card_le (show S∩B⊆S from inter_subset_left) (by omega)).symm ▸ (show S∩B⊆B from inter_subset_right))
  generalize (S∩U).card=a at u b count hs
  generalize (S∩B).card=e at u b count ht
  have ha : a=1 ∨ a=2 ∨ a=3 := by omega
  rcases ha with rfl|rfl|rfl <;> have he : e=3 ∨ e=2 ∨ e=1 := by omega
  all_goals rcases he with rfl|rfl|rfl <;> omega

private theorem aligned_rows_cut (mass : G.edgeFinset.card=85) (Q R U B : Finset V)
    (qr : Disjoint Q R) (iq : Independent G Q) (vol : (∑ i∈R,(mask G R i).card)=40)
    (join : U∪B=R) (dis : Disjoint U B) (iu : Independent G U) (ib : Independent G B)
    (which : ∀ q∈Q,mask G R q⊆U ∨ mask G R q⊆B)
    (total : 30≤∑ q∈Q,(mask G R q).card) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let P := Q.filter fun i => mask G R i⊆U
  let T := Q\P
  let f := fun i => decide (i∈T∪U)
  have tq : T⊆Q := sdiff_subset
  have pq : P⊆Q := filter_subset _ _
  have ur : U⊆R := join ▸ subset_union_left
  have br : B⊆R := join ▸ subset_union_right
  have uSide : Independent G (T∪U) := ind_union G T U (fun i im j jm => iq i (tq im) j (tq jm)) iu (by
    intro i im j jm edge
    have row := (which i (tq im)).resolve_left (fun e => (mem_sdiff.mp im).2 (mem_filter.mpr ⟨tq im,e⟩))
    exact Finset.disjoint_left.mp dis jm (row (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,ur jm⟩ : j∈mask G R i)))
  have bSide : Independent G (P∪B) := ind_union G P B (fun i im j jm => iq i (pq im) j (pq jm)) ib (by
    intro i im j jm edge
    have row := (mem_filter.mp im).2
    exact Finset.disjoint_left.mp dis (row (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,br jm⟩ : j∈mask G R i)) jm)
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
  rw [union_comm R Q,vol,independent_zero G Q iq] at dense
  obtain ⟨c,cheap⟩ := extend_gain G (Q∪R) (Q∪R)ᶜ f disjoint_compl_right
  rw [union_compl,zero,dense] at cheap
  have allvol : (∑ i∈(univ : Finset V),(mask G univ i).card)=170 := by simp [mask,G.sum_degrees_eq_twice_card_edges,mass]
  rw [allvol] at cheap
  have low := Nat.lt_of_not_ge (fun h => bad ⟨c,h⟩)
  obtain ⟨k,hk⟩ := even_loss G c
  omega

/-- A singleton meeting the two equal sevens and exactly one further deficient vertex
gives the required cut if just one vertex outside its row avoids its five full neighbours. -/
theorem one_candidate_pair_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (x j k a : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (pc : P.card=2) (da : G.degree a=7)
    (twins : ∀ v∈P,G.neighborFinset v=G.neighborFinset a)
    (degrees : (G.degree j=5 ∧ G.degree k=7) ∨ (G.degree j=7 ∧ G.degree k=5))
    (jp : j∉P) (inc : P⊆G.neighborFinset x) (jx : j∈G.neighborFinset x) (kx : k∉G.neighborFinset x)
    (full : ∀ v,v≠j → v≠k → v∉P → G.degree v=8)
    (one : ((G.neighborFinset x)ᶜ.filter fun z =>
      Disjoint (G.neighborFinset z) (G.neighborFinset x\insert j P)).card=1) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  change ∀ i∈P,N G i=N G a at twins
  let A := N G x
  let Q := A\insert j P
  let Z := Aᶜ.filter fun r => Disjoint (N G r) Q
  let F := univ.filter fun f => Q⊆N G f
  let D := A∪Z
  let R := Dᶜ\F
  change Z.card=1 at one
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have ia : Independent G A := fun i im h hm => neighbor_independent G sat.prop x i h im hm
  have low : insert j P⊆A := insert_subset jx inc
  have qa : Q⊆A := sdiff_subset
  have qc : Q.card=5 := by rw [show Q.card=_ from card_sdiff_of_subset low,ac,card_insert_of_notMem jp,pc]
  have clean (i) (im : i∈Q) : G.degree i=8 := by
    have m := (mem_sdiff.mp im).2
    exact full i (fun e => m (e ▸ mem_insert_self _ _)) (fun e => kx (e ▸ qa im)) (fun ip => m (mem_insert_of_mem ip))
  have outer (i) (im : i∉A) (ne : i≠k) := full i (fun e => im (e ▸ jx)) ne (fun ip => im (inc ip))
  have dP (i) (im : i∈P) := (sameSize G (twins i im)).trans da
  have weight : (∑ i∈A,G.degree i)+G.degree k=66 := by
    rw [←sdiff_union_of_subset low,sum_union (show Disjoint Q (insert j P) from sdiff_disjoint),
      sum_congr rfl clean,sum_const,Nat.nsmul_eq_mul,qc,sum_insert jp,sum_congr rfl dP,sum_const,Nat.nsmul_eq_mul,pc]
    rcases degrees with h|h <;> omega
  obtain ⟨_,many,fd,fside⟩ := full_columns G sat order mass cap x dx unique Q qa (by omega) clean bad
  change Z.card+2≤F.card at many
  change F⊆Dᶜ at fd
  change ∀ f∈F,N G f⊆D at fside
  have xf : x∈F := mem_filter.mpr ⟨mem_univ _,qa⟩
  obtain ⟨z,zEq⟩ := card_eq_one.mp one
  have zm : z∈Z := zEq.symm ▸ mem_singleton_self z
  have za : z∉A := mem_compl.mp (mem_filter.mp zm).1
  have dins : D=insert z A := by rw [show D=A∪Z from rfl,zEq,union_comm,singleton_union]
  have alt (f) (fm : f∈F.erase x) : N G f=insert z (A\N G z) := by
    have fo := mem_of_mem_erase fm
    have sub : N G f⊆insert z A := dins ▸ fside f fo
    obtain ⟨v,vm,va⟩ := not_subset.mp (show ¬N G f⊆A from fun h => ne_of_mem_erase fm (unique f (no_proper_containment G sat h)))
    have e := (mem_insert.mp (sub vm)).resolve_right va
    exact single_extension_row G sat A ia z f (e ▸ vm) (dins ▸ mem_compl.mp (fd fo)) sub
  have altCount := card_erase_of_mem xf
  have enough : 2≤(F.erase x).card := by omega
  obtain ⟨y,ym,yk⟩ := Finset.exists_mem_ne (s:=F.erase x) (by omega) k
  have yoff : y∉A := fun h => mem_compl.mp (fd (mem_of_mem_erase ym)) (mem_union_left _ h)
  have dy := outer y yoff yk
  have sz := congrArg Finset.card (alt y ym)
  rw [G.card_neighborFinset_eq_degree,dy,card_insert_of_notMem (fun h => za (mem_sdiff.mp h).1)] at sz
  have bal := card_sdiff_add_card_inter A (N G z)
  obtain ⟨i,ii⟩ := card_eq_one.mp (show (A∩N G z).card=1 by omega)
  have ⟨ia',iz⟩ := mem_inter.mp (show i∈A∩N G z from ii.symm ▸ mem_singleton_self i)
  have il : i∈insert j P := by
    by_contra off
    exact Finset.disjoint_left.mp (mem_filter.mp zm).2 iz (mem_sdiff.mpr ⟨ia',off⟩)
  have ij : i=j := (mem_insert.mp il).resolve_right (by
    intro ip
    obtain ⟨b,bp,ne⟩ := Finset.exists_mem_ne (s:=P) (by omega) i
    have bz : b∈N G z := symN G (show z∈N G b from ((twins i ip).trans (twins b bp).symm) ▸ symN G iz)
    exact ne (mem_singleton.mp (ii ▸ (mem_inter.mpr ⟨inc bp,bz⟩ : b∈A∩N G z))))
  subst i
  have common : N G z∩A={j} := (inter_comm _ _).trans ii
  have erase : A\N G z=A.erase j := by
    ext h
    simp only [mem_sdiff,mem_erase]
    constructor
    · rintro ⟨ha,hz⟩; exact ⟨fun e => hz (e ▸ iz),ha⟩
    · rintro ⟨ne,ha⟩; exact ⟨ha,fun hz => ne (mem_singleton.mp (ii ▸ (mem_inter.mpr ⟨ha,hz⟩ : h∈A∩N G z)))⟩
  have alt' (f) (fm : f∈F.erase x) : N G f=insert z (A.erase j) := (alt f fm).trans (by rw [erase])
  have pair : 2≤(univ.filter fun v => N G v=insert z (A.erase j)).card :=
    enough.trans (card_le_card (fun f fm => mem_filter.mpr ⟨mem_univ _,alt' f fm⟩))
  have ze : z=k := by
    by_contra ze
    have dz := outer z za ze
    exact bad (DoubleContact85.full_double_exchange_cut_85 G sat order mass x j k z dx
      (by rcases degrees with h|h <;> omega) (by rcases degrees with h|h <;> omega)
      (by rcases degrees with h|h <;> omega) (by rcases degrees with h|h <;> omega) dz jx kx
      ((G.mem_neighborFinset _ _).mp iz).symm weight outer common pair)
  subst z
  have qmem := zm
  have zc := one
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun _ ha hz => mem_compl.mp (mem_filter.mp hz).1 ha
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
  have oneHit : (mask G A k).card=1 := by change (N G k∩A).card=1; rw [common,card_singleton]
  have inD := volume_union G A Z az
  rw [independent_zero G A ia,independent_zero G Z iz,show (∑ z∈Z,(mask G A z).card)=1 by rw [zEq,sum_singleton,oneHit]] at inD
  change (∑ i∈D,(mask G D i).card)=_ at inD
  have base := transfer G A Z az ia iz
  change lossOn G univ (fun i => decide (i∈D))+_= _ at base
  rw [show (∑ z∈Z,G.degree z)=G.degree k by rw [zEq,sum_singleton],
    show (∑ z∈Z,(mask G A z).card)=1 by rw [zEq,sum_singleton,oneHit],mass,weight] at base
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
  have rows (k) (qm : k∈Q) : (mask G R k).card=5 := by
    have out : N G k⊆Dᶜ := by
      intro j jm
      exact mem_compl.mpr fun m => (mem_union.mp m).elim
        (fun ja => ia k (qa qm) j ja ((G.mem_neighborFinset _ _).mp jm))
        (fun jz => Finset.disjoint_left.mp (mem_filter.mp jz).2 (symN G jm) qm)
    have exact : mask G F k=F := inter_eq_right.mpr (fun f fm => symN G ((mem_filter.mp fm).2 qm))
    have z := mask_add G k R F fr.symm
    rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,exact,fc,show mask G Dᶜ k=N G k from inter_eq_left.mpr out,
      G.card_neighborFinset_eq_degree,clean k qm] at z
    omega
  have hit (r) (rm : r∈R) : ∃ k∈Q,r∈N G k := by
    by_contra! no
    have rd := mem_compl.mp (rsub rm)
    have rz : r∈Z := mem_filter.mpr ⟨mem_compl.mpr (fun m => rd (mem_union_left _ m)),
      Finset.disjoint_left.mpr fun k qr qm => no k qm (symN G qr)⟩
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
  obtain ⟨U,B,join,sep,uc,bc,iu,ib,which⟩ := twenty_edge_split G sat.prop R Q rc vol rows hit localCut
  have pRows (i) (im : i∈P) : (mask G R i).card=4 := by
    have ij : i≠j := fun e => jp (e ▸ im)
    have ik : i∉N G k := fun m => ij (mem_singleton.mp (ii ▸ (mem_inter.mpr ⟨inc im,m⟩ : i∈A∩N G k)))
    have outside : N G i⊆Dᶜ := by
      intro h hm
      exact mem_compl.mpr fun hd => (mem_union.mp hd).elim
        (fun ha => ia i (inc im) h ha ((G.mem_neighborFinset _ _).mp hm))
        (fun hz => ik (symN G (show k∈N G i from mem_singleton.mp (zEq ▸ hz) ▸ hm)))
    have allF : mask G F i=F := inter_eq_right.mpr (by
      intro f fm
      by_cases eq : f=x
      · exact eq ▸ symN G (inc im)
      · exact symN G (show i∈N G f from (alt' f (mem_erase.mpr ⟨eq,fm⟩)).symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨ij,inc im⟩)))
    have m := mask_add G i R F fr.symm
    rw [sdiff_union_of_subset fd,allF,fc,show mask G Dᶜ i=N G i from inter_eq_left.mpr outside,
      G.card_neighborFinset_eq_degree,dP i im] at m
    omega
  have qp : Disjoint Q P := Finset.disjoint_left.mpr fun i iq ip => (mem_sdiff.mp iq).2 (mem_insert_of_mem ip)
  have unionA : Q∪P⊆A := union_subset qa inc
  have aligned (i) (im : i∈Q∪P) : mask G R i⊆U ∨ mask G R i⊆B := by
    rcases mem_union.mp im with iq|ip
    · exact (which i iq).imp Eq.subset Eq.subset
    · exact aligned_four G R U B (mask G R i) join sep uc bc iu ib vol inter_subset_right
        (fun h hm v vm => neighbor_independent G sat.prop i h v (mem_inter.mp hm).1 (mem_inter.mp vm).1) (pRows i ip) localCut
  apply bad (aligned_rows_cut G mass (Q∪P) R U B (dis _ _ (unionA.trans subset_union_left) rsub)
    (fun i im h hm => ia _ (unionA im) _ (unionA hm)) vol join sep iu ib aligned ?_)
  rw [sum_union qp,sum_congr rfl rows,sum_congr rfl pRows,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,qc,pc]
  decide

#print axioms one_candidate_pair_cut_85


/-- Five full columns at a singleton root have at most two exterior candidates
when an exterior vertex accounts for the balance between the root weight and 66.
The boundary case of root weight 61 is included. -/
theorem five_column_window_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (x k : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (Q : Finset V) (qa : Q⊆G.neighborFinset x) (qc : Q.card=5) (full : ∀ v∈Q,G.degree v=8)
    (off : k∉G.neighborFinset x) (dk : 5≤G.degree k)
    (balance : (∑ v∈G.neighborFinset x,G.degree v)+G.degree k=66)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let Z := Aᶜ.filter fun v => Disjoint (G.neighborFinset v) Q
    let F := univ.filter fun v => Q⊆G.neighborFinset v
    let D := A∪Z
    let R := Dᶜ\F
    1≤Z.card ∧ Z.card≤2 ∧
      (Z.card=2 → F.card=4 ∧ R.card=8 ∧ 4≤(G.induce (D : Set V)).edgeFinset.card ∧
        13≤(G.induce (R : Set V)).edgeFinset.card) := by
  classical
  intro A Z F D R
  let P := A\Q
  let K := P∪Z
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have pc : P.card=8-Q.card := (card_sdiff_of_subset qa).trans (by rw [ac])
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have bound (I) (ind : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet (↑I : Set V) from fun _ m _ n _ => ind _ m _ n).card_le_indepNum.trans alpha
  have pc3 : P.card=3 := by omega
  obtain ⟨pos,many,fd,covers⟩ := full_columns G sat order mass cap x dx unique Q qa (by omega) full bad
  change 1≤Z.card at pos
  change Z.card+2≤F.card at many
  change F⊆Dᶜ at fd
  change ∀ v∈F,N G v⊆D at covers
  have za {z} (zm : z∈Z) := mem_compl.mp (mem_filter.mp zm).1
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun _ m n => za n m
  have dc : D.card=8+Z.card := (card_union_of_disjoint az).trans (by rw [ac])
  have rc := card_sdiff_add_card_eq_card fd
  change R.card+F.card=Dᶜ.card at rc; rw [card_compl,order,dc] at rc
  have pk : Disjoint P Z := az.mono_left sdiff_subset
  have kc : K.card=P.card+Z.card := card_union_of_disjoint pk
  have qk : Disjoint Q K := Finset.disjoint_left.mpr fun i im ik =>
    (mem_union.mp ik).elim (fun ip => (mem_sdiff.mp ip).2 im) (fun iz => za iz (qa im))
  have cover : Q∪K=D := by rw [show K=P∪Z from rfl,←union_assoc,show Q∪P=A from union_sdiff_of_subset qa]
  have crossFree (k) (km : k∈K) (q) (qm : q∈Q) : ¬G.Adj k q := by
    rcases mem_union.mp km with kp|kz
    · exact ia k (mem_sdiff.mp kp).1 q (qa qm)
    · exact fun h => Finset.disjoint_left.mp (mem_filter.mp kz).2 ((G.mem_neighborFinset _ _).mpr h) qm
  have iq : Independent G Q := fun i im j jm => ia i (qa im) j (qa jm)
  have row0 (k) (km : k∈K) : (mask G Q k).card=0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun j jm => crossFree k km j (mem_inter.mp jm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))
  have dlim (k) (km : k∈K) : (mask G K k).card≤P.card := by
    let T := mask G K k
    have ind : Independent G (Q∪T) := by
      intro a am b bm
      rcases mem_union.mp am with aq|aa <;> rcases mem_union.mp bm with bq|bb
      · exact iq a aq b bq
      · exact fun e => crossFree b (mem_inter.mp bb).2 a aq e.symm
      · exact crossFree a (mem_inter.mp aa).2 b bq
      · exact neighbor_independent G sat.prop k a b (mem_inter.mp aa).1 (mem_inter.mp bb).1
    have h := bound _ ind
    rw [card_union_of_disjoint (qk.mono_right (show T⊆K from inter_subset_right))] at h
    change (mask G K k).card≤P.card; change Q.card+(mask G K k).card≤8 at h; omega
  have vol := volume_union G Q K qk
  rw [cover,independent_zero G Q iq,sum_eq_zero row0] at vol
  have maxVol := sum_le_sum dlim
  rw [sum_const,Nat.nsmul_eq_mul,kc] at maxVol
  let n (H : Finset V) := ∑ v∈H,(mask G H v).card
  let w (H : Finset V) := ∑ v∈H,G.degree v
  let cross := ∑ v∈D,(mask G Dᶜ v).card
  have lim : n D≤(P.card+Z.card)*P.card := by dsimp only [n]; omega
  have split (v) : (mask G D v).card+(mask G Dᶜ v).card=G.degree v := by
    rw [←mask_add G v D Dᶜ disjoint_compl_right,union_compl]; simp [mask]
  have weights := sum_congr (s₁:=D) rfl (fun v _ => split v)
  rw [sum_add_distrib] at weights
  change n D+cross=w D at weights
  have extW := sum_congr (s₁:=Dᶜ) rfl (fun v _ => split v)
  rw [sum_add_distrib,internal_sum G Dᶜ D] at extW
  change cross+n Dᶜ=w Dᶜ at extW
  have total := sum_add_sum_compl D (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges,mass] at total
  change w D+w Dᶜ=2*85 at total
  have loss := loss_by_sides G D
  have badD : 34<lossOn G univ (fun v => decide (v∈D)) := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
  change _=n D+n Dᶜ at loss
  have cb : cross≤67 := by omega
  have deficit := sum_le_sum_of_subset_of_nonneg (f:=fun v => 8-G.degree v) (subset_univ D) (fun _ _ _ => Nat.zero_le _)
  rw [totalDeficit G order mass cap] at deficit
  have wt := sum_congr (s₁:=D) rfl (fun v _ => Nat.sub_add_cancel (cap v))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,dc] at wt
  change _+w D=(8+Z.card)*8 at wt
  have wz := sum_le_sum (s:=Z) (fun i _ => cap i)
  rw [sum_const,Nat.nsmul_eq_mul] at wz
  have weightD : w D=w A+w Z := sum_union az
  change w Z≤Z.card*8 at wz; have weight : w A≤61 := by change (∑ v∈G.neighborFinset x,G.degree v)≤61; omega
  have zeroF (v) (vf : v∈F) : (mask G Dᶜ v).card=0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun j jm => mem_compl.mp (mem_inter.mp jm).2 (covers v vf (mem_inter.mp jm).1))
  have if' : Independent G F := fun v vf j jf e => mem_compl.mp (fd jf) (covers v vf ((G.mem_neighborFinset _ _).mpr e))
  have peel := volume_peel G R F (show Disjoint R F from sdiff_disjoint)
  rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,independent_zero G F if',sum_eq_zero zeroF] at peel
  have residual : n Dᶜ=n R := by dsimp only [n]; omega
  have m := mantel_small G sat.prop R
  change (R.card≤6 → n R≤18) ∧ (R.card≤7 → n R≤24) at m
  rw [pc3] at lim
  have ds := card_le_univ D
  rw [order,dc] at ds
  have ztop : Z.card≤3 := by omega
  have boundR (v) (_ : v∈R) : (mask G R v).card+F.card≤8 := by
    let H := mask G R v
    have hr : H⊆R := inter_subset_right
    have ih : Independent G H := fun i im j jm => neighbor_independent G sat.prop v i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    have ib := ind_union G H F ih if' (fun i im f fm e => mem_compl.mp (mem_sdiff.mp (hr im)).1 (covers f fm ((G.mem_neighborFinset _ _).mpr e.symm)))
    have h := bound _ ib
    rwa [card_union_of_disjoint ((show Disjoint R F from sdiff_disjoint).mono_left hr)] at h
  have zz : Z.card≤2 := by
    by_contra! big
    have zc : Z.card=3 := by omega
    have mR := m.1 (by omega)
    have zWeight : w Z=24 := by omega
    have aw : w A=61 := by omega
    change (∑ i∈A,G.degree i)+G.degree k=66 at balance
    have dk5 : G.degree k=5 := by dsimp only [w] at aw; omega
    have volume : n R=18 := by omega
    have base : lossOn G univ (fun i => decide (i∈D))=36 := by omega
    have highZ (v) (vm : v∈Z) : G.degree v=8 := by
      have s := sum_le_sum (s:=Z.erase v) (fun i _ => cap i)
      rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem vm,zc] at s
      have b := sum_erase_add Z (fun i => G.degree i) vm
      change (∑ i∈Z,G.degree i)=24 at zWeight
      have := cap v; omega
    have kF : k∉F := by
      intro km
      have eq := eq_of_subset_of_card_le (mem_filter.mp km).2 (by rw [G.card_neighborFinset_eq_degree,dk5,qc])
      have e := no_proper_containment G sat (show N G k⊆N G x from (show G.neighborFinset k⊆G.neighborFinset x from eq.symm ▸ qa))
      have h := sameSize G e
      omega
    have kr : k∈R := mem_sdiff.mpr ⟨mem_compl.mpr (fun m => (mem_union.mp m).elim off (fun z => by have := highZ k z; omega)),kF⟩
    have upper (r) (rm : r∈R) : (mask G R r).card≤3 := by have := boundR r rm; omega
    have remainder := sum_le_sum (s:=R.erase k) (fun i im => upper i (mem_of_mem_erase im))
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem kr] at remainder
    have sum := sum_erase_add R (fun i => (mask G R i).card) kr
    change (∑ i∈R,(mask G R i).card)=18 at volume
    have dkR : 3≤(mask G R k).card := by omega
    have ext : (mask G R k).card≤(mask G Dᶜ k).card := card_le_card (show mask G R k⊆mask G Dᶜ k from fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩)
    have part := split k
    have minCut := minimum_loss G bad (D∪{k})
    have single : Independent G {k} := fun i im j jm => by rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
    have move := shift_into G D {k} (Finset.disjoint_singleton_right.mpr (mem_compl.mp (mem_sdiff.mp kr).1)) single
    rw [sum_singleton,sum_singleton] at move
    omega
  refine ⟨pos,zz,?_⟩
  intro two
  have dense : 26≤n R := by omega
  have eight : R.card=8 := by by_contra no; have := m.2 (by omega); omega
  have er := FiveHighParts.induced_volume G R
  have ed := FiveHighParts.induced_volume G D
  change n R=2*_ at er
  change n D=2*_ at ed
  exact ⟨by omega,eight,by omega,by omega⟩

#print axioms five_column_window_85
/-- For a repeated pair of degree-seven rows, a full singleton meeting exactly
three deficient vertices already gives the seventeen-edge bound. -/
theorem triple_contact_pair_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (x j k a : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (pc : P.card=2) (ap : a∈P) (da : G.degree a=7)
    (twins : ∀ v∈P,G.neighborFinset v=G.neighborFinset a)
    (degrees : (G.degree j=5 ∧ G.degree k=7) ∨ (G.degree j=7 ∧ G.degree k=5))
    (jp : j∉P) (inc : P⊆G.neighborFinset x) (jx : j∈G.neighborFinset x) (kx : k∉G.neighborFinset x)
    (full : ∀ v,v≠j → v≠k → v∉P → G.degree v=8)
    : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  change ∀ i∈P,N G i=N G a at twins
  let A := N G x
  let Q := A\insert j P
  let Z := Aᶜ.filter fun r => Disjoint (N G r) Q
  let F := univ.filter fun f => Q⊆N G f
  let D := A∪Z
  let R := Dᶜ\F
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have ia : Independent G A := fun i im h hm => neighbor_independent G sat.prop x i h im hm
  have low : insert j P⊆A := insert_subset jx inc
  have qa : Q⊆A := sdiff_subset
  have qc : Q.card=5 := by rw [show Q.card=_ from card_sdiff_of_subset low,ac,card_insert_of_notMem jp,pc]
  have clean (i) (im : i∈Q) : G.degree i=8 := by
    have m := (mem_sdiff.mp im).2
    exact full i (fun e => m (e ▸ mem_insert_self _ _)) (fun e => kx (e ▸ qa im)) (fun ip => m (mem_insert_of_mem ip))
  have outer (i) (im : i∉A) (ne : i≠k) := full i (fun e => im (e ▸ jx)) ne (fun ip => im (inc ip))
  have dP (i) (im : i∈P) := (sameSize G (twins i im)).trans da
  have weight : (∑ i∈A,G.degree i)+G.degree k=66 := by
    rw [←sdiff_union_of_subset low,sum_union (show Disjoint Q (insert j P) from sdiff_disjoint),
      sum_congr rfl clean,sum_const,Nat.nsmul_eq_mul,qc,sum_insert jp,sum_congr rfl dP,sum_const,Nat.nsmul_eq_mul,pc]
    rcases degrees with h|h <;> omega
  obtain ⟨_,_,fd,fside⟩ := full_columns G sat order mass cap x dx unique Q qa (by omega) clean bad
  change F⊆Dᶜ at fd
  change ∀ f∈F,N G f⊆D at fside
  have xf : x∈F := mem_filter.mpr ⟨mem_univ _,qa⟩
  obtain ⟨pos,top,shape⟩ := five_column_window_85 G sat order mass cap x k dx unique Q qa qc clean kx
    (by rcases degrees with h|h <;> omega) weight bad
  change 1≤Z.card at pos
  change Z.card≤2 at top
  have zc : Z.card=2 := by
    by_contra e
    exact bad (one_candidate_pair_cut_85 G sat order mass cap x j k a dx unique P pc da twins degrees jp inc jx kx full (show Z.card=1 by omega))
  obtain ⟨fc,rc,ed,_⟩ := shape zc
  change F.card=4 at fc
  change R.card=8 at rc
  change 4≤(G.induce (D : Set V)).edgeFinset.card at ed
  let I := insert j P
  let J := F.erase x
  let K := I∪Z
  let vol (H : Finset V) := ∑ v∈H,(mask G H v).card
  have dense : 8≤∑ r∈D,(mask G D r).card := by
    have eq := FiveHighParts.induced_volume G D
    change (∑ r∈D,(mask G D r).card)=2*(G.induce (D : Set V)).edgeFinset.card at eq
    omega
  have ic : I.card=3 := by rw [show I=insert j P from rfl,card_insert_of_notMem jp,pc]
  have ah : Q∪I=A := sdiff_union_of_subset low
  have qi : Disjoint Q I := sdiff_disjoint
  have iq : Independent G Q := fun i im j jm => ia i (qa im) j (qa jm)
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun z za zm => mem_compl.mp (mem_filter.mp zm).1 za
  have qz := az.mono_left qa
  have qk : Disjoint Q K := disjoint_union_right.mpr ⟨qi,qz⟩
  have dcover : Q∪K=D := by rw [show K=I∪Z from rfl,←union_assoc,ah]
  have fr : Disjoint F R := sdiff_disjoint.symm
  have rsub : R⊆Dᶜ := sdiff_subset
  have anti (r) (rm : r∈R) (f) (fm : f∈F) : ¬G.Adj r f := fun e =>
    mem_compl.mp (rsub rm) (fside f fm ((G.mem_neighborFinset _ _).mpr e.symm))
  have if' : Independent G F := fun f fm v vm e => mem_compl.mp (fd vm) (fside f fm ((G.mem_neighborFinset _ _).mpr e))
  have atMost (r : V) : (mask G R r).card≤4 := by
    let S := mask G R r
    have sr : S⊆R := inter_subset_right
    have is' : Independent G S := fun i im j jm => neighbor_independent G sat.prop r i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    have ib := ind_union G S F is' if' (fun i im f fm => anti i (sr im) f fm)
    have h : G.IsIndepSet (↑(S∪F) : Set V) := fun _ m _ n _ => ib _ m _ n
    have bound := h.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    rw [card_union_of_disjoint (fr.symm.mono_left sr),fc] at bound
    exact Nat.le_of_add_le_add_right (show S.card+4≤4+4 by omega)

  have dc : D.card=10 := by rw [show D=A∪Z from rfl,card_union_of_disjoint az,ac,zc]
  have jc : J.card=3 := by rw [show J=F.erase x from rfl,card_erase_of_mem xf,fc]
  obtain ⟨f₀,fm,fn⟩ := Finset.exists_mem_ne (s:=J) (by omega) k
  have outF (f) (ff : f∈F) : f∉A := fun fa => mem_compl.mp (fd ff) (mem_union_left _ fa)
  let Y := N G f₀
  have yf := mem_of_mem_erase fm
  have yd : Y⊆D := fside f₀ yf
  have yc : Y.card=8 := (G.card_neighborFinset_eq_degree _).trans (outer _ (outF _ yf) fn)
  have iy : Independent G Y := fun i im j jm => neighbor_independent G sat.prop f₀ i j im jm
  have yq : Q⊆Y := (mem_filter.mp yf).2
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have twin (f) (fj : f∈J) (df : G.degree f=8) : N G f=Y :=
    Contact85.ten_set_two_rows G alpha D A (N G f) Y dc dense subset_union_left
      (fside f (mem_of_mem_erase fj)) yd ac ((G.card_neighborFinset_eq_degree f).trans df) yc
      ia (fun i im j jm => neighbor_independent G sat.prop f i j im jm) iy
      (fun h => ne_of_mem_erase fj (unique f h)) (fun h => ne_of_mem_erase fm (unique f₀ h))
  have zIncl : Z⊆Y := by
    intro w wm
    by_contra wn
    have ex := not_subset.mp (show ¬Y⊆A from fun h => ne_of_mem_erase fm (unique f₀ (no_proper_containment G sat h)))
    obtain ⟨z,zy,za⟩ := ex
    have zm := (mem_union.mp (yd zy)).resolve_left za
    have ez : Y\A={z} := by
      have sub : Y\A⊆Z.erase w := fun i im => mem_erase.mpr ⟨fun e => wn (e ▸ (mem_sdiff.mp im).1),
        (mem_union.mp (yd (mem_sdiff.mp im).1)).resolve_left (mem_sdiff.mp im).2⟩
      have sz := card_le_card sub
      rw [card_erase_of_mem wm,zc] at sz
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨zy,za⟩ : z∈Y\A)) (by rw [card_singleton]; omega)).symm
    have share := card_sdiff_add_card_inter Y A
    have diff := card_sdiff_add_card_inter A Y
    rw [inter_comm Y A,ez,card_singleton,yc] at share
    obtain ⟨i,ei⟩ := card_eq_one.mp (show (A\Y).card=1 by omega)
    have ⟨im,iy'⟩ := mem_sdiff.mp (show i∈A\Y from ei.symm ▸ mem_singleton_self i)
    have ii : i∈I := by by_contra off; exact iy' (yq (mem_sdiff.mpr ⟨im,off⟩))
    have ij : i=j := (mem_insert.mp ii).resolve_right (by
      intro ip
      obtain ⟨b,bp,ne⟩ := Finset.exists_mem_ne (s:=P) (by omega) i
      have bn : b∉Y := fun by' => iy' (symN G (show f₀∈N G i from ((twins b bp).trans (twins i ip).symm) ▸ symN G by'))
      exact ne (mem_singleton.mp (ei ▸ (mem_sdiff.mpr ⟨inc bp,bn⟩ : b∈A\Y))))
    subst i
    have keep (i) (im : i∈A.erase j) : i∈Y := by
      by_contra no
      exact ne_of_mem_erase im (mem_singleton.mp (ei ▸ (mem_sdiff.mpr ⟨mem_of_mem_erase im,no⟩ : i∈A\Y)))
    have row : Y=insert z (A.erase j) := by
      apply Subset.antisymm
      · intro i iz; by_cases m : i∈A
        · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => iy' (e ▸ iz),m⟩)
        · exact mem_insert.mpr (.inl (mem_singleton.mp (ez ▸ (mem_sdiff.mpr ⟨iz,m⟩ : i∈Y\A))))
      · exact insert_subset zy keep
    have commonSub : N G z∩A⊆{j} := by
      intro i m
      by_contra no
      exact iy z zy i (keep i (mem_erase.mpr ⟨fun eq => no (mem_singleton.mpr eq),(mem_inter.mp m).2⟩)) ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have jz : G.Adj j z := by
      by_contra no
      have ind := insert_independent_vertex G A ia z (fun i ia e => no (mem_singleton.mp (commonSub (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ia⟩)) ▸ e.symm))
      have b := (show G.IsIndepSet (↑(insert z A) : Set V) from fun _ m _ n _ => ind _ m _ n).card_le_indepNum.trans alpha
      rw [card_insert_of_notMem za,ac] at b; omega
    have common := Subset.antisymm commonSub (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr jz.symm,jx⟩))
    have count : 2≤(J.erase k).card := by
      by_cases m : k∈J
      · rw [card_erase_of_mem m,jc]
      · rw [erase_eq_of_notMem m,jc]; decide
    have copies : 2≤(univ.filter fun f => N G f=insert z (A.erase j)).card := count.trans (card_le_card (by
      intro f mf
      have fj := mem_of_mem_erase mf
      exact mem_filter.mpr ⟨mem_univ _,(twin f fj (outer f (outF f (mem_of_mem_erase fj)) (ne_of_mem_erase mf))).trans row⟩))
    have zk : z=k := by
      by_contra nz
      exact bad (DoubleContact85.full_double_exchange_cut_85 G sat order mass x j k z dx
        (by rcases degrees with h|h <;> omega) (by rcases degrees with h|h <;> omega)
        (by rcases degrees with h|h <;> omega) (by rcases degrees with h|h <;> omega)
        (outer z za nz) jx kx jz weight outer common copies)
    have km : k∈Z := zk ▸ zm
    have highF (f) (h : f∈J) := outer f (outF f (mem_of_mem_erase h)) (fun e => mem_compl.mp (fd (mem_of_mem_erase h)) (mem_union_right _ (e ▸ km)))
    have dw := outer w (mem_compl.mp (mem_filter.mp wm).1) (fun e => wn ((e.trans zk.symm) ▸ zy))
    have zF : mask G F w=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro f m
      obtain ⟨zf,hf⟩ := mem_inter.mp m
      by_cases e : f=x
      · exact mem_compl.mp (mem_filter.mp wm).1 (show w∈N G x from e ▸ symN G zf)
      · exact wn (twin f (mem_erase.mpr ⟨e,hf⟩) (highF f (mem_erase.mpr ⟨e,hf⟩)) ▸ symN G zf))
    have zQ : mask G Q w=∅ := Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp wm).2
    have sub : mask G K w⊆K := inter_subset_right
    have ii' : Independent G (mask G K w) := fun i im j jm => neighbor_independent G sat.prop w i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    have ind := ind_union G Q (mask G K w) iq ii' (by
      intro q qm i im e
      rcases mem_union.mp (sub im) with h|h
      · exact ia q (qa qm) i (low h) e
      · exact Finset.disjoint_left.mp (mem_filter.mp h).2 ((G.mem_neighborFinset _ _).mpr e.symm) qm)
    have bound := (show G.IsIndepSet (↑(Q∪mask G K w) : Set V) from fun _ am _ bm _ => ind _ am _ bm).card_le_indepNum.trans alpha
    rw [card_union_of_disjoint (qk.mono_right sub),qc] at bound
    have first := mask_add G w Q K qk
    rw [dcover,zQ,card_empty] at first
    have second := mask_add G w R F fr.symm
    rw [sdiff_union_of_subset fd,zF,card_empty] at second
    have total := mask_add G w D Dᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ w).card=G.degree w by simp [mask],dw] at total
    have last := atMost w
    omega
  let W := Q∪Z
  have wc : W.card=7 := by rw [show W=Q∪Z from rfl,card_union_of_disjoint qz,qc,zc]
  have wy : W⊆Y := union_subset yq zIncl
  have one : (Y\W).card=1 := by rw [card_sdiff_of_subset wy,yc,wc]
  obtain ⟨l,hl⟩ := card_eq_one.mp one
  have lm : l∈Y\W := hl.symm ▸ mem_singleton_self l
  have ly := (mem_sdiff.mp lm).1
  have li : l∈I := by
    have la := (mem_union.mp (yd ly)).resolve_right (fun h => (mem_sdiff.mp lm).2 (mem_union_right _ h))
    exact (mem_union.mp (show l∈Q∪I from ah.symm ▸ la)).resolve_left (fun h => (mem_sdiff.mp lm).2 (mem_union_left _ h))
  have yEq : Y=(insert l Q)∪Z := by
    calc
      Y=(Y\W)∪W := (sdiff_union_of_subset wy).symm
      _=(insert l Q)∪Z := by rw [hl]; simp [W]
  have iz' : Independent G Z := fun i im j jm => iy i (zIncl im) j (zIncl jm)
  have lj : l=j := (mem_insert.mp li).resolve_right (by
    intro lp
    obtain ⟨b,bp,bl⟩ := Finset.exists_mem_ne (s:=P) (by omega) l
    have by' : b∈Y := symN G (show f₀∈N G b from ((twins l lp).trans (twins b bp).symm) ▸ symN G ly)
    have bq : b∉Q := fun m => (mem_sdiff.mp m).2 (mem_insert_of_mem bp)
    exact bl ((mem_insert.mp ((mem_union.mp (yEq ▸ by')).resolve_right (fun m => mem_compl.mp (mem_filter.mp m).1 (inc bp)))).resolve_right bq))
  subst l
  have ic2 : (I.erase j).card=2 := by rw [card_erase_of_mem li,ic]
  have lim (z) (zm : z∈Z) : mask G D z⊆I.erase j := by
    intro i im
    obtain ⟨zi,id⟩ := mem_inter.mp im
    have notY (yi : i∈Y) := iy z (zIncl zm) i yi ((G.mem_neighborFinset _ _).mp zi)
    have ai := (mem_union.mp id).resolve_right (fun h => notY (zIncl h))
    exact mem_erase.mpr ⟨fun e => notY (e ▸ ly),(mem_union.mp (ah.symm ▸ ai)).resolve_left (fun h => notY (yq h))⟩
  have inA (z) (zm : z∈Z) : mask G A z=mask G D z :=
    Subset.antisymm (fun i m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_left _ (mem_inter.mp m).2⟩) (fun i m => mem_inter.mpr ⟨(mem_inter.mp m).1,low (mem_of_mem_erase (lim z zm m))⟩)
  have volD := volume_union G A Z az
  rw [independent_zero G A ia,independent_zero G Z iz'] at volD
  change vol D=_ at volD
  have nmax (z) (zm : z∈Z) : (mask G A z).card≤2 := by rw [inA z zm,←ic2]; exact card_le_card (lim z zm)
  have maxsum := sum_le_sum nmax
  rw [sum_const,Nat.nsmul_eq_mul,zc] at maxsum
  change 8≤vol D at dense
  have exactD : vol D=8 := by omega
  have sumEq : (∑ z∈Z,(mask G A z).card)=∑ _∈Z,2 := by rw [sum_const,Nat.nsmul_eq_mul,zc]; omega
  have exactRow (z) (zm : z∈Z) : mask G D z=I.erase j := by
    apply eq_of_subset_of_card_le (lim z zm)
    rw [←inA z zm,ic2,(sum_eq_sum_iff_of_le nmax).mp sumEq z zm]
  have eraseI : I.erase j=P := erase_insert jp
  have touchP (z) (zm : z∈Z) : mask G D z=P := (exactRow z zm).trans eraseI
  have allAlt (f) (fj : f∈J) : N G f=Y := by
    obtain ⟨z,zy,za⟩ := not_subset.mp (show ¬N G f⊆A from fun h => ne_of_mem_erase fj (unique f (no_proper_containment G sat h)))
    have zm := (mem_union.mp (fside f (mem_of_mem_erase fj) zy)).resolve_left za
    have sub : N G f⊆Y := by
      intro i im
      rcases mem_union.mp (fside f (mem_of_mem_erase fj) im) with ia'|iz
      · by_cases ip : i∈P
        · exact (neighbor_independent G sat.prop f z i zy im ((G.mem_neighborFinset _ _).mp (mem_inter.mp ((touchP z zm).symm ▸ ip)).1)).elim
        by_cases e : i=j
        · exact e ▸ ly
        · exact yq (mem_sdiff.mpr ⟨ia',fun m => (mem_insert.mp m).elim e ip⟩)
      · exact zIncl iz
    exact no_proper_containment G sat sub
  have rows (q) (qm : q∈Q) : (mask G R q).card=4 := by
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
  have rfc : R∪F=Dᶜ := sdiff_union_of_subset fd
  have rf : Disjoint R F := fr.symm
  have noF (s) (sm : s∈Dᶜ) : mask G F s=∅ := eq_empty_iff_forall_notMem.mpr fun f h =>
    mem_compl.mp sm (fside f (mem_inter.mp h).2 (symN G (mem_inter.mp h).1))
  have parts (s) (sm : s∈R) : (mask G R s).card+(mask G D s).card=G.degree s := by
    have a := mask_add G s R F rf
    rw [rfc,noF s (rsub sm),card_empty,add_zero] at a
    have b := mask_add G s Dᶜ D disjoint_compl_left
    rw [union_comm,union_compl,show (mask G univ s).card=G.degree s by simp [mask],a] at b
    exact b.symm
  have peel := volume_peel G R F rf
  have zero (H : Finset V) (hs : H⊆Dᶜ) (f) (fm : f∈F) : (mask G H f).card=0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun i m => mem_compl.mp (hs (mem_inter.mp m).2) (fside f fm (mem_inter.mp m).1))
  rw [rfc,sum_eq_zero (zero F fd),sum_eq_zero (zero Dᶜ Subset.rfl)] at peel
  have loss := loss_by_sides G D
  have base : lossOn G univ (fun i => decide (i∈D))=vol R+8 := by dsimp only [vol] at *; omega
  have minCut := minimum_loss G bad D
  have vr : 28≤vol R := by omega
  let S := mask G R a
  have ad : a∈D := mem_union_left _ (inc ap)
  have dins : mask G D a=Z := by
    apply Subset.antisymm
    · intro i im; exact (mem_union.mp (mem_inter.mp im).2).resolve_left (fun ia' => ia a (inc ap) i ia' ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1))
    · intro z zm; exact mem_inter.mpr ⟨symN G (mem_inter.mp ((touchP z zm).symm ▸ ap)).1,mem_union_right _ zm⟩
  have pf : mask G F a={x} := by
    apply Subset.antisymm
    · intro f m; by_contra no
      have fj : f∈J := mem_erase.mpr ⟨fun e => no (mem_singleton.mpr e),(mem_inter.mp m).2⟩
      have ay : a∈Y := allAlt f fj ▸ symN G (mem_inter.mp m).1
      rcases mem_union.mp (yEq ▸ ay) with h|h
      · exact (mem_insert.mp h).elim (fun e => jp (e ▸ ap)) (fun aq => (mem_sdiff.mp aq).2 (mem_insert_of_mem ap))
      · exact mem_compl.mp (mem_filter.mp h).1 (inc ap)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G (inc ap),xf⟩)
  have eq := mask_add G a R F rf
  rw [rfc,pf,card_singleton] at eq
  have count := mask_add G a D Dᶜ disjoint_compl_right
  rw [union_compl,show (mask G univ a).card=G.degree a by simp [mask],dins,zc,eq,da] at count
  have sc : S.card=4 := by change (mask G R a).card=4; omega
  have sr : S⊆R := inter_subset_right
  have ind : Independent G S := fun i im b bm => neighbor_independent G sat.prop a i b (mem_inter.mp im).1 (mem_inter.mp bm).1
  obtain ⟨v,vm⟩ := card_pos.mp (show 0<(R\S).card by rw [card_sdiff_of_subset sr,rc,sc]; decide)
  obtain ⟨q,qm,vq⟩ := hit v (mem_sdiff.mp vm).1
  have iqrow : Independent G (mask G R q) := fun i im b bm => neighbor_independent G sat.prop q i b (mem_inter.mp im).1 (mem_inter.mp bm).1
  have other := (complementary_four_sets G R S (mask G R q) rc sc (rows q qm) sr inter_subset_right ind iqrow vr (fun r _ => atMost r)).resolve_left
    (fun e => (mem_sdiff.mp vm).2 (e.symm ▸ (mem_inter.mpr ⟨vq,(mem_sdiff.mp vm).1⟩ : v∈mask G R q)))
  have io : Independent G (R\S) := other ▸ iqrow
  have half := volume_peel G (R\S) S sdiff_disjoint
  rw [sdiff_union_of_subset sr,independent_zero G S ind,independent_zero G _ io] at half
  change vol R+0=0+2*(∑ r∈S,(mask G R r).card) at half
  have inner : (mask G (D.erase a) a).card=2 := by
    rw [show mask G (D.erase a) a=mask G D a by
      ext i
      simp only [mask,mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => (G.loopless.irrefl a) (show G.Adj a a from e ▸ (G.mem_neighborFinset a i).mp h.1),h.2⟩⟩,dins,zc]
  have flip := star_switch G D R S rsub sr ind parts bad a ad inner (fun i im => symN G (mem_inter.mp im).1)
  have upper := sum_le_sum (s:=S) (fun i _ => cap i)
  rw [sum_const,Nat.nsmul_eq_mul,sc] at upper
  rw [base,da,sc] at flip
  omega

#print axioms triple_contact_pair_cut_85

/-- An equal pair in the degree profile 5,7,7,7 forces a full singleton adjacent
to all four deficient vertices in every obstruction. -/
theorem four_contacts_at_equal_pair_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (p a c : V) (dp : G.degree p=5) (da : G.degree a=7) (dc : G.degree c=7)
    (P : Finset V) (pc : P.card=2) (ap : a∈P) (cp : c∉P)
    (twin : ∀ v∈P,G.neighborFinset v=G.neighborFinset a)
    (full : ∀ v,v≠p → v≠c → v∉P → G.degree v=8)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    ∃ x,G.degree x=8 ∧ (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧
      insert p (insert c P)⊆G.neighborFinset x := by
  classical
  obtain ⟨x,dx,unique,inc,hit⟩ :=
    ThreeSevens85.triple_contact_at_equal_pair_85 G sat order mass cap types p a c dp da dc P pc ap cp twin full bad
  have pp : p∉P := by
    intro im; have d := (sameSize G (twin p im)).trans da; omega
  refine ⟨x,dx,unique,insert_subset ?_ (insert_subset ?_ inc)⟩
  · by_contra off
    exact bad (triple_contact_pair_cut_85 G sat order mass cap x c p a dx unique P pc ap da twin
      (Or.inr ⟨dc,dp⟩) cp inc (hit.resolve_left off) off (fun v vc vp => full v vp vc))
  · by_contra off
    exact bad (triple_contact_pair_cut_85 G sat order mass cap x p c a dx unique P pc ap da twin
      (Or.inl ⟨dp,dc⟩) pp inc (hit.resolve_right off) off full)

#print axioms four_contacts_at_equal_pair_85

/-- Any edge among the four deficient vertices closes the repeated-seven branch. -/
theorem adjacent_deficient_pair_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (p a c : V) (dp : G.degree p=5) (da : G.degree a=7) (dc : G.degree c=7)
    (P : Finset V) (pc : P.card=2) (ap : a∈P) (cp : c∉P)
    (twin : ∀ v∈P,G.neighborFinset v=G.neighborFinset a)
    (full : ∀ v,v≠p → v≠c → v∉P → G.degree v=8)
    (edge : ∃ i∈insert p (insert c P),∃ j∈insert p (insert c P),G.Adj i j) :
    ∃ f : V → Bool,lossOn G univ f≤34 := by
  classical
  by_contra bad
  obtain ⟨x,_,_,inside⟩ := four_contacts_at_equal_pair_85 G sat order mass cap types p a c dp da dc P pc ap cp twin full bad
  obtain ⟨i,im,j,jm,ij⟩ := edge
  exact neighbor_independent G sat.prop x i j (inside im) (inside jm) ij

#print axioms adjacent_deficient_pair_cut_85

end Erdos23AdjacentNine.PairTriple85
