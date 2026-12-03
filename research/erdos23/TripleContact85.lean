import FourContact85

/-! A full vertex with unique neighbourhood and exactly three deficient neighbours. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TripleContact85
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
open private full_columns aligned_four aligned_rows_cut from PairTriple85
open private switch_star from FourContact85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- One exterior candidate allows either a star switch or seven aligned rows in the residual graph. -/
theorem one_candidate_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (x k : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (I : Finset V) (ic : I.card=3) (low : I⊆G.neighborFinset x)
    (di : ∀ i∈I,5≤G.degree i ∧ G.degree i≤7)
    (sevens : ∀ i∈I,∀ j∈I,i≠j → G.degree i=7 ∨ G.degree j=7)
    (kx : k∉G.neighborFinset x) (dk : 5≤G.degree k ∧ G.degree k≤7)
    (clean : ∀ v∈G.neighborFinset x\I,G.degree v=8)
    (outer : ∀ v,v∉G.neighborFinset x → v≠k → G.degree v=8)
    (one : ((G.neighborFinset x)ᶜ.filter fun z =>
      Disjoint (G.neighborFinset z) (G.neighborFinset x\I)).card=1) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G x
  let Q := A\I
  let Z := Aᶜ.filter fun r => Disjoint (N G r) Q
  let F := univ.filter fun f => Q⊆N G f
  let D := A∪Z
  let R := Dᶜ\F
  change Z.card=1 at one
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have ia : Independent G A := fun i im h hm => neighbor_independent G sat.prop x i h im hm
  have qa : Q⊆A := sdiff_subset
  have qc : Q.card=5 := by rw [show Q.card=_ from card_sdiff_of_subset low,ac,ic]
  have weight : (∑ v∈A,G.degree v)+G.degree k=66 := by
    have km : k∈Aᶜ := mem_compl.mpr kx
    have T := sum_add_sum_compl A (fun i => G.degree i)
    rw [G.sum_degrees_eq_twice_card_edges,mass,←insert_erase km,sum_insert (notMem_erase _ _),
      sum_congr (s₁:=Aᶜ.erase k) rfl (fun i m => outer i (mem_compl.mp (mem_of_mem_erase m)) (ne_of_mem_erase m)),
      sum_const,Nat.nsmul_eq_mul,card_erase_of_mem km,card_compl,order,ac] at T
    omega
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
  obtain ⟨j,ii⟩ := card_eq_one.mp (show (A∩N G z).card=1 by omega)
  have ⟨ia',iz⟩ := mem_inter.mp (show j∈A∩N G z from ii.symm ▸ mem_singleton_self j)
  have il : j∈I := by
    by_contra off
    exact Finset.disjoint_left.mp (mem_filter.mp zm).2 iz (mem_sdiff.mpr ⟨ia',off⟩)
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
      (di j il).1 (di j il).2 dk.1 dk.2 dz ia' kx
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
  have indZ : Independent G Z := by rw [zEq]; intro i im j jm; rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
  have oneHit : (mask G A k).card=1 := by change (N G k∩A).card=1; rw [common,card_singleton]
  have inD := volume_union G A Z az
  rw [independent_zero G A ia,independent_zero G Z indZ,show (∑ z∈Z,(mask G A z).card)=1 by rw [zEq,sum_singleton,oneHit]] at inD
  change (∑ i∈D,(mask G D i).card)=_ at inD
  have base := transfer G A Z az ia indZ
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
  by_cases seven : G.degree j=7
  · let S := mask G R j
    have jd : j∈D := mem_union_left _ ia'
    have md : mask G D j={k} := by
      apply Subset.antisymm
      · intro h hm
        exact zEq ▸ (mem_union.mp (mem_inter.mp hm).2).resolve_left (fun ha =>
          ia j ia' h ha ((G.mem_neighborFinset _ _).mp (mem_inter.mp hm).1))
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G iz,mem_union_right _ qmem⟩)
    have mf : mask G F j={x} := by
      apply Subset.antisymm
      · intro h hm
        by_contra no
        have e := mem_erase.mpr ⟨fun eq => no (mem_singleton.mpr eq),(mem_inter.mp hm).2⟩
        have m := mem_insert.mp ((alt' h e) ▸ symN G (mem_inter.mp hm).1)
        exact m.elim (fun eq => kx (eq ▸ ia')) (fun m => ne_of_mem_erase m rfl)
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G ia',xf⟩)
    have a := mask_add G j R F fr.symm
    rw [sdiff_union_of_subset fd,mf,card_singleton] at a
    have b := mask_add G j D Dᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ j).card=G.degree j by simp [mask],seven,md,card_singleton,a] at b
    have sc : S.card=5 := by change (mask G R j).card=5; omega
    have sr : S⊆R := inter_subset_right
    have is' : Independent G S := fun i im h hm => neighbor_independent G sat.prop j i h (mem_inter.mp im).1 (mem_inter.mp hm).1
    have rows' : ∀ q∈insert j Q,(mask G R q).card=5 := fun q qm =>
      (mem_insert.mp qm).elim (fun eq => eq ▸ sc) (rows _)
    obtain ⟨U,B,join,sep,_,_,iu,ib,which⟩ := twenty_edge_split G sat.prop R (insert j Q) rc vol rows'
      (fun r rm => by obtain ⟨q,qm,rq⟩ := hit r rm; exact ⟨q,mem_insert_of_mem qm,rq⟩) localCut
    have half : (∑ v∈S,(mask G R v).card)=20 := by
      rcases which j (mem_insert_self _ _) with eq|eq
      · have h := volume_peel G B U sep.symm
        rw [union_comm B U,join,independent_zero G U iu,independent_zero G B ib,vol] at h
        change S=U at eq
        rw [eq]; omega
      · have h := volume_peel G U B sep
        rw [join,independent_zero G U iu,independent_zero G B ib,vol] at h
        change S=B at eq
        rw [eq]; omega
    have flip := switch_star G D R S rsub sr is' part bad j jd (fun i im => symN G (mem_inter.mp im).1)
    rw [half,sc,md,card_singleton,seven,sum_congr rfl (fun i im => fullR i (sr im)),sum_const,Nat.nsmul_eq_mul,sc] at flip
    omega
  let P := I.erase j
  have pc : P.card=2 := by rw [show P=I.erase j from rfl,card_erase_of_mem il,ic]
  have inc : P⊆A := (erase_subset _ _).trans low
  have dP (i) (im : i∈P) := (sevens j il i (mem_of_mem_erase im) (ne_of_mem_erase im).symm).resolve_left seven
  obtain ⟨U,B,join,sep,uc,bc,iu,ib,which⟩ := twenty_edge_split G sat.prop R Q rc vol rows hit localCut
  have pRows (i) (im : i∈P) : (mask G R i).card=4 := by
    have ij : i≠j := ne_of_mem_erase im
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
  have qp : Disjoint Q P := Finset.disjoint_left.mpr fun i iq ip => (mem_sdiff.mp iq).2 (mem_of_mem_erase ip)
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

#print axioms one_candidate_cut_85

/-- A unique full neighbourhood containing three deficient vertices, at least two of
degree seven, admits a cut of at least 68 edges when the unique exterior deficiency
has degree at least five. -/
theorem triple_contact_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (x k : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (I : Finset V) (ic : I.card=3) (low : I⊆G.neighborFinset x)
    (di : ∀ i∈I,5≤G.degree i ∧ G.degree i≤7)
    (sevens : ∀ i∈I,∀ j∈I,i≠j → G.degree i=7 ∨ G.degree j=7)
    (kx : k∉G.neighborFinset x) (dk : 5≤G.degree k ∧ G.degree k≤7)
    (clean : ∀ v∈G.neighborFinset x\I,G.degree v=8)
    (outer : ∀ v,v∉G.neighborFinset x → v≠k → G.degree v=8)
    : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G x
  let Q := A\I
  let Z := Aᶜ.filter fun r => Disjoint (N G r) Q
  let F := univ.filter fun f => Q⊆N G f
  let D := A∪Z
  let R := Dᶜ\F
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have ia : Independent G A := fun i im h hm => neighbor_independent G sat.prop x i h im hm
  have qa : Q⊆A := sdiff_subset
  have qc : Q.card=5 := by rw [show Q.card=_ from card_sdiff_of_subset low,ac,ic]
  have weight : (∑ v∈A,G.degree v)+G.degree k=66 := by
    have km : k∈Aᶜ := mem_compl.mpr kx
    have T := sum_add_sum_compl A (fun i => G.degree i)
    rw [G.sum_degrees_eq_twice_card_edges,mass,←insert_erase km,sum_insert (notMem_erase _ _),
      sum_congr (s₁:=Aᶜ.erase k) rfl (fun i m => outer i (mem_compl.mp (mem_of_mem_erase m)) (ne_of_mem_erase m)),
      sum_const,Nat.nsmul_eq_mul,card_erase_of_mem km,card_compl,order,ac] at T
    omega
  obtain ⟨_,_,fd,fside⟩ := full_columns G sat order mass cap x dx unique Q qa (by omega) clean bad
  change F⊆Dᶜ at fd
  change ∀ f∈F,N G f⊆D at fside
  have xf : x∈F := mem_filter.mpr ⟨mem_univ _,qa⟩
  obtain ⟨pos,top,shape⟩ := PairTriple85.five_column_window_85 G sat order mass cap x k dx unique Q qa qc clean kx
    dk.1 weight bad
  change 1≤Z.card at pos
  change Z.card≤2 at top
  have zc : Z.card=2 := by
    by_contra e
    exact bad (one_candidate_cut_85 G sat order mass cap x k dx unique I ic low di sevens kx dk clean outer (show Z.card=1 by omega))
  obtain ⟨fc,rc,ed,_⟩ := shape zc
  change F.card=4 at fc
  change R.card=8 at rc
  change 4≤(G.induce (D : Set V)).edgeFinset.card at ed
  let J := F.erase x
  let K := I∪Z
  let vol (H : Finset V) := ∑ v∈H,(mask G H v).card
  have dense : 8≤∑ r∈D,(mask G D r).card := by
    have eq := FiveHighParts.induced_volume G D
    change (∑ r∈D,(mask G D r).card)=2*(G.induce (D : Set V)).edgeFinset.card at eq
    omega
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
    obtain ⟨j,ei⟩ := card_eq_one.mp (show (A\Y).card=1 by omega)
    have ⟨im,iy'⟩ := mem_sdiff.mp (show j∈A\Y from ei.symm ▸ mem_singleton_self j)
    have ii : j∈I := by by_contra off; exact iy' (yq (mem_sdiff.mpr ⟨im,off⟩))
    have jx : j∈A := im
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
        (di j ii).1 (di j ii).2 dk.1 dk.2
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
  let j := l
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
  let P := I.erase j
  have inc : P⊆A := (erase_subset _ _).trans low
  have jp : j∉P := notMem_erase _ _
  have eraseI : I.erase j=P := rfl
  obtain ⟨u,um⟩ := card_pos.mp (show 0<P.card by change 0<(I.erase j).card; omega)
  obtain ⟨v,vm,vu⟩ := Finset.exists_mem_ne (s:=P) (by change 1<(I.erase j).card; omega) u
  obtain ⟨a,ap,da⟩ : ∃ a∈P,G.degree a=7 := by
    rcases sevens v (mem_of_mem_erase vm) u (mem_of_mem_erase um) vu with h|h
    · exact ⟨v,vm,h⟩
    · exact ⟨u,um,h⟩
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
        · exact yq (mem_sdiff.mpr ⟨ia',fun m => ip (mem_erase.mpr ⟨e,m⟩)⟩)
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
      · exact (mem_insert.mp h).elim (fun e => (ne_of_mem_erase (show a∈I.erase l from ap)) e) (fun aq => (mem_sdiff.mp aq).2 (mem_of_mem_erase ap))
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



#print axioms triple_contact_cut_85

open private clean_repeats from Deficit85

/-- In the degree-five frontier every full vertex of unique neighbourhood sees
one or two deficient vertices. A single contact forces an edge from the five
to another deficient vertex. -/
theorem one_or_two_contacts_at_five_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let I := (G.neighborFinset x).filter fun i => G.degree i<8
    1≤I.card ∧ I.card≤2 ∧ (I.card=1 → ∃ v,G.Adj p v ∧ G.degree v=7) := by
  classical
  intro I
  obtain ⟨only,zero,three⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap types p dp bad
  let S := univ.filter fun i => G.degree i=7
  let L := insert p S
  let A := N G x
  change S.card=3 at three
  have ps : p∉S := fun m => by have d := (mem_filter.mp m).2; change G.degree p=7 at d; omega
  have lc : L.card=4 := by rw [show L=insert p S from rfl,card_insert_of_notMem ps,three]
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1
  have deg (v) (dv : G.degree v<8) : v=p ∨ G.degree v=7 := by
    have no6 : G.degree v≠6 := fun h => notMem_empty v (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨mem_univ v,h⟩ : v∈univ.filter fun i => G.degree i=6))
    by_cases five : G.degree v=5
    · exact .inl (only v five)
    · have d := floor v; exact .inr (by omega)
  have belongs (v) : G.degree v<8 ↔ v∈L := by
    constructor
    · intro h
      exact (deg v h).elim (fun e => mem_insert.mpr (.inl e)) (fun e => mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e⟩))
    · intro h
      rcases mem_insert.mp h with rfl|m
      · omega
      have d := (mem_filter.mp m).2; change G.degree v=7 at d; omega
  have low : I⊆A := filter_subset _ _
  have sub : I⊆L := fun i im => (belongs i).mp (mem_filter.mp im).2
  have clean (v) (vm : v∈A\I) : G.degree v=8 := by
    have hi := cap v
    by_contra no
    exact (mem_sdiff.mp vm).2 (mem_filter.mpr ⟨(mem_sdiff.mp vm).1,by omega⟩)
  have positive : I.Nonempty := by
    by_contra no
    exact clean_repeats G sat.prop order cap (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le x dx
      (fun v vm => clean v (mem_sdiff.mpr ⟨vm,fun m => no ⟨v,m⟩⟩)) (mem_filter.mpr ⟨mem_univ _,unique⟩)
  have leFour := card_le_card sub
  have notFour : I.card≠4 := by
    intro four
    have all := eq_of_subset_of_card_le sub (by omega)
    apply bad (FourContact85.four_deficient_neighbors_cut_85 G sat order mass cap x dx unique ?_ four)
    intro v vm
    have d := cap v
    by_contra h
    exact vm (low (all.symm ▸ (belongs v).mp (by omega)))
  have notThree : I.card≠3 := by
    intro ic
    obtain ⟨k,one⟩ := card_eq_one.mp (show (L\I).card=1 by rw [card_sdiff_of_subset sub,lc,ic])
    have km : k∈L\I := one.symm ▸ mem_singleton_self k
    have dk := (belongs k).mpr (mem_sdiff.mp km).1
    have kx : k∉A := fun m => (mem_sdiff.mp km).2 (mem_filter.mpr ⟨m,dk⟩)
    apply bad (triple_contact_cut_85 G sat order mass cap x k dx unique I ic low
      (fun i im => ⟨floor i,Nat.le_of_lt_succ (mem_filter.mp im).2⟩) ?_ kx ⟨floor k,Nat.le_of_lt_succ dk⟩ clean ?_)
    · intro i im j jm ne
      rcases deg i (mem_filter.mp im).2 with e|d
      · exact .inr ((deg j (mem_filter.mp jm).2).resolve_left (fun f => ne (e.trans f.symm)))
      · exact .inl d
    · intro v vm ne
      have d := cap v
      by_contra h
      exact ne (mem_singleton.mp (one ▸ (mem_sdiff.mpr ⟨(belongs v).mp (by omega),fun m => vm (low m)⟩ : v∈L\I)))
  refine ⟨card_pos.mpr positive,by omega,?_⟩
  intro single
  obtain ⟨i,eq⟩ := card_eq_one.mp single
  have im : i∈I := eq.symm ▸ mem_singleton_self i
  have other (v) (vm : v∈A.erase i) : G.degree v=8 :=
    clean v (mem_sdiff.mpr ⟨mem_of_mem_erase vm,fun m => ne_of_mem_erase vm (mem_singleton.mp (eq ▸ m))⟩)
  obtain ⟨z,dz,adj,_,bound,_⟩ := LowExchange85.deficient_replacement_85 G sat order mass cap x i dx
    (floor i) (low im) other unique bad
  rcases deg i (mem_filter.mp im).2 with e|d
  · subst i
    exact ⟨z,adj,(deg z dz).resolve_left (fun h => adj.ne h.symm)⟩
  · have zp : z=p := (deg z dz).resolve_right (by omega)
    exact ⟨i,zp ▸ adj.symm,d⟩

#print axioms one_or_two_contacts_at_five_85

end Erdos23AdjacentNine.TripleContact85
