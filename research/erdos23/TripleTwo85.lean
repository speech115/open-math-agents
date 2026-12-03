import DoubleContact85

/-! Cuts for both possible numbers of exterior candidates at a singleton seeing the three deficient vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TripleTwo85
open private N symN no_proper_containment from Deficit85
open private Independent mask mask_add internal_sum neighbor_independent volume_union volume_peel independent_zero
  FiveHighParts.induced_volume shift_into loss_by_sides from AdjacentNine
open private ind_union from FiveAvoid85
open private minimum_loss from ExchangeTwins85
open private profile_full twenty_edge_split extend_gain switches from DoubleContact85
open private complementary_four_sets single_extension_row from Contact85
open private even_loss from Singleton85
open private mono transfer insert_independent_vertex from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem split_core (tri : G.CliqueFree 3) (Q R : Finset V)
    (qc : 0<Q.card) (rc : R.card=8)
    (rows : ∀ q∈Q,(mask G R q).card=4)
    (cover : ∀ r∈R,∃ q∈Q,r∈N G q) (dense : 28≤∑ r∈R,(mask G R r).card)
    (cap : ∀ r∈R,(mask G R r).card≤4) :
    ∃ U B : Finset V,U∪B=R ∧ Disjoint U B ∧ U.card=4 ∧ B.card=4 ∧
      (∀ i∈U,∀ j∈U,¬G.Adj i j) ∧ (∀ i∈B,∀ j∈B,¬G.Adj i j) := by
  classical
  obtain ⟨a,am⟩ := card_pos.mp (show 0<Q.card by omega)
  let U := mask G R a
  let W := R\U
  have us : U⊆R := inter_subset_right
  have ir (q) : Independent G (mask G R q) := fun i im j jm => neighbor_independent G tri q i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have which (q) (qm : q∈Q) := complementary_four_sets G R U (mask G R q) rc (rows a am) (rows q qm)
    us inter_subset_right (ir a) (ir q) dense cap
  have wc : W.card=4 := by rw [show W.card=_ from card_sdiff_of_subset us,rc,show U.card=4 from rows a am]
  obtain ⟨w,wm⟩ := card_pos.mp (show 0<W.card by omega)
  obtain ⟨b,bq,wb⟩ := cover w (mem_sdiff.mp wm).1
  have bw := (which b bq).resolve_left (fun eq => (mem_sdiff.mp wm).2 (eq.symm ▸ mem_inter.mpr ⟨wb,(mem_sdiff.mp wm).1⟩))
  change mask G R b=W at bw
  have baseW : Independent G W := bw ▸ ir b
  exact ⟨U,W,union_sdiff_of_subset us,sdiff_disjoint.symm,rows a am,wc,ir a,baseW⟩


/-- The common neighbours other than the root have the same row. It contains both
exterior candidates and a single retained deficient vertex. The enlarged side
spans a four-cycle and the residual eight vertices span fifteen edges. -/
theorem two_candidate_structure_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (u v t : V) (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (touch : ({u,v,t} : Finset V)⊆G.neighborFinset x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let I : Finset V := {u,v,t}
    let Q := A\I
    let Z := Aᶜ.filter fun z => Disjoint (G.neighborFinset z) Q
    let F := univ.filter fun f => Q⊆G.neighborFinset f
    let D := A∪Z
    let R := Dᶜ\F
    Z.card=2 → ∃ l∈I,
      (∀ f∈F.erase x,G.neighborFinset f=(insert l Q)∪Z) ∧
      (∀ z∈Z,G.neighborFinset z∩D=I.erase l) ∧
      (G.induce (D : Set V)).edgeFinset.card=4 ∧
      (G.induce (R : Set V)).edgeFinset.card=15 ∧
      (∃ U B : Finset V,U∪B=R ∧ Disjoint U B ∧ U.card=4 ∧ B.card=4 ∧
      (∀ i∈U,∀ j∈U,¬G.Adj i j) ∧ (∀ i∈B,∀ j∈B,¬G.Adj i j)) := by
  classical
  intro A I Q Z F D R zc
  have uv : u≠v := by rintro rfl; omega
  have ut : u≠t := by rintro rfl; omega
  have vt : v≠t := by rintro rfl; omega
  have ic : I.card=3 := by simp [I,uv,ut,vt]
  have low : I⊆A := touch
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have qc : Q.card=5 := by rw [show Q.card=_ from card_sdiff_of_subset low,ic,ac]
  have qa : Q⊆A := sdiff_subset
  have ah : Q∪I=A := sdiff_union_of_subset low
  have qi : Disjoint Q I := sdiff_disjoint
  have allfull := profile_full G order mass cap u v t du dv dt
  have high (i) (h : i∉I) : G.degree i=8 := by
    simp only [I,mem_insert,mem_singleton,not_or] at h
    exact allfull i h.1 h.2.1 h.2.2
  have full (i) (im : i∈Q) := high i (mem_sdiff.mp im).2
  have weight : (∑ i∈A,G.degree i)=58 := by
    rw [←ah,sum_union qi,sum_congr rfl full,sum_const,Nat.nsmul_eq_mul,qc,
      show (∑ i∈I,G.degree i)=18 by simp [I,uv,ut,vt,du,dv,dt]]
  obtain ⟨_,_,_,fside,shape⟩ := Contact85.contact_window_85 G sat order mass cap x dx unique Q qa (Or.inl qc)
    full (by change (∑ i∈A,G.degree i)≤61; omega) (fun _ => by change (∑ i∈A,G.degree i)≤60; omega) bad
  obtain ⟨fc,rc,dense,_,_⟩ := shape zc
  change F.card=4 at fc
  change R.card=8 at rc
  change 8≤∑ i∈D,(mask G D i).card at dense
  change ∀ f∈F,N G f⊆D at fside
  let J := F.erase x
  let K := I∪Z
  let vol (H : Finset V) := ∑ v∈H,(mask G H v).card
  have xF : x∈F := mem_filter.mpr ⟨mem_univ _,qa⟩
  obtain ⟨q₀,q₀m⟩ := card_pos.mp (show 0<Q.card by omega)
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have iq : Independent G Q := fun i im j jm => ia i (qa im) j (qa jm)
  have ii : Independent G I := fun i im j jm => ia i (low im) j (low jm)
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun z za zm => mem_compl.mp (mem_filter.mp zm).1 za
  have qz := az.mono_left qa
  have iz := az.mono_left low
  have kd : K⊆D := union_subset (low.trans subset_union_left) subset_union_right
  have qk : Disjoint Q K := disjoint_union_right.mpr ⟨qi,qz⟩
  have dcover : Q∪K=D := by rw [show K=I∪Z from rfl,←union_assoc,ah]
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
  have kf := dis K F kd fd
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
  have xf : ∀ f∈F,G.degree f=8 := fun f fm => high f (fun fi => mem_compl.mp (fd fm) (mem_union_left _ (low fi)))
  have zfull : ∀ z∈Z,G.degree z=8 := fun z zm => high z (fun h => Finset.disjoint_left.mp iz h zm)
  have jc : J.card=3 := by rw [show J=F.erase x from rfl,card_erase_of_mem xF,fc]
  obtain ⟨f₀,fm⟩ := card_pos.mp (show 0<J.card by omega)
  let Y := N G f₀
  have yf := mem_of_mem_erase fm
  have yd : Y⊆D := fside f₀ yf
  have yc : Y.card=8 := (G.card_neighborFinset_eq_degree _).trans (xf _ yf)
  have iy : Independent G Y := fun i im j jm => neighbor_independent G sat.prop f₀ i j im jm
  have yq : Q⊆Y := (mem_filter.mp yf).2
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have twin (f) (fj : f∈J) : N G f=Y :=
    Contact85.ten_set_two_rows G alpha D A (N G f) Y dc dense subset_union_left
      (fside f (mem_of_mem_erase fj)) yd ac ((G.card_neighborFinset_eq_degree f).trans (xf _ (mem_of_mem_erase fj))) yc
      ia (fun i im j jm => neighbor_independent G sat.prop f i j im jm) iy
      (fun h => ne_of_mem_erase fj (unique f h)) (fun h => ne_of_mem_erase fm (unique f₀ h))
  have zIncl : Z⊆Y := by
    intro z zm
    by_contra no
    have zF : mask G F z=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro f m
      obtain ⟨zf,hf⟩ := mem_inter.mp m
      by_cases e : f=x
      · exact mem_compl.mp (mem_filter.mp zm).1 (show z∈N G x from e ▸ symN G zf)
      · exact no (twin f (mem_erase.mpr ⟨e,hf⟩) ▸ symN G zf))
    have zQ : mask G Q z=∅ := Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp zm).2
    have sub : mask G K z⊆K := inter_subset_right
    have ii' : Independent G (mask G K z) := fun i im j jm => neighbor_independent G sat.prop z i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    have ind := ind_union G Q (mask G K z) iq ii' (by
      intro q qm i im e
      rcases mem_union.mp (sub im) with h|h
      · exact ia q (qa qm) i (low h) e
      · exact Finset.disjoint_left.mp (mem_filter.mp h).2 ((G.mem_neighborFinset _ _).mpr e.symm) qm)
    have bound := (show G.IsIndepSet (↑(Q∪mask G K z) : Set V) from fun _ am _ bm _ => ind _ am _ bm).card_le_indepNum.trans alpha
    rw [card_union_of_disjoint (qk.mono_right sub),qc] at bound
    have first := mask_add G z Q K qk
    rw [dcover,zQ,card_empty] at first
    have second := mask_add G z R F fr.symm
    rw [sdiff_union_of_subset fd,zF,card_empty] at second
    have total := mask_add G z D Dᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ z).card=G.degree z by simp [mask],zfull z zm] at total
    have last := atMost z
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
  have pc : (I.erase l).card=2 := by rw [card_erase_of_mem li,ic]
  have lim (z) (zm : z∈Z) : mask G D z⊆I.erase l := by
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
  have nmax (z) (zm : z∈Z) : (mask G A z).card≤2 := by rw [inA z zm,←pc]; exact card_le_card (lim z zm)
  have maxsum := sum_le_sum nmax
  rw [sum_const,Nat.nsmul_eq_mul,zc] at maxsum
  change 8≤vol D at dense
  have exactD : vol D=8 := by omega
  have sumEq : (∑ z∈Z,(mask G A z).card)=∑ _∈Z,2 := by rw [sum_const,Nat.nsmul_eq_mul,zc]; omega
  have exactRow (z) (zm : z∈Z) : mask G D z=I.erase l := by
    apply eq_of_subset_of_card_le (lim z zm)
    rw [←inA z zm,pc,(sum_eq_sum_iff_of_le nmax).mp sumEq z zm]
  have dMass := FiveHighParts.induced_volume G D
  change vol D=2*(G.induce (D:Set V)).edgeFinset.card at dMass
  have wD : (∑ i∈D,G.degree i)=74 := by
    rw [show D=A∪Z from rfl,sum_union az,weight,sum_congr rfl zfull,sum_const,Nat.nsmul_eq_mul,zc]
  have split (s) : (mask G D s).card+(mask G Dᶜ s).card=G.degree s := by
    rw [←mask_add G s D Dᶜ disjoint_compl_right,union_compl]; simp [mask]
  have w := sum_congr (s₁:=D) rfl (fun s _ => split s)
  rw [sum_add_distrib,wD] at w
  have extW := sum_congr (s₁:=Dᶜ) rfl (fun s _ => split s)
  rw [sum_add_distrib,internal_sum G Dᶜ D] at extW
  have total := sum_add_sum_compl D (fun s => G.degree s)
  rw [wD,G.sum_degrees_eq_twice_card_edges,mass] at total
  have zeroF (f) (hf : f∈F) : (mask G Dᶜ f).card=0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun j jm => mem_compl.mp (mem_inter.mp jm).2 (fside f hf (mem_inter.mp jm).1))
  have peel := volume_peel G R F fr.symm
  rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,independent_zero G F if',sum_eq_zero zeroF] at peel
  change (∑ i∈D,(mask G D i).card)=8 at exactD
  have vr : (∑ i∈R,(mask G R i).card)=30 := by omega
  have massR := FiveHighParts.induced_volume G R
  change (∑ i∈R,(mask G R i).card)=2*(G.induce (R:Set V)).edgeFinset.card at massR
  have rows (q) (qm : q∈Q) : (mask G R q).card=4 := by
    have out : N G q⊆Dᶜ := by
      intro j jm
      exact mem_compl.mpr fun m => (mem_union.mp m).elim
        (fun ja => ia q (qa qm) j ja ((G.mem_neighborFinset _ _).mp jm))
        (fun jz => Finset.disjoint_left.mp (mem_filter.mp jz).2 (symN G jm) qm)
    have exact : mask G F q=F := inter_eq_right.mpr (fun f fm => symN G ((mem_filter.mp fm).2 qm))
    have z := mask_add G q R F fr.symm
    rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,exact,fc,show mask G Dᶜ q=N G q from inter_eq_left.mpr out,
      G.card_neighborFinset_eq_degree,full q qm] at z
    omega
  have hit (r) (rm : r∈R) : ∃ q∈Q,r∈N G q := by
    by_contra! no
    have rd := mem_compl.mp (rsub rm)
    have rz : r∈Z := mem_filter.mpr ⟨mem_compl.mpr (fun m => rd (mem_union_left _ m)),
      Finset.disjoint_left.mpr fun q qr qm => no q qm (symN G qr)⟩
    exact rd (mem_union_right _ rz)

  exact ⟨l,li,fun f h => (twin f h).trans yEq,exactRow,by dsimp only [vol] at dMass; omega,by omega,
    split_core G sat.prop Q R (by omega) rc rows hit (by omega) (fun r _ => atMost r)⟩

#print axioms two_candidate_structure_567_85

private theorem dense_trace (R U B S : Finset V) (join : U∪B=R) (dis : Disjoint U B)
    (uc : U.card=4) (bc : B.card=4) (iu : Independent G U) (ib : Independent G B)
    (vol : (∑ r∈R,(mask G R r).card)=30) (sr : S⊆R) (ind : Independent G S) (sc : 3≤S.card) :
    4*S.card≤(∑ r∈S,(mask G R r).card)+1 := by
  classical
  let d (i : V) := (mask G R i).card
  have ur : U⊆R := join ▸ subset_union_left
  have br : B⊆R := join ▸ subset_union_right
  have rev : B∪U=R := (union_comm _ _).trans join
  have rc : R.card=8 := by rw [←join,card_union_of_disjoint dis,uc,bc]
  have onSide (H T : Finset V) (ht : T∪H=R) (sep : Disjoint T H)
      (hc : H.card=4) (tc : T.card=4) (ih : Independent G H) (it : Independent G T)
      (W : Finset V) (wh : W⊆H) : 4*W.card≤(∑ i∈W,d i)+1 := by
    have massH := volume_peel G T H sep
    rw [ht,independent_zero G H ih,independent_zero G T it,vol] at massH
    have cap (i) (im : i∈H\W) : d i≤4 := by
      apply (card_le_card ?_).trans_eq tc
      intro j jm
      exact (mem_union.mp (ht.symm ▸ (mem_inter.mp jm).2)).resolve_right fun jh =>
        ih i (mem_sdiff.mp im).1 j jh ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
    have rest := sum_le_sum cap
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset wh,hc] at rest
    have bound := card_le_card wh
    rw [hc] at bound
    have h := sum_sdiff wh (f:=d)
    change 30+0=0+2*(∑ i∈H,d i) at massH
    omega
  by_cases su : S⊆U
  · exact onSide U B rev dis.symm uc bc iu ib S su
  by_cases sb : S⊆B
  · exact onSide B U join dis bc uc ib iu S sb
  obtain ⟨a,am,na⟩ := not_subset.mp sb
  obtain ⟨b,bm,nb⟩ := not_subset.mp su
  have au := (mem_union.mp (show a∈U∪B from join.symm ▸ sr am)).resolve_right na
  have bb := (mem_union.mp (show b∈U∪B from join.symm ▸ sr bm)).resolve_left nb
  have opposite (i) (im : i∈S) (T P : Finset V) (iT : i∈T) (tp : T∪P=R) (it : Independent G T) :
      mask G R i⊆P\S := by
    intro j jm
    have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    have inP := (mem_union.mp (show j∈T∪P from tp.symm ▸ (mem_inter.mp jm).2)).resolve_left (fun jt => it i iT j jt edge)
    exact mem_sdiff.mpr ⟨inP,fun js => ind i im j js edge⟩
  have aR := opposite a am U B au join iu
  have bR := opposite b bm B U bb rev ib
  have diff := card_le_card (show mask G R a∪mask G R b⊆R\S from union_subset
    (aR.trans (fun _ m => mem_sdiff.mpr ⟨br (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)) (bR.trans (fun _ m => mem_sdiff.mpr ⟨ur (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)))
  rw [card_union_of_disjoint (dis.symm.mono (aR.trans sdiff_subset) (bR.trans sdiff_subset)),
    card_sdiff_of_subset sr,rc] at diff
  have la := onSide U B rev dis.symm uc bc iu ib {a} (singleton_subset_iff.mpr au)
  have lb := onSide B U join dis bc uc ib iu {b} (singleton_subset_iff.mpr bb)
  rw [card_singleton,sum_singleton] at la lb
  change d a+d b≤_ at diff
  omega

private theorem star_switch (D J S : Finset V) (js : J⊆Dᶜ) (sj : S⊆J) (ind : Independent G S)
    (rows : ∀ v∈J,(mask G J v).card+(mask G D v).card=G.degree v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∀ i∈D,(mask G (D.erase i) i).card=2 → (∀ v∈S,i∈N G v) →
      36+4*(∑ v∈S,(mask G J v).card)+4*S.card+8≤
        lossOn G univ (fun v => decide (v∈D))+2*G.degree i+2*(∑ v∈S,G.degree v) := by
  classical
  have r := sum_congr (s₁:=S) rfl (fun v m => rows v (sj m))
  rw [sum_add_distrib] at r
  have dis : Disjoint D S := Finset.disjoint_left.mpr fun _ md sm => mem_compl.mp (js (sj sm)) md
  intro i id inside adj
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



/-- If all three deficient vertices occur in one singleton neighbourhood, a
counterexample has exactly one exterior vertex avoiding its five full neighbours. -/
theorem single_candidate_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (u v t : V) (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (touch : ({u,v,t} : Finset V)⊆G.neighborFinset x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let Q := A\({u,v,t} : Finset V)
    (Aᶜ.filter fun z => Disjoint (G.neighborFinset z) Q).card=1 := by
  classical
  intro A Q
  let I : Finset V := {u,v,t}
  let Z := Aᶜ.filter fun z => Disjoint (N G z) Q
  let F := univ.filter fun f => Q⊆N G f
  let D := A∪Z
  let R := Dᶜ\F
  change Z.card=1
  have uv : u≠v := by rintro rfl; omega
  have ut : u≠t := by rintro rfl; omega
  have vt : v≠t := by rintro rfl; omega
  have ic : I.card=3 := by simp [I,uv,ut,vt]
  have low : I⊆A := touch
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have qc : Q.card=5 := by rw [show Q.card=_ from card_sdiff_of_subset low,ic,ac]
  have qa : Q⊆A := sdiff_subset
  have ah : Q∪I=A := sdiff_union_of_subset low
  have qi : Disjoint Q I := sdiff_disjoint
  have allfull := profile_full G order mass cap u v t du dv dt
  have high (i) (h : i∉I) : G.degree i=8 := by
    simp only [I,mem_insert,mem_singleton,not_or] at h
    exact allfull i h.1 h.2.1 h.2.2
  have full (i) (im : i∈Q) := high i (mem_sdiff.mp im).2
  have weight : (∑ i∈A,G.degree i)=58 := by
    rw [←ah,sum_union qi,sum_congr rfl full,sum_const,Nat.nsmul_eq_mul,qc,
      show (∑ i∈I,G.degree i)=18 by simp [I,uv,ut,vt,du,dv,dt]]
  obtain ⟨pos,top,_,fside,shape⟩ := Contact85.contact_window_85 G sat order mass cap x dx unique Q qa (Or.inl qc)
    full (by change (∑ i∈A,G.degree i)≤61; omega) (fun _ => by change (∑ i∈A,G.degree i)≤60; omega) bad

  change 1≤Z.card at pos
  change Z.card≤2 at top
  by_contra ne
  have zc : Z.card=2 := by omega
  obtain ⟨fc,rc,_,_,_⟩ := shape zc
  change F.card=4 at fc
  change R.card=8 at rc
  change ∀ f∈F,N G f⊆D at fside
  obtain ⟨l,li,alt,drow,ed,er,U,B,join,dis,uc,bc,iu,ib⟩ :=
    two_candidate_structure_567_85 G sat order mass cap u v t du dv dt x dx unique touch bad zc
  change l∈I at li
  change ∀ f∈F.erase x,N G f=(insert l Q)∪Z at alt
  change ∀ z∈Z,mask G D z=I.erase l at drow
  change (G.induce (D:Set V)).edgeFinset.card=4 at ed
  change (G.induce (R:Set V)).edgeFinset.card=15 at er
  change U∪B=R at join
  have volumeR := FiveHighParts.induced_volume G R
  change (∑ i∈R,(mask G R i).card)=2*(G.induce (R:Set V)).edgeFinset.card at volumeR
  rw [er] at volumeR
  have volumeD := FiveHighParts.induced_volume G D
  change (∑ i∈D,(mask G D i).card)=2*(G.induce (D:Set V)).edgeFinset.card at volumeD
  rw [ed] at volumeD
  obtain ⟨q,qm⟩ := card_pos.mp (show 0<Q.card by omega)
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have fd : F⊆Dᶜ := by
    intro f fm
    have qf := (mem_filter.mp fm).2 qm
    exact mem_compl.mpr fun m => (mem_union.mp m).elim
      (fun fa => ia f fa q (qa qm) ((G.mem_neighborFinset _ _).mp qf))
      (fun fz => Finset.disjoint_left.mp (mem_filter.mp fz).2 qf qm)
  have rsub : R⊆Dᶜ := sdiff_subset
  have rf : Disjoint R F := sdiff_disjoint
  have rfc : R∪F=Dᶜ := sdiff_union_of_subset fd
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
  have base : lossOn G univ (fun i => decide (i∈D))=38 := by omega
  obtain ⟨p,pm,dp⟩ : ∃ p∈I.erase l,6≤G.degree p := by
    by_cases e : t=l
    · exact ⟨v,mem_erase.mpr ⟨e ▸ vt,show v∈I by simp [I]⟩,dv.ge⟩
    · exact ⟨t,mem_erase.mpr ⟨e,show t∈I by simp [I]⟩,by omega⟩
  let S := mask G R p
  have pi := mem_of_mem_erase pm
  have pa := low pi
  have pd : p∈D := mem_union_left _ pa
  have pnq : p∉Q := fun h => (mem_sdiff.mp h).2 pi
  have dins : mask G D p=Z := by
    apply Subset.antisymm
    · intro j jm
      exact (mem_union.mp (mem_inter.mp jm).2).resolve_left fun ja =>
        ia p pa j ja ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
    · intro z zm
      exact mem_inter.mpr ⟨symN G (mem_inter.mp (show p∈mask G D z from (drow z zm).symm ▸ pm)).1,mem_union_right _ zm⟩
  have pf : mask G F p={x} := by
    apply Subset.antisymm
    · intro f m
      by_contra no
      have fj := mem_erase.mpr ⟨fun e => no (mem_singleton.mpr e),(mem_inter.mp m).2⟩
      have h : p∈(insert l Q)∪Z := alt f fj ▸ symN G (mem_inter.mp m).1
      rcases mem_union.mp h with pp|pz
      · exact (mem_insert.mp pp).elim (ne_of_mem_erase pm) pnq
      · exact mem_compl.mp (mem_filter.mp pz).1 pa
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G pa,mem_filter.mpr ⟨mem_univ _,qa⟩⟩)
  have a := mask_add G p R F rf
  rw [rfc,pf,card_singleton] at a
  have count := mask_add G p D Dᶜ disjoint_compl_right
  rw [union_compl,show (mask G univ p).card=G.degree p by simp [mask],dins,zc,a] at count
  change G.degree p=2+(S.card+1) at count
  have sc : 3≤S.card := by omega
  have sr : S⊆R := inter_subset_right
  have ind : Independent G S := fun a am b bm => neighbor_independent G sat.prop p a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  have lower := dense_trace G R U B S join dis uc bc iu ib volumeR sr ind sc
  have inner : (mask G (D.erase p) p).card=2 := by
    rw [show mask G (D.erase p) p=mask G D p by
      ext i
      simp only [mask,mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => (G.loopless.irrefl p) (show G.Adj p p from e ▸ (G.mem_neighborFinset p i).mp h.1),h.2⟩⟩,dins,zc]
  have flip := star_switch G D R S rsub sr ind parts bad p pd inner (fun i im => symN G (mem_inter.mp im).1)
  have highS (i) (im : i∈S) := high i (fun il => mem_compl.mp (rsub (sr im)) (mem_union_left _ (low il)))
  rw [base,sum_congr rfl highS,sum_const,Nat.nsmul_eq_mul] at flip
  omega

#print axioms single_candidate_567_85

private theorem six_rows_cut (tri : G.CliqueFree 3) (mass : G.edgeFinset.card=85)
    (Q R : Finset V) (qr : Disjoint Q R) (six : Q.card=6) (rc : R.card=10) (iq : Independent G Q)
    (vol : (∑ i∈R,(mask G R i).card)=40) (rows : ∀ q∈Q,(mask G R q).card=5)
    (hit : ∀ r∈R,∃ q∈Q,r∈N G q)
    (localCut : ∀ S⊆R,Independent G S → (∑ i∈S,(mask G R i).card)≤4*S.card+1) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨U,B,join,dis,uc,bc,iu,ib,which⟩ := twenty_edge_split G tri R Q rc vol rows hit localCut
  let P := Q.filter fun i => mask G R i=U
  let T := Q\P
  let f := fun i => decide (i∈T∪U)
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


/-- A singleton neighbourhood containing all three deficient vertices also gives a cut. -/
theorem triple_contact_cut_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (u v t : V) (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (touch : ({u,v,t} : Finset V)⊆G.neighborFinset x) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G x
  let I : Finset V := {u,v,t}
  let Q := A\I
  let Z := Aᶜ.filter fun z => Disjoint (N G z) Q
  let F := univ.filter fun f => Q⊆N G f
  let D := A∪Z
  let R := Dᶜ\F
  have uv : u≠v := by rintro rfl; omega
  have ut : u≠t := by rintro rfl; omega
  have vt : v≠t := by rintro rfl; omega
  have ic : I.card=3 := by simp [I,uv,ut,vt]
  have low : I⊆A := touch
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have qc : Q.card=5 := by rw [show Q.card=_ from card_sdiff_of_subset low,ic,ac]
  have qa : Q⊆A := sdiff_subset
  have ah : Q∪I=A := sdiff_union_of_subset low
  have qi : Disjoint Q I := sdiff_disjoint
  have allfull := profile_full G order mass cap u v t du dv dt
  have high (i) (h : i∉I) : G.degree i=8 := by
    simp only [I,mem_insert,mem_singleton,not_or] at h
    exact allfull i h.1 h.2.1 h.2.2
  have full (i) (im : i∈Q) := high i (mem_sdiff.mp im).2
  have weight : (∑ i∈A,G.degree i)=58 := by
    rw [←ah,sum_union qi,sum_congr rfl full,sum_const,Nat.nsmul_eq_mul,qc,
      show (∑ i∈I,G.degree i)=18 by simp [I,uv,ut,vt,du,dv,dt]]

  have zc : Z.card=1 := single_candidate_567_85 G sat order mass cap u v t du dv dt x dx unique touch bad
  obtain ⟨z,zEq⟩ := card_eq_one.mp zc
  have zm : z∈Z := zEq.symm ▸ mem_singleton_self z
  have za := mem_compl.mp (mem_filter.mp zm).1
  have dz := high z (fun zi => za (low zi))
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  obtain ⟨_,_,many,fside,_⟩ := Contact85.contact_window_85 G sat order mass cap x dx unique Q qa (Or.inl qc)
    full (by change (∑ i∈A,G.degree i)≤61; omega) (fun _ => by change (∑ i∈A,G.degree i)≤60; omega) bad
  change Z.card+2≤F.card at many
  change ∀ f∈F,N G f⊆D at fside
  have xF : x∈F := mem_filter.mpr ⟨mem_univ _,qa⟩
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

  have zF (f) (fm : f∈F.erase x) : z∈N G f := by
    obtain ⟨w,wm,wa⟩ := not_subset.mp (show ¬N G f⊆A from fun sub => ne_of_mem_erase fm (unique f (no_proper_containment G sat sub)))
    have wz := (mem_union.mp (fside f (mem_of_mem_erase fm) wm)).resolve_left wa
    exact mem_singleton.mp (zEq ▸ wz) ▸ wm
  obtain ⟨f,fm,ne⟩ := Finset.exists_mem_ne (s:=F) (show 1<F.card by omega) x
  have eqD : D=insert z A := by rw [show D=A∪Z from rfl,zEq,union_singleton]
  have row := single_extension_row G sat A ia z f (zF f (mem_erase.mpr ⟨ne,fm⟩))
    (eqD ▸ mem_compl.mp (fd fm)) (eqD ▸ fside f fm)
  have ffull := high f (fun fi => mem_compl.mp (fd fm) (mem_union_left _ (low fi)))
  have fcard := (G.card_neighborFinset_eq_degree f).trans ffull
  change (N G f).card=8 at fcard
  rw [row,card_insert_of_notMem (fun m => za (mem_sdiff.mp m).1)] at fcard
  have decomp := card_sdiff_add_card_inter A (N G z)
  rw [inter_comm A (N G z),ac] at decomp
  have one : (mask G A z).card=1 := by change (N G z∩A).card=1; omega
  have iz : Independent G Z := by rw [zEq]; intro i im j jm; rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
  have inD := volume_union G A Z az
  rw [independent_zero G A ia,independent_zero G Z iz,show (∑ i∈Z,(mask G A i).card)=1 by rw [zEq,sum_singleton,one]] at inD
  change (∑ i∈D,(mask G D i).card)=_ at inD
  have base := transfer G A Z az ia iz
  change lossOn G univ (fun i => decide (i∈D))+_= _ at base
  rw [show (∑ i∈Z,G.degree i)=G.degree z by rw [zEq,sum_singleton],dz,
    show (∑ i∈Z,(mask G A i).card)=1 by rw [zEq,sum_singleton,one],mass,weight] at base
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
      G.card_neighborFinset_eq_degree,full q qm] at z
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

  have fullR (r) (rm : r∈R) := high r (fun m => mem_compl.mp (rsub rm) (mem_union_left _ (low m)))
  have localCut (S : Finset V) (sr : S⊆R) (ii : Independent G S) : (∑ i∈S,(mask G R i).card)≤4*S.card+1 := by
    have h := (switches G D R S rsub sr ii part bad).1
    rw [sum_congr rfl (fun i im => fullR i (sr im)),sum_const,Nat.nsmul_eq_mul] at h; omega

  have neighborsF : mask G F z=F.erase x := by
    ext i
    exact ⟨fun h => mem_erase.mpr ⟨fun e => za (show z∈N G x from e ▸ symN G (mem_inter.mp h).1),(mem_inter.mp h).2⟩,
      fun h => mem_inter.mpr ⟨symN G (zF i h),mem_of_mem_erase h⟩⟩
  have inZ : mask G Z z=∅ := eq_empty_iff_forall_notMem.mpr fun i im => iz z zm i (mem_inter.mp im).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
  have splitD := mask_add G z A Z az
  change (mask G D z).card=_ at splitD
  rw [one,inZ,card_empty] at splitD
  have splitR := mask_add G z R F fr.symm
  rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,neighborsF,card_erase_of_mem xF,fc] at splitR
  have total := mask_add G z D Dᶜ disjoint_compl_right
  rw [union_compl,show (mask G univ z).card=G.degree z by simp [mask],dz,splitD,splitR] at total
  let H := insert z Q
  have hc : H.card=6 := by rw [show H=insert z Q from rfl,card_insert_of_notMem (fun h => za (qa h)),qc]
  have hd : H⊆D := insert_subset (mem_union_right _ zm) qd
  have ih : Independent G H := insert_independent_vertex G Q (fun i im j jm => ia i (qa im) j (qa jm)) z (by
    intro i im e; exact Finset.disjoint_left.mp (mem_filter.mp zm).2 ((G.mem_neighborFinset _ _).mpr e) im)
  exact bad (six_rows_cut G sat.prop mass H R (dis H R hd rsub) hc rc ih vol
    (fun i im => (mem_insert.mp im).elim (fun e => by subst i; omega) (rows i))
    (fun r rm => by obtain ⟨q,qm,h⟩ := hit r rm; exact ⟨q,mem_insert_of_mem qm,h⟩) localCut)

#print axioms triple_contact_cut_567_85

/-- The entire (5,6,7) deficient profile in the fourteen-or-more-row frontier. -/
theorem profile_cut_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (u v t : V)
    (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨x,dx,unique,touch⟩ := DoubleContact85.obstruction_has_triple_567_85 G sat order mass cap types u v t du dv dt bad
  exact bad (triple_contact_cut_567_85 G sat order mass cap u v t du dv dt x dx unique touch)

#print axioms profile_cut_567_85

/-- With a degree-five vertex, only three sevens can now remain below degree eight. -/
theorem minimum_five_remaining_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ v,G.degree v=5 → v=p) ∧
    (univ.filter fun v => G.degree v=6).card=0 ∧ (univ.filter fun v => G.degree v=7).card=3 := by
  classical
  obtain ⟨unique,alts⟩ := ExchangeTwins85.minimum_five_profiles_85 G sat order mass cap types p dp bad
  refine ⟨unique,?_⟩
  rcases alts with h|h
  · obtain ⟨v,vm⟩ := card_pos.mp (show 0<(univ.filter fun v => G.degree v=6).card by omega)
    obtain ⟨t,tm⟩ := card_pos.mp (show 0<(univ.filter fun v => G.degree v=7).card by omega)
    exact (bad (profile_cut_567_85 G sat order mass cap types p v t dp (mem_filter.mp vm).2 (mem_filter.mp tm).2)).elim
  · exact h

#print axioms minimum_five_remaining_85
end Erdos23AdjacentNine.TripleTwo85
