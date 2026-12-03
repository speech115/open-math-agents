import PairTriple85

/-! A full singleton cannot see all four deficient vertices in an 85-edge obstruction. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourContact85
open private N symN no_proper_containment sameSize from Deficit85
open private Independent mask mask_add volume_union volume_peel independent_zero neighbor_independent
  loss_by_sides internal_sum FiveHighParts.induced_volume shift_into from AdjacentNine
open private ind_union from FiveAvoid85
open private minimum_loss from ExchangeTwins85
open private full_columns from PairTriple85
open private mantel_small single_extension_row from Contact85
open private twenty_edge_split switches from DoubleContact85
open private split_core dense_trace from TripleTwo85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem switch_star (D J S : Finset V) (js : J⊆Dᶜ) (sj : S⊆J) (ind : Independent G S)
    (rows : ∀ v∈J,(mask G J v).card+(mask G D v).card=G.degree v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∀ i∈D,(∀ v∈S,i∈N G v) →
      36+4*(∑ v∈S,(mask G J v).card)+4*S.card+4*(mask G D i).card≤
        lossOn G univ (fun v => decide (v∈D))+2*G.degree i+2*(∑ v∈S,G.degree v) := by
  classical
  have r := sum_congr (s₁:=S) rfl (fun v m => rows v (sj m))
  rw [sum_add_distrib] at r
  have dis : Disjoint D S := Finset.disjoint_left.mpr fun _ md sm => mem_compl.mp (js (sj sm)) md
  intro i id adj
  let I := D.erase i
  have single : Independent G {i} := by
    intro a am b bm; rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl _
  have di : Disjoint I {i} := Finset.disjoint_left.mpr fun _ m e => (ne_of_mem_erase m) (mem_singleton.mp e)
  have undo := shift_into G I {i} di single
  have join : I∪{i}=D := by rw [union_singleton,insert_erase id]
  have same : mask G I i=mask G D i := by
    ext j
    simp only [I,mask,mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => G.loopless.irrefl i (show G.Adj i i from e ▸ (G.mem_neighborFinset i j).mp h.1),h.2⟩⟩
  rw [join,sum_singleton,sum_singleton,same] at undo
  have move := shift_into G I S (dis.mono_left (erase_subset _ _)) ind
  have bound := minimum_loss G bad (I∪S)
  have count (v) (vm : v∈S) : (mask G D v).card=(mask G I v).card+1 := by
    have part := mask_add G v I {i} di
    have eq : mask G {i} v={i} := inter_eq_right.mpr (singleton_subset_iff.mpr (adj v vm))
    rwa [join,eq,card_singleton] at part
  have total := sum_congr (s₁:=S) rfl count
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one] at total
  omega

/-- The four-column residual has one or two exterior candidates. Its ordered edge
count equals 54 minus sixteen per candidate plus the internal volume of the enlarged side. -/
theorem four_column_window_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (Q : Finset V) (qa : Q⊆G.neighborFinset x) (qc : Q.card=4) (full : ∀ v∈Q,G.degree v=8)
    (outside : ∀ v,v∉G.neighborFinset x → G.degree v=8)
    (weight : (∑ v∈G.neighborFinset x,G.degree v)=58)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let Z := Aᶜ.filter fun v => Disjoint (G.neighborFinset v) Q
    let F := univ.filter fun v => Q⊆G.neighborFinset v
    let D := A∪Z
    let R := Dᶜ\F
    let n := fun H : Finset V => ∑ v∈H,(G.neighborFinset v∩H).card
    1≤Z.card ∧ Z.card≤2 ∧ n R+16*Z.card=54+n D ∧
      lossOn G univ (fun v => decide (v∈D))=n D+n R ∧
      (∀ v,(G.neighborFinset v∩R).card+F.card≤8) ∧
      (∀ z∈Z,(G.neighborFinset z∩D).card≤4) ∧
      (Z.card=2 → F.card=4 ∧ R.card=8 ∧ 8≤n D ∧ 30≤n R) := by
  classical
  intro A Z F D R volume
  let P := A\Q
  let K := P∪Z
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have pc : P.card=8-Q.card := (card_sdiff_of_subset qa).trans (by rw [ac])
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have bound (I) (ind : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet (↑I : Set V) from fun _ m _ n _ => ind _ m _ n).card_le_indepNum.trans alpha
  have pc4 : P.card=4 := by omega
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
  have wD : w D=58+Z.card*8 := by
    change (∑ i∈A∪Z,G.degree i)=_
    rw [sum_union az,show (∑ v∈A,G.degree v)=58 from weight,
      sum_congr rfl (fun v vm => outside v (za vm)),sum_const,Nat.nsmul_eq_mul]
  have zeroF (v) (vf : v∈F) : (mask G Dᶜ v).card=0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun j jm => mem_compl.mp (mem_inter.mp jm).2 (covers v vf (mem_inter.mp jm).1))
  have if' : Independent G F := fun v vf j jf e => mem_compl.mp (fd jf) (covers v vf ((G.mem_neighborFinset _ _).mpr e))
  have peel := volume_peel G R F (show Disjoint R F from sdiff_disjoint)
  rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,independent_zero G F if',sum_eq_zero zeroF] at peel
  have residual : n Dᶜ=n R := by dsimp only [n]; omega
  have boundR (v : V) : (mask G R v).card+F.card≤8 := by
    let H := mask G R v
    have hr : H⊆R := inter_subset_right
    have ih : Independent G H := fun i im j jm => neighbor_independent G sat.prop v i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    have ib := ind_union G H F ih if' (fun i im f fm e => mem_compl.mp (mem_sdiff.mp (hr im)).1 (covers f fm ((G.mem_neighborFinset _ _).mpr e.symm)))
    have h := bound _ ib
    rwa [card_union_of_disjoint ((show Disjoint R F from sdiff_disjoint).mono_left hr)] at h
  have eq : n R+16*Z.card=54+n D := by omega
  have base : lossOn G univ (fun v => decide (v∈D))=n D+n R := by omega
  have minCut := minimum_loss G bad D
  have ds := card_le_univ D
  rw [order,dc] at ds
  rw [pc4] at lim
  have ztop : Z.card≤6 := by omega
  have avoid (j) (jm : j∈Z) : (mask G D j).card≤4 := by
    have first := mask_add G j Q K qk
    rw [cover,row0 j (mem_union_right _ jm)] at first
    have s := dlim j (mem_union_right _ jm); omega
  have zz : Z.card≤2 := by
    by_contra! big
    have bySize (b : ℕ) (h : ∀ v∈R,(mask G R v).card≤b) : n R≤R.card*b := by
      simpa only [n,sum_const,Nat.nsmul_eq_mul] using sum_le_sum h
    have small : Z.card=3 ∨ Z.card=4 ∨ Z.card=5 ∨ Z.card=6 := by omega
    rcases small with h|h|h|h
    · have ub := bySize 3 (fun v _ => by have := boundR v; omega); omega
    · have ub := bySize 2 (fun v _ => by have := boundR v; omega); omega
    · have ub := bySize 1 (fun v _ => by have := boundR v; omega); omega
    · rw [h] at lim; omega
  refine ⟨pos,zz,eq,base,boundR,avoid,?_⟩
  intro zc
  have ed := FiveHighParts.induced_volume G D
  change n D=2*_ at ed
  have m := mantel_small G sat.prop R
  change _ ∧ (R.card≤7 → n R≤24) at m
  have eight : R.card=8 := by by_contra no; have := m.2 (by omega); omega
  change F.card=4 ∧ R.card=8 ∧ 8≤n D ∧ 30≤n R
  exact ⟨by omega,eight,by omega,by omega⟩

#print axioms four_column_window_85

/-- If all four deficient vertices lie in one full singleton row, the graph
has a two-colouring with at most seventeen uncut edges. This includes both
degree profiles 5,7,7,7 and 6,6,7,7 below the cap. -/
theorem four_contact_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (Q : Finset V) (qa : Q⊆G.neighborFinset x) (qc : Q.card=4) (full : ∀ v∈Q,G.degree v=8)
    (outside : ∀ v,v∉G.neighborFinset x → G.degree v=8)
    (weight : (∑ v∈G.neighborFinset x,G.degree v)=58)
    (low : ∀ v∈G.neighborFinset x\Q,G.degree v≤7) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G x
  let Z := Aᶜ.filter fun v => Disjoint (N G v) Q
  let F := univ.filter fun v => Q⊆N G v
  let D := A∪Z
  let R := Dᶜ\F
  let n (H : Finset V) := ∑ v∈H,(mask G H v).card
  obtain ⟨pos,top,bal,base,atMost,avoid,shape⟩ := four_column_window_85 G sat order mass cap x dx unique Q qa qc full outside weight bad
  change 1≤Z.card at pos
  change Z.card≤2 at top
  change n R+16*Z.card=54+n D at bal
  change lossOn G univ (fun v => decide (v∈D))=n D+n R at base
  change ∀ v,(mask G R v).card+F.card≤8 at atMost
  change ∀ z∈Z,(mask G D z).card≤4 at avoid
  obtain ⟨_,many,fd,fside⟩ := full_columns G sat order mass cap x dx unique Q qa (by omega) full bad
  change Z.card+2≤F.card at many
  change F⊆Dᶜ at fd
  change ∀ f∈F,N G f⊆D at fside
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have xF : x∈F := mem_filter.mpr ⟨mem_univ _,qa⟩
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun z za zm => mem_compl.mp (mem_filter.mp zm).1 za
  have rsub : R⊆Dᶜ := sdiff_subset
  have fr : Disjoint F R := sdiff_disjoint.symm
  have rfc : R∪F=Dᶜ := sdiff_union_of_subset fd
  have outD (v) (h : v∈Dᶜ) : v∉A := fun va => mem_compl.mp h (mem_union_left _ va)
  have fullF (v) (m : v∈F) := outside v (outD _ (fd m))
  have fullR (v) (m : v∈R) := outside v (outD _ (rsub m))
  have rn (v) : Independent G (mask G R v) := fun i im j jm => neighbor_independent G sat.prop v i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have count (v) : (mask G D v).card+(mask G R v).card+(mask G F v).card=G.degree v := by
    have left := mask_add G v R F fr.symm
    rw [rfc] at left
    have right := mask_add G v D Dᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ v).card=G.degree v by simp [mask],left] at right
    omega
  have part (v) (vm : v∈R) : (mask G R v).card+(mask G D v).card=G.degree v := by
    have nf : mask G F v=∅ := eq_empty_iff_forall_notMem.mpr fun f fm =>
      mem_compl.mp (rsub vm) (fside f (mem_inter.mp fm).2 (symN G (mem_inter.mp fm).1))
    have h := count v; rw [nf,card_empty] at h; omega
  have flip (v) (vd : v∈D) :
      36+4*(∑ r∈mask G R v,(mask G R r).card)+4*(mask G R v).card+4*(mask G D v).card≤
        n D+n R+2*G.degree v+2*((mask G R v).card*8) := by
    have h := switch_star G D R (mask G R v) rsub inter_subset_right (rn v) part bad v vd (fun i im => symN G (mem_inter.mp im).1)
    rwa [base,sum_congr (s₁:=mask G R v) rfl (fun i im => fullR i (mem_inter.mp im).2),sum_const,Nat.nsmul_eq_mul] at h
  have rows (q) (qm : q∈Q) : (mask G R q).card+F.card=8 := by
    have none : mask G D q=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro i im
      rcases mem_union.mp (mem_inter.mp im).2 with h|h
      · exact ia q (qa qm) i h ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
      · exact Finset.disjoint_left.mp (mem_filter.mp h).2 (symN G (mem_inter.mp im).1) qm)
    have eq : mask G F q=F := inter_eq_right.mpr (fun f fm => symN G ((mem_filter.mp fm).2 qm))
    simpa only [none,eq,card_empty,zero_add,full q qm] using count q
  have hit (r) (rm : r∈R) : ∃ q∈Q,r∈N G q := by
    by_contra! no
    have rd := mem_compl.mp (rsub rm)
    have rz : r∈Z := mem_filter.mpr ⟨mem_compl.mpr (fun m => rd (mem_union_left _ m)),
      Finset.disjoint_left.mpr fun q qr qm => no q qm (symN G qr)⟩
    exact rd (mem_union_right _ rz)
  by_cases zc : Z.card=1
  ·
    obtain ⟨z,zEq⟩ := card_eq_one.mp zc
    have zm : z∈Z := zEq.symm ▸ mem_singleton_self z
    have za := mem_compl.mp (mem_filter.mp zm).1
    have dz := outside z za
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
    have ffull := fullF f fm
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
    have vol : n R=40 := by change n D=0+0+2*1 at inD; omega
    have fc : F.card=3 := by
      by_contra no
      have too := sum_le_sum (s:=R) (g:=fun _ => 4) (fun i im => show (mask G R i).card≤4 by have h := atMost i; omega)
      change (∑ i∈R,(mask G R i).card)=40 at vol
      rw [sum_const,Nat.nsmul_eq_mul,vol] at too; omega
    have rc : R.card=10 := by omega
    have localCut (S : Finset V) (sr : S⊆R) (ii : Independent G S) : (∑ i∈S,(mask G R i).card)≤4*S.card+1 := by
      have h := (switches G D R S rsub sr ii part bad).1
      rw [sum_congr rfl (fun i im => fullR i (sr im)),sum_const,Nat.nsmul_eq_mul] at h; change n D=0+0+2*1 at inD; omega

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
    have five (q) (qm : q∈insert z Q) : (mask G R q).card=5 := by
      rcases mem_insert.mp qm with rfl|m
      · omega
      · have h := rows q m; omega
    obtain ⟨U,B,join,sep,_,_,iu,ib,aligned⟩ := twenty_edge_split G sat.prop R (insert z Q) rc vol five
      (fun r rm => by obtain ⟨q,qm,h⟩ := hit r rm; exact ⟨q,mem_insert_of_mem qm,h⟩) localCut
    have half : 2*(∑ r∈mask G R z,(mask G R r).card)=40 := by
      rcases aligned z (mem_insert_self _ _) with eq|eq
      · have h := volume_peel G B U sep.symm
        rw [union_comm B U,join,independent_zero G U iu,independent_zero G B ib] at h
        rw [eq]; change n R+0=0+2*_ at h; omega
      · have h := volume_peel G U B sep
        rw [join,independent_zero G U iu,independent_zero G B ib] at h
        rw [eq]; change n R+0=0+2*_ at h; omega
    have gain := flip z (mem_union_right _ zm)
    change n D=0+0+2*1 at inD
    rw [five z (mem_insert_self _ _),dz] at gain
    omega
  have two : Z.card=2 := by omega
  obtain ⟨fc,rc,dense,vr⟩ := shape two
  change F.card=4 at fc
  change R.card=8 at rc
  change 8≤n D at dense
  change 30≤n R at vr
  have boundR (v) : (mask G R v).card≤4 := by have := atMost v; omega
  have sumR := sum_le_sum (s:=R) (fun v _ => boundR v)
  rw [sum_const,Nat.nsmul_eq_mul,rc] at sumR
  change n R≤8*4 at sumR
  have dc : D.card=10 := by rw [show D=A∪Z from rfl,card_union_of_disjoint az,ac,two]
  obtain ⟨f₀,fm,fx⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
  let Y := N G f₀
  have yd : Y⊆D := fside f₀ fm
  have yc : Y.card=8 := (G.card_neighborFinset_eq_degree _).trans (fullF _ fm)
  have iy : Independent G Y := fun i im j jm => neighbor_independent G sat.prop f₀ i j im jm
  have yq : Q⊆Y := (mem_filter.mp fm).2
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have twin (f) (hf : f∈F) (ne : f≠x) : N G f=Y :=
    Contact85.ten_set_two_rows G alpha D A (N G f) Y dc dense subset_union_left
      (fside f hf) yd ac ((G.card_neighborFinset_eq_degree f).trans (fullF _ hf)) yc
      ia (fun i im j jm => neighbor_independent G sat.prop f i j im jm) iy
      (fun e => ne (unique f e)) (fun e => fx (unique f₀ e))
  have zIncl : Z⊆Y := by
    intro z zm; by_contra no
    have zF : mask G F z=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro f m
      obtain ⟨zf,hf⟩ := mem_inter.mp m
      by_cases e : f=x
      · exact mem_compl.mp (mem_filter.mp zm).1 (show z∈N G x from e ▸ symN G zf)
      · exact no (twin f hf e ▸ symN G zf))
    have dz := outside z (mem_compl.mp (mem_filter.mp zm).1)
    have h := count z; rw [zF,card_empty,dz] at h
    have sd := avoid z zm
    have sr := boundR z
    have four : (mask G R z).card=4 := by omega
    have lower := sum_sdiff (show mask G R z⊆R from inter_subset_right) (f:=fun i => (mask G R i).card)
    have rest := sum_le_sum (s:=R\mask G R z) (fun i _ => boundR i)
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset (show mask G R z⊆R from inter_subset_right),rc,four] at rest
    change _+_=n R at lower
    have gain := flip z (mem_union_right _ zm)
    rw [four,dz] at gain
    omega
  let W := A\Y
  have seq : Y\A=Z := Subset.antisymm (fun i m => (mem_union.mp (yd (mem_sdiff.mp m).1)).resolve_left (mem_sdiff.mp m).2)
    (fun i m => mem_sdiff.mpr ⟨zIncl m,mem_compl.mp (mem_filter.mp m).1⟩)
  have cutA := card_sdiff_add_card_inter A Y
  have cutY := card_sdiff_add_card_inter Y A
  rw [seq,inter_comm Y A,yc,two] at cutY
  have wc : W.card=2 := by change (A\Y).card=2; omega
  have wq : W⊆A\Q := fun _ m => mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun vq => (mem_sdiff.mp m).2 (yq vq)⟩
  have iz : Independent G Z := fun i im j jm => iy _ (zIncl im) _ (zIncl jm)
  have lim (z) (zm : z∈Z) : mask G D z⊆W := by
    intro i im
    have out : i∉Y := fun y => iy z (zIncl zm) i y ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
    exact mem_sdiff.mpr ⟨(mem_union.mp (mem_inter.mp im).2).resolve_right (fun m => out (zIncl m)),out⟩
  have inA (z) (zm : z∈Z) : mask G A z=mask G D z :=
    Subset.antisymm (fun i m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_left _ (mem_inter.mp m).2⟩)
      (fun i m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (lim z zm m)).1⟩)
  have volD := volume_union G A Z az
  rw [independent_zero G A ia,independent_zero G Z iz] at volD
  change n D=_ at volD
  have nmax (z) (zm : z∈Z) : (mask G A z).card≤2 := by rw [inA z zm,←wc]; exact card_le_card (lim z zm)
  have maxsum := sum_le_sum nmax
  rw [sum_const,Nat.nsmul_eq_mul,two] at maxsum
  have ed : n D=8 := by omega
  have er : n R=30 := by omega
  have sumEq : (∑ z∈Z,(mask G A z).card)=∑ _∈Z,2 := by rw [sum_const,Nat.nsmul_eq_mul,two]; omega
  have exactRow (z) (zm : z∈Z) : mask G D z=W := by
    apply eq_of_subset_of_card_le (lim z zm)
    rw [←inA z zm,wc,(sum_eq_sum_iff_of_le nmax).mp sumEq z zm]
  obtain ⟨v,vm,dv⟩ : ∃ v∈W,6≤G.degree v := by
    by_contra! no
    let I := A\Q
    have ic : I.card=4 := by rw [show I.card=_ from card_sdiff_of_subset qa,ac,qc]
    have ca := sum_union (f:=fun i => G.degree i) (show Disjoint I Q from sdiff_disjoint)
    rw [sdiff_union_of_subset qa,sum_congr rfl full,sum_const,Nat.nsmul_eq_mul,qc,show (∑ v∈A,G.degree v)=58 from weight] at ca
    have larger := sum_le_sum (s:=I\W) (fun i im => low i (mem_sdiff.mp im).1)
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset wq,ic,wc] at larger
    have smaller := sum_le_sum (s:=W) (fun i m => show G.degree i≤5 by have := no i m; omega)
    rw [sum_const,Nat.nsmul_eq_mul,wc] at smaller
    have sum := sum_sdiff (show W⊆I from wq) (f:=fun i => G.degree i)
    omega
  let S := mask G R v
  have va := (mem_sdiff.mp vm).1
  have vd : v∈D := mem_union_left _ va
  have dins : mask G D v=Z := by
    apply Subset.antisymm
    · intro i im; exact (mem_union.mp (mem_inter.mp im).2).resolve_left fun ai =>
        ia v va i ai ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
    · intro z zm; exact mem_inter.mpr ⟨symN G (mem_inter.mp ((exactRow z zm).symm ▸ vm)).1,mem_union_right _ zm⟩
  have vf : mask G F v={x} := by
    apply Subset.antisymm
    · intro f m; by_contra no
      have ny := (mem_sdiff.mp vm).2
      exact ny (twin f (mem_inter.mp m).2 (fun e => no (mem_singleton.mpr e)) ▸ symN G (mem_inter.mp m).1)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G va,xF⟩)
  have sizes := count v
  rw [dins,two,vf,card_singleton] at sizes
  have three : 3≤S.card := by change 3≤(mask G R v).card; omega
  obtain ⟨U,B,join,sep,uc,bc,iu,ib⟩ := split_core G sat.prop Q R (by omega) rc
    (fun q qm => by have := rows q qm; omega) hit (show 28≤n R by omega) (fun r _ => boundR r)
  have lower := dense_trace G R U B S join sep uc bc iu ib er inter_subset_right (rn v) three
  have gain := flip v vd
  rw [ed,er,dins,two] at gain
  change 4*(mask G R v).card≤_ at lower
  change 4*(mask G R v).card≤(∑ i∈mask G R v,(mask G R i).card)+1 at lower
  omega

#print axioms four_contact_cut_85

/-- A cut criterion using just the degrees and the neighbourhood of x.
All four vertices of degree below eight are neighbours of a full singleton. -/
theorem four_deficient_neighbors_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (outside : ∀ v,v∉G.neighborFinset x → G.degree v=8)
    (four : ((G.neighborFinset x).filter fun v => G.degree v<8).card=4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let A := N G x
  let I := A.filter fun v => G.degree v<8
  let Q := A\I
  have ia : I⊆A := filter_subset _ _
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  change I.card=4 at four
  have qc : Q.card=4 := by rw [show Q.card=_ from card_sdiff_of_subset ia,ac,four]
  have high (i) (im : i∈Q) : G.degree i=8 := by
    have h := cap i
    by_contra no
    exact (mem_sdiff.mp im).2 (mem_filter.mpr ⟨(mem_sdiff.mp im).1,by omega⟩)
  have total := sum_add_sum_compl A (fun i => G.degree i)
  rw [G.sum_degrees_eq_twice_card_edges,mass,sum_congr (s₁:=Aᶜ) rfl (fun i im => outside i (mem_compl.mp im)),
    sum_const,Nat.nsmul_eq_mul,card_compl,order,ac] at total
  apply four_contact_cut_85 G sat order mass cap x dx unique Q sdiff_subset qc high outside
      (show (∑ i∈A,G.degree i)=58 by omega) ?_
  intro v vm
  have h : v∈I := by
    by_contra m
    exact (mem_sdiff.mp vm).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp vm).1,m⟩)
  exact Nat.le_of_lt_succ (mem_filter.mp h).2

#print axioms four_deficient_neighbors_cut_85


/-- The forced four-contact excludes every repeated pair among the three sevens. -/
theorem repeated_sevens_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (p a c : V) (dp : G.degree p=5) (da : G.degree a=7) (dc : G.degree c=7)
    (P : Finset V) (pc : P.card=2) (ap : a∈P) (cp : c∉P)
    (twin : ∀ v∈P,G.neighborFinset v=G.neighborFinset a)
    (full : ∀ v,v≠p → v≠c → v∉P → G.degree v=8)
    : ∃ f : V → Bool,lossOn G univ f≤34 := by
  classical
  by_contra bad
  obtain ⟨x,dx,unique,inc⟩ := PairTriple85.four_contacts_at_equal_pair_85 G sat order mass cap types p a c dp da dc P pc ap cp twin full bad
  let I := insert p (insert c P)
  let A := N G x
  have eqd (v) (vm : v∈P) := (sameSize G (twin v vm)).trans da
  have n : p∉insert c P := by
    intro m
    rcases mem_insert.mp m with e|ip
    · rw [e,dc] at dp; omega
    · have := eqd _ ip; omega
  have ic : I.card=4 := by rw [show I=insert p (insert c P) from rfl,card_insert_of_notMem n,card_insert_of_notMem cp,pc]
  have inside : I⊆A := inc
  have high (i) (im : i∉I) : G.degree i=8 := by
    simp only [I,mem_insert,not_or] at im
    exact full i im.1 im.2.1 im.2.2
  have low (i) (im : i∈I) : G.degree i<8 := by
    rcases mem_insert.mp im with rfl|m
    · omega
    rcases mem_insert.mp m with rfl|m
    · omega
    · have := eqd _ m; omega
  have all : (A.filter fun v => G.degree v<8)=I := by
    ext i
    exact ⟨fun h => by by_contra m; have e := high i m; have b := (mem_filter.mp h).2; omega,
      fun im => mem_filter.mpr ⟨inside im,low i im⟩⟩
  exact bad (four_deficient_neighbors_cut_85 G sat order mass cap x dx unique
    (fun v h => high v (fun im => h (inside im))) (all ▸ ic))

#print axioms repeated_sevens_cut_85

/-- In the degree-five frontier the five and all three sevens have globally
unique neighbourhoods. -/
theorem all_low_rows_unique_at_five_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    ∀ v,G.degree v<8 → ∀ w,G.neighborFinset w=G.neighborFinset v → w=v := by
  classical
  obtain ⟨unique,zero,three⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap types p dp bad
  let S := univ.filter fun i => G.degree i=7
  change S.card=3 at three
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1
  have no6 (i : V) : G.degree i≠6 := by
    intro di
    have m : i∈(univ.filter fun i => G.degree i=6) := mem_filter.mpr ⟨mem_univ _,di⟩
    exact notMem_empty i (card_eq_zero.mp zero ▸ m)
  have full (i) (ip : i≠p) (im : i∉S) : G.degree i=8 := by
    have n5 : G.degree i≠5 := fun d => ip (unique i d)
    have n7 : G.degree i≠7 := fun d => im (mem_filter.mpr ⟨mem_univ _,d⟩)
    have := floor i; have := cap i; have := no6 i; omega
  intro v dv w eq
  have deg := sameSize G eq
  by_cases vp : v=p
  · exact (unique w (deg.trans (vp ▸ dp))).trans vp.symm
  have vs : v∈S := by by_contra off; have := full v vp off; omega
  have v7 := (mem_filter.mp vs).2
  have ws : w∈S := mem_filter.mpr ⟨mem_univ _,deg.trans v7⟩
  by_contra ne
  let P : Finset V := {v,w}
  have vw := Ne.symm ne
  have pc : P.card=2 := card_pair vw
  have ps : P⊆S := insert_subset vs (singleton_subset_iff.mpr ws)
  obtain ⟨c,rest⟩ := card_eq_one.mp (show (S\P).card=1 by rw [card_sdiff_of_subset ps,three,pc])
  have ⟨cs,cp⟩ := mem_sdiff.mp (show c∈S\P from rest.symm ▸ mem_singleton_self c)
  apply bad (repeated_sevens_cut_85 G sat order mass cap types p v c dp v7 (mem_filter.mp cs).2 P pc (mem_insert_self _ _) cp ?_ ?_)
  · intro i m
    rcases mem_insert.mp m with rfl|h
    · rfl
    · exact mem_singleton.mp h ▸ eq
  · intro i ip ic ii
    exact full i ip (fun m => ic (mem_singleton.mp (rest ▸ (mem_sdiff.mpr ⟨m,ii⟩ : i∈S\P))))

#print axioms all_low_rows_unique_at_five_85

end Erdos23AdjacentNine.FourContact85
