import PathLow85

/-! Exchange partners for a singleton meeting two or three deficient vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Contact85
open private N symN totalDeficit sameSize no_proper_containment from Deficit85
open private Independent mask mask_add internal_sum maximum_family complete_to_independent orient_bipartite_blocks neighbor_independent independent_zero
  volume_union volume_peel loss_by_sides FiveHighParts.induced_volume insert_independent_vertex from AdjacentNine
open private ind_union from FiveAvoid85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem mantel_small (tri : G.CliqueFree 3) (R : Finset V) :
    (R.card≤6 → (∑ w∈R,(mask G R w).card)≤18) ∧
    (R.card≤7 → (∑ w∈R,(mask G R w).card)≤24) := by
  have tr : (G.induce (R : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr tri.cliqueFreeOn
  have h := tr.card_edgeFinset_le
  rw [show Fintype.card (R : Set V)=R.card from Fintype.card_coe _] at h
  have vol := FiveHighParts.induced_volume G R
  change (∑ w∈R,(mask G R w).card)=2*(G.induce (R:Set V)).edgeFinset.card at vol
  rw [vol]
  generalize hn : R.card=n at h ⊢
  constructor <;> intro b <;> interval_cases n <;> exact (Nat.mul_le_mul_left 2 h).trans (by decide)

/-- The full neighbours Q of a singleton root have just one or two exterior
vertices avoiding Q. In the two-vertex case their common-neighbour set has
size four, and eight vertices carry every edge outside the enlarged side. -/
theorem contact_window_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (Q : Finset V) (qa : Q⊆G.neighborFinset x) (size : Q.card=5 ∨ Q.card=6)
    (full : ∀ v∈Q,G.degree v=8) (weight : (∑ v∈G.neighborFinset x,G.degree v)≤61)
    (five : Q.card=5 → (∑ v∈G.neighborFinset x,G.degree v)≤60)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let Z := Aᶜ.filter fun v => Disjoint (G.neighborFinset v) Q
    let F := univ.filter fun v => Q⊆G.neighborFinset v
    let D := A∪Z
    let R := Dᶜ\F
    1≤Z.card ∧ Z.card≤2 ∧ Z.card+2≤F.card ∧
      (∀ v∈F,G.neighborFinset v⊆D) ∧
      (Z.card=2 → F.card=4 ∧ R.card=8 ∧ 8≤(∑ v∈D,(G.neighborFinset v∩D).card) ∧ 13≤(G.induce (R : Set V)).edgeFinset.card ∧
        (Q.card=6 → (∀ i∈A\Q,Z⊆G.neighborFinset i) ∧
          (∀ y∈F.erase x,G.neighborFinset y=Q∪Z) ∧
          ((G.induce (R : Set V)).edgeFinset.card=14 ∧ lossOn G univ (fun v => decide (v∈D))=36 ∨
           (G.induce (R : Set V)).edgeFinset.card=15 ∧ lossOn G univ (fun v => decide (v∈D))=38))) := by
  classical
  intro A Z F D R
  let P := A\Q
  let K := P∪Z
  let B := Q.biUnion (N G)
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have pc : P.card=8-Q.card := (card_sdiff_of_subset qa).trans (by rw [ac])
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
  have rc := card_sdiff_add_card_eq_card fd
  change R.card+F.card=Dᶜ.card at rc; rw [card_compl,order,dc] at rc
  have pos : 1≤Z.card := by
    obtain ⟨v,vf,ne⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
    obtain ⟨w,wm,wa⟩ := not_subset.mp (show ¬N G v⊆A from fun s =>
      ne (unique v (no_proper_containment G sat s)))
    exact card_pos.mpr ⟨w,(mem_union.mp (covers v vf wm)).resolve_left wa⟩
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
  change w Z≤Z.card*8 at wz; change w A≤61 at weight
  have zeroF (v) (vf : v∈F) : (mask G Dᶜ v).card=0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun j jm => mem_compl.mp (mem_inter.mp jm).2 (covers v vf (mem_inter.mp jm).1))
  have if' : Independent G F := fun v vf j jf e => mem_compl.mp (fd jf) (covers v vf ((G.mem_neighborFinset _ _).mpr e))
  have peel := volume_peel G R F (show Disjoint R F from sdiff_disjoint)
  rw [show R∪F=Dᶜ from sdiff_union_of_subset fd,independent_zero G F if',sum_eq_zero zeroF] at peel
  have residual : n Dᶜ=n R := by dsimp only [n]; omega
  have m := mantel_small G sat.prop R
  change (R.card≤6 → n R≤18) ∧ (R.card≤7 → n R≤24) at m
  have zz : Z.card≤2 := by
    rcases size with fiveQ|sixQ
    · have tight : w A≤60 := five fiveQ
      have h : P.card=3 := by omega
      rw [h] at lim
      by_contra! zbig
      have atMost : R.card≤6 := by omega
      have := m.1 atMost; omega
    · have h : P.card=2 := by omega
      rw [h] at lim; omega
  refine ⟨pos,zz,many,covers,?_⟩
  intro two
  have dense : 26≤n R := by omega
  have er := FiveHighParts.induced_volume G R
  change n R=2*(G.induce (R:Set V)).edgeFinset.card at er
  have eight : R.card=8 := by by_contra no; have := m.2 (by omega); omega
  have ed := FiveHighParts.induced_volume G D
  change n D=2*_ at ed
  have lower : 8≤n D := by omega
  refine ⟨by omega,eight,lower,by omega,?_⟩
  intro six
  have p2 : P.card=2 := by omega
  have k4 : K.card=4 := by omega
  rw [p2,two] at lim
  have exactD : n D=8 := by omega
  have all2 (k) (km : k∈K) : (mask G K k).card=2 := by
    have rowle := sum_le_sum (s:=K.erase k) (fun j m => dlim j (mem_of_mem_erase m))
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem km,k4,p2] at rowle
    have peelK := sum_erase_add K (fun j => (mask G K j).card) km
    have h := dlim k km
    change (∑ x∈D,(mask G D x).card)=8 at exactD
    omega
  have complete (i) (im : i∈P) : Z⊆N G i := by
    have si : mask G K i⊆Z := fun j m => (mem_union.mp (mem_inter.mp m).2).resolve_left (fun jp =>
      ia i (mem_sdiff.mp im).1 j (mem_sdiff.mp jp).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
    have n := all2 i (mem_union_left _ im)
    have eq := eq_of_subset_of_card_le si (by omega)
    exact eq ▸ (show mask G K i⊆N G i from inter_subset_left)
  refine ⟨complete,?_,by omega⟩
  obtain ⟨p,pm⟩ := card_pos.mp (show 0<P.card by omega)
  have iz : Independent G Z := fun i im j jm => neighbor_independent G sat.prop p i j (complete p pm im) (complete p pm jm)
  have ind : Independent G (Q∪Z) := by
    intro a am b bm
    rcases mem_union.mp am with aq|az' <;> rcases mem_union.mp bm with bq|bz
    · exact iq a aq b bq
    · exact fun e => crossFree b (mem_union_right _ bz) a aq e.symm
    · exact crossFree a (mem_union_right _ az') b bq
    · exact iz a az' b bz
  intro y ym
  have yf := mem_of_mem_erase ym
  obtain ⟨z,zy,za'⟩ := not_subset.mp (show ¬N G y⊆A from fun h => ne_of_mem_erase ym (unique y (no_proper_containment G sat h)))
  have zm := (mem_union.mp (covers y yf zy)).resolve_left za'
  apply complete_to_independent G sat ind (fun m => mem_compl.mp (fd yf) ((show Q∪Z⊆D from union_subset (qa.trans subset_union_left) subset_union_right) m))
  intro j jy
  rcases mem_union.mp (covers y yf jy) with ja|jz
  · by_cases jq : j∈Q
    · exact mem_union_left _ jq
    · exact (neighbor_independent G sat.prop y j z jy zy ((G.mem_neighborFinset _ _).mp (complete j (mem_sdiff.mpr ⟨ja,jq⟩) zm))).elim
  · exact mem_union_right _ jz

#print axioms contact_window_85

/-- In a ten-set inducing at least four edges, if the independence number
is at most eight, at most two distinct independent eight-sets occur. -/
theorem ten_set_two_rows (alpha : G.indepNum≤8) (D A Y W : Finset V) (dc : D.card=10)
    (vol : 8≤∑ v∈D,(G.neighborFinset v∩D).card)
    (ad : A⊆D) (yd : Y⊆D) (wd : W⊆D) (ac : A.card=8) (yc : Y.card=8) (wc : W.card=8)
    (ia : ∀ i∈A,∀ j∈A,¬G.Adj i j) (iy : ∀ i∈Y,∀ j∈Y,¬G.Adj i j)
    (iw : ∀ i∈W,∀ j∈W,¬G.Adj i j) (ya : Y≠A) (wa : W≠A) : Y=W := by
  classical
  let Z := D\A
  have zc : Z.card=2 := by rw [show Z.card=_ from card_sdiff_of_subset ad,dc,ac]
  obtain ⟨a,b,ab,zz⟩ := card_eq_two.mp zc
  let k := (mask G {a} b).card
  let da := (mask G A a).card
  let db := (mask G A b).card
  have k1 : k≤1 := (card_le_card (show mask G {a} b⊆{a} from inter_subset_right)).trans_eq (card_singleton a)
  have v := volume_union G A Z (show Disjoint A Z from sdiff_disjoint.symm)
  rw [show A∪Z=D from union_sdiff_of_subset ad,independent_zero G A ia,zz] at v
  have sind (h : V) : Independent G {h} := fun i im j jm => by rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
  have zvol := volume_union G {a} {b} (Finset.disjoint_singleton_left.mpr (by simpa using ab))
  rw [singleton_union,independent_zero G {a} (sind a),independent_zero G {b} (sind b),sum_singleton] at zvol
  rw [zvol,sum_pair ab] at v
  change 8≤∑ i∈D,(mask G D i).card at vol
  have budget : 4≤da+db+k := by dsimp only [da,db,k]; omega
  have classify (I : Finset V) (id : I⊆D) (sz : I.card=8) (ind : Independent G I) (ne : I≠A) :
      (I\A={a} ∧ da≤1) ∨ (I\A={b} ∧ db≤1) ∨ (I\A={a,b} ∧ da≤2 ∧ db≤2 ∧ k=0) := by
    have sub : I\A⊆{a,b} := zz ▸ (show I\A⊆Z from fun _ m => mem_sdiff.mpr ⟨id (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)
    have non : (I\A).Nonempty := by
      by_contra no
      have incl := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp no)
      exact ne (eq_of_subset_of_card_le incl (by omega))
    have n := card_sdiff_add_card_inter I A
    have m := card_sdiff_add_card_inter A I
    rw [inter_comm A I] at m
    have equal : (A\I).card=(I\A).card := by omega
    have limit (z) (zm : z∈I\A) : (mask G A z).card≤(I\A).card := by
      apply (card_le_card ?_).trans_eq equal; intro j jm
      exact mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun ji => ind z (mem_sdiff.mp zm).1 j ji ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
    by_cases am : a∈I\A <;> by_cases bm : b∈I\A
    · have eq := Subset.antisymm sub (insert_subset am (singleton_subset_iff.mpr bm))
      have la := limit a am; have lb := limit b bm; rw [eq,card_pair ab] at la lb
      refine Or.inr (Or.inr ⟨eq,la,lb,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩)
      intro j jm
      have ja := mem_singleton.mp (mem_inter.mp jm).2; subst j
      exact ind b (mem_sdiff.mp bm).1 a (mem_sdiff.mp am).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
    · have eq : I\A={a} := Subset.antisymm (fun i im => by
        rcases mem_insert.mp (sub im) with e|e
        · exact mem_singleton.mpr e
        · exact (bm (mem_singleton.mp e ▸ im)).elim) (singleton_subset_iff.mpr am)
      have h := limit a am; rw [eq,card_singleton] at h; exact Or.inl ⟨eq,h⟩
    · have eq : I\A={b} := Subset.antisymm (fun i im => (mem_insert.mp (sub im)).resolve_left (fun e => am (e ▸ im))) (singleton_subset_iff.mpr bm)
      have h := limit b bm; rw [eq,card_singleton] at h; exact Or.inr (Or.inl ⟨eq,h⟩)
    · obtain ⟨i,im⟩ := non
      exact ((mem_insert.mp (sub im)).elim (fun e => am (e ▸ im)) (fun e => bm (mem_singleton.mp e ▸ im))).elim
  have traces : Y\A=W\A := by
    rcases classify Y yd yc iy ya with hy|hy|hy <;> rcases classify W wd wc iw wa with hw|hw|hw <;>
      first | exact hy.1.trans hw.1.symm | omega
  have inc : Independent G (Y∪W) := by
    have both (i j) (yi : i∈Y) (wj : j∈W) : ¬G.Adj i j := by
      by_cases ai : i∈A <;> by_cases aj : j∈A
      · exact ia i ai j aj
      · exact iy i yi j (mem_sdiff.mp (show j∈Y\A from traces.symm ▸ mem_sdiff.mpr ⟨wj,aj⟩)).1
      all_goals exact iw i (mem_sdiff.mp (show i∈W\A from traces ▸ mem_sdiff.mpr ⟨yi,ai⟩)).1 j wj
    intro i im j jm
    rcases mem_union.mp im with yi|wi <;> rcases mem_union.mp jm with yj|wj
    · exact iy i yi j yj
    · exact both i j yi wj
    · exact fun e => both j i yj wi e.symm
    · exact iw i wi j wj
  have h : G.IsIndepSet (↑(Y∪W) : Set V) := fun _ m _ n _ => inc _ m _ n
  have t := h.card_le_indepNum.trans alpha
  exact (eq_of_subset_of_card_le (t:=Y∪W) subset_union_left (by omega)).trans
    (eq_of_subset_of_card_le (t:=Y∪W) subset_union_right (by omega)).symm

#print axioms ten_set_two_rows

private theorem single_extension_row (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (A : Finset V) (ind : Independent G A) (z y : V) (zy : z∈N G y) (off : y∉insert z A)
    (side : N G y⊆insert z A) : N G y=insert z (A\N G z) := by
  let H := A\N G z
  have ih : Independent G H := fun i im j jm => ind i (mem_sdiff.mp im).1 j (mem_sdiff.mp jm).1
  have it := insert_independent_vertex G H ih z (fun i m e => (mem_sdiff.mp m).2 ((G.mem_neighborFinset _ _).mpr e))
  apply complete_to_independent G sat it (fun m => off ((insert_subset_insert z (show H⊆A from sdiff_subset)) m))
  intro v vm; rcases mem_insert.mp (side vm) with eq|va
  · exact mem_insert.mpr (Or.inl eq)
  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨va,fun vz => neighbor_independent G sat.prop y z v zy vm ((G.mem_neighborFinset _ _).mp vz)⟩)

private theorem complementary_four_sets (R U W : Finset V) (rc : R.card=8)
    (uc : U.card=4) (wc : W.card=4) (ur : U⊆R) (wr : W⊆R)
    (iu : Independent G U) (iw : Independent G W) (dense : 28≤∑ r∈R,(mask G R r).card)
    (cap : ∀ r∈R,(mask G R r).card≤4) : U=W ∨ W=R\U := by
  classical
  let T := W\U
  let H := U∪T
  let O := R\H
  have th : Disjoint U T := sdiff_disjoint.symm
  have hr : H⊆R := union_subset ur (sdiff_subset.trans wr)
  have hc : H.card=4+T.card := (card_union_of_disjoint th).trans (by rw [uc])
  have oc : O.card=8-H.card := (card_sdiff_of_subset hr).trans (by rw [rc])
  have eqc : (U\W).card=T.card := by
    have m := card_sdiff_add_card_inter W U; have n := card_sdiff_add_card_inter U W
    rw [inter_comm U W] at n; change (U\W).card=(W\U).card; omega
  have into (w) (wm : w∈T) : (mask G U w).card≤T.card := by
    apply (card_le_card ?_).trans_eq eqc; intro j jm
    exact mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun jw => iw w (mem_sdiff.mp wm).1 j jw ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
  have sum := sum_le_sum into; rw [sum_const,Nat.nsmul_eq_mul] at sum
  have vu := volume_union G U T th
  rw [independent_zero G U iu,independent_zero G T (fun x xm y ym => iw x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1)] at vu
  have vp := volume_peel G H O (show Disjoint H O from sdiff_disjoint.symm)
  rw [show H∪O=R from union_sdiff_of_subset hr] at vp
  have bound := sum_le_sum (s:=O) (fun v m => cap v (mem_sdiff.mp m).1)
  rw [sum_const,Nat.nsmul_eq_mul] at bound
  change (∑ v∈H,(mask G H v).card)=_ at vu
  have inequality : 28≤2*(T.card*T.card)+2*(O.card*4) := by omega
  have ht : T.card≤4 := (card_le_card (show T⊆W from sdiff_subset)).trans_eq wc
  have possible : T.card=0 ∨ T.card=4 := by
    generalize hh : T.card=i at inequality hc ht ⊢; interval_cases i <;> omega
  rcases possible with zero|four
  · have sub := sdiff_eq_empty_iff_subset.mp (show W\U=∅ from card_eq_zero.mp zero)
    exact Or.inl (eq_of_subset_of_card_le sub (by omega)).symm
  · have eq : T=W := eq_of_subset_of_card_le sdiff_subset (by omega)
    have sub : W⊆R\U := fun i im => mem_sdiff.mpr ⟨wr im,(mem_sdiff.mp (show i∈T from eq.symm ▸ im)).2⟩
    exact Or.inr (eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset ur,rc,uc,wc]))

private theorem split_six_core (tri : G.CliqueFree 3) (Q R : Finset V) (qr : Disjoint Q R)
    (qc : Q.card=6) (rc : R.card=8) (iq : Independent G Q)
    (rows : ∀ q∈Q,(mask G R q).card=4)
    (cover : ∀ r∈R,∃ q∈Q,r∈N G q) (dense : 28≤∑ r∈R,(mask G R r).card)
    (cap : ∀ r∈R,(mask G R r).card≤4) :
    ∃ H J : Finset V,H∪J=Q∪R ∧ Disjoint H J ∧ Independent G H ∧ Independent G J := by
  classical
  obtain ⟨a,am⟩ := card_pos.mp (show 0<Q.card by omega)
  let U := mask G R a
  let W := R\U
  let Y := Q.filter fun q => mask G R q=U
  let Z := Q\Y
  have us : U⊆R := inter_subset_right
  have ir (q) : Independent G (mask G R q) := fun i im j jm => neighbor_independent G tri q i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have which (q) (qm : q∈Q) := complementary_four_sets G R U (mask G R q) rc (rows a am) (rows q qm)
    us inter_subset_right (ir a) (ir q) dense cap
  have zr (q) (qm : q∈Z) : mask G R q=W :=
    (which q (mem_sdiff.mp qm).1).resolve_left (fun e => (mem_sdiff.mp qm).2 (mem_filter.mpr ⟨(mem_sdiff.mp qm).1,e.symm⟩))
  have wc : W.card=4 := by rw [show W.card=_ from card_sdiff_of_subset us,rc,show U.card=4 from rows a am]
  obtain ⟨w,wm⟩ := card_pos.mp (show 0<W.card by omega)
  obtain ⟨b,bq,wb⟩ := cover w (mem_sdiff.mp wm).1
  have bw := (which b bq).resolve_left (fun eq => (mem_sdiff.mp wm).2 (eq.symm ▸ mem_inter.mpr ⟨wb,(mem_sdiff.mp wm).1⟩))
  change mask G R b=W at bw
  have baseW : Independent G W := bw ▸ ir b
  have coverQ : Y∪Z=Q := union_sdiff_of_subset (filter_subset _ _)
  have coverR : U∪W=R := union_sdiff_of_subset us
  have yq : Y⊆Q := filter_subset _ _
  have zq : Z⊆Q := sdiff_subset
  have wr : W⊆R := sdiff_subset
  have izu : Independent G (Z∪U) := ind_union G _ _ (fun i im j jm => iq i (zq im) j (zq jm)) (ir a) (by
    intro z zm u um adj
    have v : u∈mask G R z := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,us um⟩
    exact (mem_sdiff.mp (show u∈W from zr z zm ▸ v)).2 um)
  have iyw : Independent G (Y∪W) := ind_union G _ _ (fun i im j jm => iq i (yq im) j (yq jm)) baseW (by
    intro y ym w wm adj
    have v : w∈mask G R y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,wr wm⟩
    exact (mem_sdiff.mp wm).2 ((mem_filter.mp ym).2 ▸ v))
  exact ⟨Z∪U,Y∪W,by rw [←coverQ,←coverR]; ac_rfl,
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sdiff_disjoint,qr.mono zq wr⟩,
      disjoint_union_right.mpr ⟨qr.symm.mono us yq,sdiff_disjoint.symm⟩⟩,izu,iyw⟩

set_option maxHeartbeats 900000 in
/-- With exactly six full core neighbours, two exterior candidates already
give the seventeen-edge cut. Thus a counterexample has only one. -/
theorem six_core_one_extension_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (Q : Finset V) (qa : Q⊆G.neighborFinset x) (six : Q.card=6)
    (full : ∀ q∈Q,G.degree q=8) (weight : (∑ i∈G.neighborFinset x,G.degree i)≤61)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ((G.neighborFinset x)ᶜ.filter fun z => Disjoint (G.neighborFinset z) Q).card=1 := by
  classical
  let A := N G x
  let I := A\Q
  let Z := Aᶜ.filter fun z => Disjoint (N G z) Q
  let F := univ.filter fun v => Q⊆N G v
  let D := A∪Z
  let R := Dᶜ\F
  change Z.card=1
  obtain ⟨pos,top,_,fside,two⟩ := contact_window_85 G sat order mass cap x dx unique Q qa (Or.inr six)
    full weight (by omega) bad
  change 1≤Z.card at pos; change Z.card≤2 at top
  by_contra diff
  have zc : Z.card=2 := by omega
  obtain ⟨fc,rc,_,_,spec⟩ := two zc
  obtain ⟨complete,alt,edgecases⟩ := spec six
  change F.card=4 at fc; change R.card=8 at rc
  change ∀ y∈F.erase x,N G y=Q∪Z at alt
  change ∀ i∈I,Z⊆N G i at complete
  change ∀ y∈F,N G y⊆D at fside
  let J := F.erase x
  let K := I∪Z
  let M := Q∪R
  let T := K∪F
  let vol (H : Finset V) := ∑ v∈H,(mask G H v).card
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have ic : I.card=2 := by rw [show I.card=_ from card_sdiff_of_subset qa,ac,six]
  have xF : x∈F := mem_filter.mpr ⟨mem_univ _,qa⟩
  obtain ⟨q₀,q₀m⟩ := card_pos.mp (show 0<Q.card by omega)
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have iq : Independent G Q := fun i im j jm => ia i (qa im) j (qa jm)
  have ii : Independent G I := fun i im j jm => ia i (mem_sdiff.mp im).1 j (mem_sdiff.mp jm).1
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun z za zm => mem_compl.mp (mem_filter.mp zm).1 za
  have qz := az.mono_left qa
  have iz := az.mono_left (show I⊆A from sdiff_subset)
  have kd : K⊆D := union_subset (sdiff_subset.trans subset_union_left) subset_union_right
  have qk : Disjoint Q K := disjoint_union_right.mpr ⟨sdiff_disjoint.symm,qz⟩
  have dcover : Q∪K=D := by rw [show K=I∪Z from rfl,←union_assoc,show Q∪I=A from union_sdiff_of_subset qa]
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
  have mt : Disjoint M T := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨qk,dis Q F qd fd⟩,disjoint_union_right.mpr ⟨(dis K R kd rsub).symm,fr.symm⟩⟩
  have cov : M∪T=univ := by
    have s : (Q∪K)∪(R∪F)=univ := by rw [dcover,show R∪F=Dᶜ from sdiff_union_of_subset fd,union_compl]
    rw [←s]; dsimp only [M,T]; ac_rfl
  have anti (r) (rm : r∈R) (f) (fm : f∈F) : ¬G.Adj r f := fun e =>
    mem_compl.mp (rsub rm) (fside f fm ((G.mem_neighborFinset _ _).mpr e.symm))
  have if' : Independent G F := fun f fm v vm e => mem_compl.mp (fd vm) (fside f fm ((G.mem_neighborFinset _ _).mpr e))
  have atMost (r) (_ : r∈R) : (mask G R r).card≤4 := by
    let S := mask G R r
    have sr : S⊆R := inter_subset_right
    have is' : Independent G S := fun i im j jm => neighbor_independent G sat.prop r i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    have ib := ind_union G S F is' if' (fun i im f fm => anti i (sr im) f fm)
    have h : G.IsIndepSet (↑(S∪F) : Set V) := fun _ m _ n _ => ib _ m _ n
    have bound := h.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    rw [card_union_of_disjoint (fr.symm.mono_left sr),fc] at bound
    exact Nat.le_of_add_le_add_right (show S.card+4≤4+4 by omega)
  have rvolume := FiveHighParts.induced_volume G R
  change vol R=2*(G.induce (R:Set V)).edgeFinset.card at rvolume
  have dense : 28≤vol R := by
    rcases edgecases with ⟨h,_⟩|⟨h,_⟩ <;> change (G.induce (R:Set V)).edgeFinset.card=_ at h <;> omega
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
  obtain ⟨H,B,hb,hbd,ih,ib⟩ := split_six_core G sat.prop Q R qr six rc iq rows hit dense atMost
  obtain ⟨i,im⟩ := card_pos.mp (show 0<I.card by omega)
  have indepZ : Independent G Z := fun a am b bm => neighbor_independent G sat.prop i a b (complete i im am) (complete i im bm)
  let L := I∪J
  let U := insert x Z
  have il : Independent G L := ind_union G I J ii (fun a am b bm => if' a (mem_of_mem_erase am) b (mem_of_mem_erase bm)) (by
    intro i im f fm e
    have ni : i∈N G f := (G.mem_neighborFinset _ _).mpr e.symm
    rw [alt f fm] at ni
    exact (mem_union.mp ni).elim (mem_sdiff.mp im).2 (fun iz' => Finset.disjoint_left.mp iz im iz'))
  have iu := insert_independent_vertex G Z indepZ x (fun z zm e => mem_compl.mp (mem_filter.mp zm).1 ((G.mem_neighborFinset _ _).mpr e))
  have lu : L∪U=T := by
    have s : insert x J=F := insert_erase xF
    calc
      (I∪J)∪insert x Z=(I∪Z)∪insert x J := by simp only [←singleton_union]; ac_rfl
      _=T := by rw [s]
  have dl : Disjoint L U := by
    apply Finset.disjoint_left.mpr; intro a al au
    rcases mem_union.mp al with ai|aj <;> rcases mem_insert.mp au with ax|az'
    · exact Finset.disjoint_left.mp kf (mem_union_left _ ai) (ax ▸ xF)
    · exact Finset.disjoint_left.mp iz ai az'
    · exact ne_of_mem_erase aj ax
    · exact Finset.disjoint_left.mp kf (mem_union_right _ az') (mem_of_mem_erase aj)
  have sep : Disjoint (H∪B) (L∪U) := by rw [hb,lu]; exact mt
  have allv : (H∪B)∪(L∪U)=univ := by rw [hb,lu]; exact cov
  obtain ⟨c,k,loss,bound⟩ := orient_bipartite_blocks G H B L U hbd dl sep allv ih ib il iu
  rw [hb,lu] at bound
  have vm := volume_union G R Q qr.symm
  rw [union_comm R Q,independent_zero G Q iq,sum_congr rfl rows,sum_const,Nat.nsmul_eq_mul,six] at vm
  change vol M=vol R+0+2*(6*4) at vm
  have vi (z) (zm : z∈Z) : mask G I z=I := inter_eq_right.mpr (fun i im => symN G (complete i im zm))
  have vk := volume_union G I Z iz
  rw [independent_zero G I ii,independent_zero G Z indepZ,sum_congr rfl (fun z zm => congrArg card (vi z zm)),
    sum_const,Nat.nsmul_eq_mul,ic,zc] at vk
  have twoK (f) (fm : f∈F) : (mask G K f).card=2 := by
    by_cases fx : f=x
    · subst f; have e : mask G K x=I := by ext j; simp only [mask,K,I,A,mem_inter,mem_union,mem_sdiff]; exact
                ⟨fun h => h.2.elim id (fun m => (Finset.disjoint_left.mp az h.1 m).elim),fun h => ⟨h.1,Or.inl h⟩⟩
      rw [e,ic]
    · have e : mask G K f=Z := by
        change N G f∩K=Z
        rw [alt f (mem_erase.mpr ⟨fx,fm⟩)]
        ext j; simp only [K,mem_inter,mem_union]
        exact ⟨fun h => h.1.elim (fun jq => h.2.elim (fun ji => ((mem_sdiff.mp ji).2 jq).elim) id) id,
          fun jz => ⟨Or.inr jz,Or.inr jz⟩⟩
      rw [e,zc]
  have vt := volume_union G K F kf
  rw [independent_zero G F if',sum_congr rfl twoK,sum_const,Nat.nsmul_eq_mul,fc,vk] at vt
  have total := volume_union G M T mt
  rw [cov] at total
  have allvol : (∑ i∈(univ : Finset V),(mask G univ i).card)=170 := by simp [mask,G.sum_degrees_eq_twice_card_edges,mass]
  rw [allvol] at total
  change vol T=_ at vt
  change 170=vol M+vol T+2*(∑ i∈T,(mask G M i).card) at total
  change 2*k≤∑ i∈T,(mask G M i).card at bound
  exact bad ⟨c,by omega⟩

#print axioms six_core_one_extension_85

/-- A double- or triple-contact singleton has a repeated full alternative.
It keeps every full neighbour and replaces either one or two low neighbours
by the same number of exterior vertices. For double contact exactly one is replaced. -/
theorem repeated_exchange_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (u v t : V) (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (full : ∀ i,i≠u → i≠v → i≠t → G.degree i=8)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (contact : 2≤(G.neighborFinset x∩{u,v,t}).card) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    ∃ Y : Finset V,Y.card=8 ∧ A\{u,v,t}⊆Y ∧
      (A\Y).card=(Y\A).card ∧ 1≤(Y\A).card ∧ (Y\A).card≤2 ∧
      ((A∩{u,v,t}).card=2 → (Y\A).card=1) ∧
      2≤(univ.filter fun w => G.neighborFinset w=Y).card := by
  classical
  intro A
  let L : Finset V := {u,v,t}
  let P := A∩L
  let Q := A\L
  have uv : u≠v := by rintro rfl; omega
  have ut : u≠t := by rintro rfl; omega
  have vt : v≠t := by rintro rfl; omega
  have lc : L.card=3 := by simp [L,uv,ut,vt]
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have pcap : P.card≤L.card := card_le_card inter_subset_right
  change 2≤P.card at contact
  have partition : Q.card+P.card=8 := (card_sdiff_add_card_inter A L).trans ac
  have size : Q.card=5 ∨ Q.card=6 := by omega
  have high (y) (off : y∉L) : G.degree y=8 := by
    simp only [L,mem_insert,mem_singleton,not_or] at off; exact full y off.1 off.2.1 off.2.2
  have lsum : (∑ i∈L,G.degree i)=18 := by simp [L,uv,ut,vt,du,dv,dt]
  have comp : (L\A).card+P.card=3 := by
    have h := card_sdiff_add_card_inter L A; rw [inter_comm L A,lc] at h; exact h
  have psub : P⊆L := inter_subset_right
  have offEq : L\P=L\A := by ext i; simp [P]
  have rowQ := sum_congr (s₁:=Q) rfl (fun y m => high y (mem_sdiff.mp m).2)
  rw [sum_const,Nat.nsmul_eq_mul] at rowQ
  have psum := sum_sdiff psub (f:=fun i => G.degree i)
  rw [offEq,lsum] at psum
  have tot := sum_union (f:=fun i => G.degree i) (show Disjoint Q P from
    Finset.disjoint_left.mpr fun i im ip => (mem_sdiff.mp im).2 (mem_inter.mp ip).2)
  rw [show Q∪P=A from sdiff_union_inter A L,rowQ] at tot
  have weight : (∑ i∈A,G.degree i)≤61 := by
    rcases size with s|s
    · rw [s] at tot; omega
    · obtain ⟨j,hm⟩ := card_pos.mp (show 0<(L\A).card by omega)
      have jl := (mem_sdiff.mp hm).1
      simp only [L,mem_insert,mem_singleton] at jl
      have dj : 5≤G.degree j := by rcases jl with rfl|rfl|rfl <;> omega
      have m := single_le_sum (f:=fun i => G.degree i) (fun _ _ => Nat.zero_le _) hm
      rw [s] at tot; omega
  have five (s : Q.card=5) : (∑ i∈A,G.degree i)≤60 := by rw [s] at tot; omega
  let Z := Aᶜ.filter fun j => Disjoint (N G j) Q
  let F := univ.filter fun j => Q⊆N G j
  let D := A∪Z
  let R := Dᶜ\F
  obtain ⟨pos,top,many,rows,two⟩ := contact_window_85 G sat order mass cap x dx unique Q sdiff_subset size
    (fun j m => high j (mem_sdiff.mp m).2) weight five bad
  change 1≤Z.card at pos; change Z.card≤2 at top; change Z.card+2≤F.card at many
  change ∀ i∈F,N G i⊆D at rows
  change Z.card=2 → F.card=4 ∧ R.card=8 ∧ 8≤(∑ i∈D,(mask G D i).card) ∧ _ at two
  obtain ⟨q,qm⟩ := card_pos.mp (show 0<Q.card by omega)
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have qa : Q⊆A := sdiff_subset
  have outside (y) (ym : y∈F) : y∉D := by
    intro yd
    have qy : q∈N G y := (mem_filter.mp ym).2 qm
    rcases mem_union.mp yd with ya|yz
    · exact ia y ya q (qa qm) ((G.mem_neighborFinset _ _).mp qy)
    · exact Finset.disjoint_left.mp (mem_filter.mp yz).2 qy qm
  have xF : x∈F := mem_filter.mpr ⟨mem_univ _,qa⟩
  have choice (y) (ym : y∈F.erase x) : (N G y\A).Nonempty := by
    obtain ⟨w,wm,wa⟩ := not_subset.mp (show ¬N G y⊆A from fun s => (ne_of_mem_erase ym)
      (unique y (no_proper_containment G sat s)))
    exact ⟨w,mem_sdiff.mpr ⟨wm,wa⟩⟩
  have pack (y w) (ym : y∈F.erase x) (wm : w∈F.erase x) (ne : y≠w) (eq : N G y=N G w) :
      ∃ Y : Finset V,Y.card=8 ∧ Q⊆Y ∧ (A\Y).card=(Y\A).card ∧ 1≤(Y\A).card ∧ (Y\A).card≤2 ∧
        (P.card=2 → (Y\A).card=1) ∧ 2≤(univ.filter fun j => N G j=Y).card := by
    have d := sameSize G eq
    have dy : G.degree y=8 := by
      by_contra diff
      have yl : y∈L := by by_contra h; exact diff (high y h)
      have wl : w∈L := by by_contra h; exact diff (d.trans (high w h))
      simp only [L,mem_insert,mem_singleton] at yl wl
      rcases yl with rfl|rfl|rfl <;> rcases wl with rfl|rfl|rfl <;> first | exact ne rfl | omega
    have nc : (N G y).card=8 := (G.card_neighborFinset_eq_degree y).trans dy
    have eqc := card_sdiff_add_card_inter (N G y) A
    have otr := card_sdiff_add_card_inter A (N G y)
    rw [inter_comm A (N G y)] at otr
    have zs : N G y\A⊆Z := fun _ m => (mem_union.mp (rows y (mem_of_mem_erase ym) (mem_sdiff.mp m).1)).resolve_left (mem_sdiff.mp m).2
    have twins : ({y,w} : Finset V)⊆univ.filter (fun j => N G j=N G y) := insert_subset
      (mem_filter.mpr ⟨mem_univ _,rfl⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,eq.symm⟩))
    have bound := card_le_card twins; rw [card_pair ne] at bound
    have sharp (h : P.card=2) : (N G y\A).card=1 := by
      have one : Z.card=1 := six_core_one_extension_85 G sat order mass cap x dx unique Q sdiff_subset
        (by omega) (fun i m => high i (mem_sdiff.mp m).2) weight bad
      have low := card_pos.mpr (choice y ym); have up := card_le_card zs; omega
    exact ⟨N G y,nc,(mem_filter.mp (mem_of_mem_erase ym)).2,by omega,card_pos.mpr (choice y ym),(card_le_card zs).trans top,sharp,bound⟩
  rcases (show Z.card=1 ∨ Z.card=2 by omega) with one|zz
  · obtain ⟨z,ez⟩ := card_eq_one.mp one
    have dd : D=insert z A := by simp [D,ez]
    have forced (y) (ym : y∈F.erase x) : N G y=insert z (A\N G z) := by
      obtain ⟨j,jm⟩ := choice y ym
      have jz := (mem_union.mp (rows y (mem_of_mem_erase ym) (mem_sdiff.mp jm).1)).resolve_left (mem_sdiff.mp jm).2
      rw [ez,mem_singleton] at jz; subst j
      exact single_extension_row G sat A ia z y (mem_sdiff.mp jm).1 (dd ▸ outside y (mem_of_mem_erase ym)) (dd ▸ rows y (mem_of_mem_erase ym))
    obtain ⟨y,w,ym,wm,ne⟩ := one_lt_card_iff.mp (show 1<(F.erase x).card by rw [card_erase_of_mem xF]; omega)
    exact pack y w ym wm ne ((forced y ym).trans (forced w wm).symm)
  · obtain ⟨fc,_,dense,_⟩ := two zz
    let H := F.erase x\(L\A)
    have hc := card_sdiff_add_card_inter (F.erase x) (L\A)
    have hi := card_le_card (show F.erase x∩(L\A)⊆L\A from inter_subset_right)
    rw [card_erase_of_mem xF,fc] at hc
    obtain ⟨y,w,ym,wm,ne⟩ := one_lt_card_iff.mp (show 1<H.card by change 1<(F.erase x\(L\A)).card; omega)
    have ys (j) (jm : j∈H) : (N G j).card=8 := by
      have ja : j∉A := fun a => outside j (mem_of_mem_erase (mem_sdiff.mp jm).1) (mem_union_left _ a)
      exact (G.card_neighborFinset_eq_degree j).trans (high j (fun jl => (mem_sdiff.mp jm).2 (mem_sdiff.mpr ⟨jl,ja⟩)))
    have dc : D.card=10 := by rw [show D.card=_ from card_union_of_disjoint (Finset.disjoint_left.mpr
            (show ∀ i∈A,i∈Z → False from fun i im iz => mem_compl.mp (mem_filter.mp iz).1 im)),ac,zz]
    have yx := (mem_sdiff.mp ym).1; have wx := (mem_sdiff.mp wm).1
    exact pack y w yx wx ne (ten_set_two_rows G (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
      D A (N G y) (N G w) dc dense subset_union_left (rows y (mem_of_mem_erase yx)) (rows w (mem_of_mem_erase wx))
      ac (ys y ym) (ys w wm) ia (fun i im j jm => neighbor_independent G sat.prop y i j im jm)
      (fun i im j jm => neighbor_independent G sat.prop w i j im jm)
      (fun e => ne_of_mem_erase yx (unique y e)) (fun e => ne_of_mem_erase wx (unique w e)))

#print axioms repeated_exchange_567_85

end Erdos23AdjacentNine.Contact85
