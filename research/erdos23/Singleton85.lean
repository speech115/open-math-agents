import Paired85

/-! Six full-degree neighbours of a singleton in the 85-edge layer. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Singleton85
open private Independent mask mask_add mask_disjoint neighbor_independent equal_of_neighbor_subset
  complete_to_independent maximum_family transfer shift_into internal_sum volume_union
  independent_zero FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A pair of exterior vertices supported on the same two points suffices. -/
private theorem two_exterior (ht : G.CliqueFree 3) (mass : G.edgeFinset.card = 85)
    (A P : Finset V) (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (weight : 62 ≤ ∑ a ∈ A, G.degree a) (small : P.card ≤ 2)
    {z w : V} (ne : z ≠ w) (za : z ∉ A) (wa : w ∉ A)
    (dz : 7 ≤ G.degree z) (dw : 7 ≤ G.degree w)
    (zm : G.neighborFinset z ∩ A ⊆ P) (wm : G.neighborFinset w ∩ A ⊆ P) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  have start := independent_identity G A ind
  have single (t : V) : Independent G {t} := fun a ha b hb => by
    rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.loopless.irrefl _
  have zd : Disjoint A {z} := Finset.disjoint_left.mpr fun a ha hz => za (mem_singleton.mp hz ▸ ha)
  have wd : Disjoint (A∪{z}) {w} := by
    apply Finset.disjoint_left.mpr
    rintro a ha hw
    rw [mem_singleton.mp hw] at ha
    rcases mem_union.mp ha with h|h
    · exact wa h
    · exact ne (mem_singleton.mp h).symm
  have first := shift_into G A {z} zd (single z)
  have second := shift_into G (A∪{z}) {w} wd (single w)
  simp only [sum_singleton,mask_add G w A {z} zd] at first second
  rw [mass] at start
  have cost : (mask G A z).card + (mask G A w).card + (mask G {z} w).card ≤ 4 := by
    by_cases edge : G.Adj z w
    · have dis := mask_disjoint G ht A edge
      have joint := card_le_card (union_subset zm wm)
      change (mask G A z ∪ mask G A w).card ≤ P.card at joint
      rw [card_union_of_disjoint dis] at joint
      have one := card_le_card (show mask G {z} w ⊆ {z} from inter_subset_right)
      rw [card_singleton] at one; omega
    · have e : mask G {z} w = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have aw := (G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
        rw [mem_singleton.mp (mem_inter.mp ha).2] at aw
        exact edge aw.symm
      rw [e,card_empty]
      have sz : (mask G A z).card ≤ P.card := card_le_card zm
      have sw : (mask G A w).card ≤ P.card := card_le_card wm
      omega
  exact ⟨fun v => decide (v ∈ (A ∪ {z}) ∪ {w}),by omega⟩

/-- Exactly one exterior vertex avoids all six degree-eight neighbours. -/
theorem unique_extension_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 85) (cap : ∀ v, G.degree v ≤ 8)
    (floor : ∀ v, 7 ≤ G.degree v)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (two : P.card = 2)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    ((G.neighborFinset x)ᶜ.filter fun z => Disjoint (G.neighborFinset z) (G.neighborFinset x \ P)).card = 1 := by
  classical
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A \ P
  let E := Aᶜ.filter fun z => Disjoint (N z) Q
  let B := Q.biUnion N
  let F := univ.filter fun y => ∀ j ∈ Q, y ∈ N j
  change E.card = 1
  have siz : A.card = 8 := (G.card_neighborFinset_eq_degree _).trans dx
  have six : Q.card = 6 := by change (A\P).card = 6; rw [card_sdiff_of_subset inside,siz,two]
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
  have hB := card_le_card subB
  rw [card_compl,siz,order] at hB
  obtain ⟨y,hy,yx⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
  have no : ¬N y ⊆ A := fun h => yx (unique y (equal_of_neighbor_subset G sat h))
  obtain ⟨z,zy,za⟩ := not_subset.mp no
  have ez : z ∈ E := by
    refine mem_filter.mpr ⟨mem_compl.mpr za,Finset.disjoint_left.mpr ?_⟩
    intro j jz jq
    have jy := ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hy).2 j jq)).symm
    exact neighbor_independent G sat.prop y z j zy ((G.mem_neighborFinset _ _).mpr jy) ((G.mem_neighborFinset _ _).mp jz)
  have pos := card_pos.mpr (show E.Nonempty from ⟨z,ez⟩)
  have weight : (∑ j ∈ A, G.degree j) = 62 := by
    have split := sum_sdiff inside (f:=fun j => G.degree j)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at split
    simp only [sum_const,Nat.nsmul_eq_mul,two] at split
    change Q.card * 8 + 2 * 7 = ∑ j ∈ A, G.degree j at split
    omega
  have maskSub (w) (hw : w ∈ E) : N w ∩ A ⊆ P := by
    intro j hj
    by_contra jp
    exact Finset.disjoint_left.mp (mem_filter.mp hw).2 (mem_inter.mp hj).1
      (mem_sdiff.mpr ⟨(mem_inter.mp hj).2,jp⟩)
  have outside (w) (hw : w ∈ E) : w ∉ A := mem_compl.mp (mem_filter.mp hw).1
  by_contra different
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < E.card by omega)
  obtain ⟨c,hc⟩ := two_exterior G sat.prop mass A P ia weight.ge two.le ab
    (outside a ha) (outside b hb) (floor a) (floor b) (maskSub a ha) (maskSub b hb)
  exact bad ⟨c,hc⟩


/-- All alternate rows through the six full neighbours form one repeated class. -/
theorem exchange_class_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 85) (cap : ∀ v, G.degree v ≤ 8)
    (floor : ∀ v, 7 ≤ G.degree v)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (two : P.card = 2)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := G.neighborFinset x
    let Q := A \ P
    ∃ z ∉ A, (G.neighborFinset z ∩ P).Nonempty ∧
      Disjoint (G.neighborFinset z) Q ∧
      let T := insert z (A \ G.neighborFinset z)
      (∀ y, Q ⊆ G.neighborFinset y → y ≠ x → G.neighborFinset y = T) ∧
      2 ≤ (univ.filter fun y => G.neighborFinset y = T).card := by
  classical
  intro A Q
  let N (v : V) := G.neighborFinset v
  let E := Aᶜ.filter fun z => Disjoint (N z) Q
  let B := Q.biUnion N
  let F := univ.filter fun v => ∀ j ∈ Q, v ∈ N j
  have one : E.card = 1 := unique_extension_85 G sat order mass cap floor dx unique P inside two low full bad
  obtain ⟨z,ez⟩ := card_eq_one.mp one
  have zm : z ∈ E := ez ▸ mem_singleton_self _
  have za : z ∉ A := mem_compl.mp (mem_filter.mp zm).1
  have dis : Disjoint (N z) Q := (mem_filter.mp zm).2
  have size : A.card = 8 := (G.card_neighborFinset_eq_degree _).trans dx
  have six : Q.card = 6 := by change (A\P).card=6; rw [card_sdiff_of_subset inside,size,two]
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have bound (I : Finset V) (hi : Independent G I) : I.card ≤ 8 :=
    (show G.IsIndepSet I from fun _ ha _ hb _ => hi _ ha _ hb).card_le_indepNum.trans alpha
  have pz : (N z ∩ P).Nonempty := by
    by_contra no
    have ni (j) (ja : j ∈ A) : ¬ G.Adj z j := by
      intro e
      have zj := (G.mem_neighborFinset _ _).mpr e
      by_cases jp : j ∈ P
      · exact no ⟨j,mem_inter.mpr ⟨zj,jp⟩⟩
      · exact Finset.disjoint_left.mp dis zj (mem_sdiff.mpr ⟨ja,jp⟩)
    have ind : Independent G (insert z A) := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · exact G.loopless.irrefl _
      · exact ni _ hb
      · exact fun e => ni _ ha e.symm
      · exact ia _ ha _ hb
    have h := bound _ ind
    rw [card_insert_of_notMem za,size] at h
    omega
  refine ⟨z,za,pz,dis,?_⟩
  intro T
  have qT : Q ⊆ T := fun j h => mem_insert_of_mem (mem_sdiff.mpr
    ⟨(mem_sdiff.mp h).1,fun nz => Finset.disjoint_left.mp dis nz h⟩)
  have it : Independent G T := by
    intro a ha b hb
    rcases mem_insert.mp ha with az|aa <;> rcases mem_insert.mp hb with bz|bb
    · subst a; subst b; exact G.loopless.irrefl _
    · subst a; exact fun e => (mem_sdiff.mp bb).2 ((G.mem_neighborFinset _ _).mpr e)
    · subst b; exact fun e => (mem_sdiff.mp aa).2 ((G.mem_neighborFinset _ _).mpr e.symm)
    · exact ia _ (mem_sdiff.mp aa).1 _ (mem_sdiff.mp bb).1
  have qn : Q.Nonempty := card_pos.mp (by omega)
  have forced (y) (qy : Q ⊆ N y) (ne : y ≠ x) : N y = T := by
    have out {w} (wy : w ∈ N y) (wa : w ∉ A) : w = z := by
      apply mem_singleton.mp
      rw [← ez]
      refine mem_filter.mpr ⟨mem_compl.mpr wa,Finset.disjoint_left.mpr ?_⟩
      intro j jn jq
      exact neighbor_independent G sat.prop y w j wy (qy jq) ((G.mem_neighborFinset _ _).mp jn)
    obtain ⟨w,wy,wa⟩ := not_subset.mp (show ¬ N y ⊆ A from fun h => ne (unique y (equal_of_neighbor_subset G sat h)))
    have zy : z ∈ N y := out wy wa ▸ wy
    apply complete_to_independent G sat it
    · obtain ⟨j,hj⟩ := qn
      exact fun yt => it _ yt _ (qT hj) ((G.mem_neighborFinset _ _).mp (qy hj))
    · intro t ty
      by_cases ta : t ∈ A
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ta,fun h =>
          neighbor_independent G sat.prop y z t zy ty ((G.mem_neighborFinset _ _).mp h)⟩)
      · exact mem_insert.mpr (Or.inl (out ty ta))
  refine ⟨forced,?_⟩
  have haj := maximum_family G N Q 8 (fun j hj => (G.card_neighborFinset_eq_degree j).trans (full j hj))
    (fun j _ a ha b hb => neighbor_independent G sat.prop j a b ha hb) bound qn
  change 16 ≤ B.card + F.card at haj
  have subB : B ⊆ Aᶜ := by
    intro t bt
    obtain ⟨j,jq,tj⟩ := mem_biUnion.mp bt
    exact mem_compl.mpr fun at' => ia j (mem_sdiff.mp jq).1 t at' ((G.mem_neighborFinset _ _).mp tj)
  have outside : z ∉ B := by
    intro bz
    obtain ⟨j,jq,zj⟩ := mem_biUnion.mp bz
    exact Finset.disjoint_left.mp dis ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp zj).symm) jq
  have strict := card_lt_card ((Finset.ssubset_iff_of_subset subB).mpr ⟨z,mem_compl.mpr za,outside⟩)
  rw [card_compl,size,order] at strict
  have xF : x ∈ F := mem_filter.mpr ⟨mem_univ _,fun j hj =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hj).1).symm⟩
  have sub : F.erase x ⊆ univ.filter fun v => N v = T := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,forced v (fun j jq => ?_) (ne_of_mem_erase hv)⟩
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp (mem_of_mem_erase hv)).2 j jq)).symm
  have h := card_le_card sub
  rw [card_erase_of_mem xF] at h
  change 2 ≤ (univ.filter fun v => N v = T).card
  omega


/-- Two distinct low rows sharing both roots allow a cut with at most seventeen deletions. -/
theorem distinct_double_attachment_cut_85 (tri : G.CliqueFree 3) (order : Fintype.card V = 22)
    (mass : G.edgeFinset.card = 85) (cap : ∀ v, G.degree v ≤ 8)
    (floor : ∀ v, 7 ≤ G.degree v)
    {x z : V} (dx : G.degree x=8) (xz : x ≠ z) (za : z ∉ G.neighborFinset x)
    (P : Finset V) (common : G.neighborFinset x ∩ G.neighborFinset z = P) (two : P.card=2)
    (low : ∀ p ∈ P, G.degree p=7)
    (twins : 2 ≤ (univ.filter fun v => G.neighborFinset v = insert z (G.neighborFinset x \ P)).card)
    (a b : V) (ap : a∈P) (bp : b∈P) (different : G.neighborFinset b ≠ G.neighborFinset a) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Z := N z
  let Q := A \ P
  let U := (A ∪ Z)ᶜ \ {x,z}
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have sizeA : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have sizeZ : 7≤Z.card := (floor z).trans_eq (G.card_neighborFinset_eq_degree z).symm
  have inA : P⊆A := common ▸ inter_subset_left
  have inZ : P⊆Z := common ▸ inter_subset_right
  have six : Q.card=6 := by change (A\P).card=6; rw [card_sdiff_of_subset inA,sizeA,two]
  have sz : x ∉ Z := fun h => za (sym h)
  have loop (v) : v ∉ N v := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp h)
  have pair : ({x,z} : Finset V) ⊆ (A ∪ Z)ᶜ := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_compl.mpr fun m => (mem_union.mp m).elim (loop _) sz
    · exact mem_compl.mpr fun m => (mem_union.mp m).elim za (loop _)
  have sizeU : U.card≤7 := by
    have count := card_union_add_card_inter A Z
    change A∩Z=P at common
    rw [common,two,sizeA] at count
    change ((A∪Z)ᶜ \ {x,z}).card≤7
    rw [card_sdiff_of_subset pair,card_compl,order,card_pair xz]
    omega
  have um (v) : v ∈ U ↔ (v ∉ A ∧ v ∉ Z) ∧ (v ≠ x ∧ v ≠ z) := by
    simp [U,not_or]
  let H := univ.filter fun v => N v = insert z Q
  obtain ⟨Y,subY,sy⟩ := exists_subset_card_eq (show 2 ≤ H.card from twins)
  have ny {v} (vy : v ∈ Y) : N v=insert z Q := (mem_filter.mp (subY vy)).2
  have dy {v} (vy : v ∈ Y) : G.degree v = 7 := by
    rw [← G.card_neighborFinset_eq_degree]
    change (N v).card=7
    rw [ny vy,card_insert_of_notMem (fun h => za (mem_sdiff.mp h).1),six]
  have yz {v} (vy : v ∈ Y) : v ∈ Z := sym ((ny vy).symm ▸ mem_insert_self _ _)
  have dyA : Disjoint Y A := by
    apply Finset.disjoint_left.mpr
    intro v vy va
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by omega)
    have qv : q ∈ N v := (ny vy).symm ▸ mem_insert_of_mem hq
    exact neighbor_independent G tri x v q va (mem_sdiff.mp hq).1 ((G.mem_neighborFinset _ _).mp qv)
  let D := P ∪ Y
  have pd : Disjoint P Y := (dyA.mono_right inA).symm
  have sizeD : D.card=4 := by change (P∪Y).card=4; rw [card_union_of_disjoint pd,two,sy]
  have dlow (v) (m : v ∈ D) : G.degree v=7 := (mem_union.mp m).elim (low v) dy
  let δ (v : V) := 8-G.degree v
  have total := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun v _ => show δ v+G.degree v=8 from Nat.sub_add_cancel (cap v))
  simp only [sum_add_distrib,sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at total
  have exhausted : (∑ v∈D,δ v)=4 := by
    rw [sum_congr rfl (fun v hv => show δ v=1 by dsimp [δ]; rw [dlow v hv]),sum_const,Nat.nsmul_eq_mul,sizeD]
  have near {p} (pm : p ∈ P) : N p ⊆ insert x (insert z U) := by
    intro v vp
    by_cases vx : v=x
    · exact mem_insert.mpr (Or.inl vx)
    by_cases vz : v=z
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl vz))
    exact mem_insert_of_mem (mem_insert_of_mem ((um _).mpr
      ⟨⟨fun va => neighbor_independent G tri x p v (inA pm) va ((G.mem_neighborFinset _ _).mp vp),
        fun vz' => neighbor_independent G tri z p v (inZ pm) vz' ((G.mem_neighborFinset _ _).mp vp)⟩,vx,vz⟩))
  have miss (p) (pm : p ∈ P) : (U \ N p).card≤2 := by
    have add : (N p \ U) = {x,z} := by
      ext v
      constructor
      · intro h
        rcases mem_insert.mp (near pm (mem_sdiff.mp h).1) with v1|h1
        · exact mem_insert.mpr (Or.inl v1)
        rcases mem_insert.mp h1 with v2|h2
        · exact mem_insert_of_mem (mem_singleton.mpr v2)
        · exact False.elim ((mem_sdiff.mp h).2 h2)
      · intro h
        rcases mem_insert.mp h with vx|vz
        · subst v; exact mem_sdiff.mpr ⟨sym (inA pm),fun hu => ((um _).mp hu).2.1 rfl⟩
        · have eq := mem_singleton.mp vz; subst v
          exact mem_sdiff.mpr ⟨sym (inZ pm),fun hu => ((um _).mp hu).2.2 rfl⟩
    have c := card_sdiff_add_card_inter (N p) U
    have d := card_sdiff_add_card_inter U (N p)
    rw [add,card_pair xz,inter_comm] at c
    change _ = (G.neighborFinset p).card at c
    rw [G.card_neighborFinset_eq_degree,low p pm] at c
    omega
  obtain ⟨r,rb,ra⟩ := not_subset.mp (show ¬N b⊆N a by
    intro sub; exact different (eq_of_subset_of_card_le sub (by
      rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,low a ap,low b bp])))
  have rx : r≠x := fun h => ra (h ▸ sym (inA ap))
  have rz : r≠z := fun h => ra (h ▸ sym (inZ ap))
  have ru : r∈U := by
    rcases mem_insert.mp (near bp rb) with h|h
    · exact False.elim (rx h)
    · exact (mem_insert.mp h).resolve_left rz
  have limited : mask G (N a) r ⊆ U \ N b := by
    intro j hj
    obtain ⟨jr,ja⟩ := mem_inter.mp hj
    have nox : j ≠ x := fun e => ((um _).mp ru).1.1 (sym (e ▸ jr))
    have noz : j ≠ z := fun e => ((um _).mp ru).1.2 (sym (e ▸ jr))
    have ju : j ∈ U := by
      rcases mem_insert.mp (near ap ja) with jx|j1
      · exact False.elim (nox jx)
      rcases mem_insert.mp j1 with jz|u
      · exact False.elim (noz jz)
      · exact u
    exact mem_sdiff.mpr ⟨ju,fun jb => neighbor_independent G tri b r j rb jb ((G.mem_neighborFinset _ _).mp jr)⟩
  have rc := card_le_card limited
  have rlim := rc.trans (miss b bp)
  have ycost (y) (hy : y ∈ Y) : (mask G (N a) y).card ≤ 1 := by
    have sub : mask G (N a) y ⊆ {z} := by
      intro j hj
      obtain ⟨jy,ja⟩ := mem_inter.mp hj
      change j ∈ N y at jy
      rw [ny hy] at jy
      rcases mem_insert.mp jy with jz|jq
      · exact mem_singleton.mpr jz
      · exact False.elim (neighbor_independent G tri x a j (inA ap) (mem_sdiff.mp jq).1 ((G.mem_neighborFinset _ _).mp ja))
    exact (card_le_card sub).trans_eq (card_singleton _)
  have ry : r ∉ Y := fun h => ((um _).mp ru).1.2 (yz h)
  have yout {y} (hy : y∈Y) : y ∉ N a := fun h =>
    neighbor_independent G tri z a y (inZ ap) (yz hy) ((G.mem_neighborFinset _ _).mp h)
  have iy : Independent G (insert r Y) := by
    have anti (y) (hy : y ∈ Y) : ¬G.Adj y r := by
      intro e
      have m : r ∈ N y := (G.mem_neighborFinset _ _).mpr e
      rw [ny hy] at m
      exact (mem_insert.mp m).elim ((um _).mp ru).2.2 (fun q => ((um _).mp ru).1.1 (mem_sdiff.mp q).1)
    intro i hi j hj
    simp only [mem_insert] at hi hj
    rcases hi with rfl|hi <;> rcases hj with rfl|hj
    · exact G.loopless.irrefl _
    · exact fun e => anti _ hj e.symm
    · exact anti _ hi
    · exact neighbor_independent G tri z i j (yz hi) (yz hj)
  have sep : Disjoint (N a) (insert r Y) := Finset.disjoint_left.mpr fun j ja m =>
    (mem_insert.mp m).elim (fun e => ra (e ▸ ja)) (fun jy => yout jy ja)
  have cut := transfer G (N a) (insert r Y) sep
    (fun i hi j hj => neighbor_independent G tri a i j hi hj) iy
  let J := insert r (N a)
  have dj : Disjoint D J := by
    apply Finset.disjoint_left.mpr; intro w hw wj
    rcases mem_union.mp hw with wp|wy
    · rcases mem_insert.mp wj with wr|wa
      · exact ((um _).mp ru).1.1 (wr ▸ inA wp)
      · exact neighbor_independent G tri x a w (inA ap) (inA wp) ((G.mem_neighborFinset _ _).mp wa)
    · exact (mem_insert.mp wj).elim (fun wr => ry (wr ▸ wy)) (yout wy)
  have budget := sum_le_sum_of_subset (f:=δ) (subset_univ (D∪J))
  rw [sum_union dj,exhausted] at budget
  have six : (∑ i,δ i)=6 := by omega
  rw [six] at budget
  have sumJ := sum_congr (s₁:=J) rfl (fun i _ => show δ i+G.degree i=8 from Nat.sub_add_cancel (cap i))
  have js : J.card=8 := by change (insert r (G.neighborFinset a)).card=8; rw [card_insert_of_notMem ra,G.card_neighborFinset_eq_degree,low a ap]
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,js] at sumJ
  have weight : 62≤G.degree r+∑ i∈N a,G.degree i := by
    have ew : (∑ i∈J,G.degree i)=G.degree r+∑ i∈N a,G.degree i := sum_insert ra
    rw [ew] at sumJ; omega
  have yc := sum_le_sum ycost
  rw [sum_const,Nat.nsmul_eq_mul,sy] at yc
  rw [sum_insert ry,sum_insert ry,sum_congr (s₁:=Y) rfl (fun j hj => dy hj),
    sum_const,Nat.nsmul_eq_mul,sy,mass] at cut
  exact bad ⟨fun v => decide (v ∈ N a ∪ insert r Y),by omega⟩

open private mono loss_by_sides from AdjacentNine

private theorem even_loss (f : V → Bool) : 2 ∣ lossOn G univ f := by
  classical
  let B := univ.filter fun x => f x=true
  have e : f=(fun x => decide (x∈B)) := by funext x; cases h : f x <;> simp [B,h]
  rw [e,loss_by_sides]
  change 2 ∣ (∑ i∈B,(G.neighborFinset i∩B).card)+∑ i∈Bᶜ,(G.neighborFinset i∩Bᶜ).card
  have volume (S : Finset V) : (∑ i∈S,(G.neighborFinset i∩S).card)=2*(G.induce (S : Set V)).edgeFinset.card := FiveHighParts.induced_volume G S
  rw [volume,volume]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

private def bits : Fin 4 → Bool × Bool := ![(false,false),(true,false),(false,true),(true,true)]

/-- Four labels cut all edges between the two parts if an edge across the
parts joins equal labels and an edge inside a part joins different labels.
Across three Boolean colourings every internal edge is lost exactly once. -/
private theorem average_four (D : Finset V) (f : V → Fin 4)
    (internalD : ∀ x∈D,∀ y∈D,G.Adj x y → f x≠f y)
    (internalC : ∀ x∈Dᶜ,∀ y∈Dᶜ,G.Adj x y → f x≠f y)
    (bridge : ∀ x∈D,∀ y∈Dᶜ,G.Adj x y → f x=f y)
    (bound : lossOn G univ (fun x => decide (x∈D))≤106) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let val (b t : Bool) (v w : Bool) := if xor b v = xor t w then (1 : ℕ) else 0
  have table : ∀ i j : Fin 4,∀ b t : Bool,(i=j ↔ b≠t) →
      val b t (bits i).1 (bits j).1 + val b t (bits i).2 (bits j).2 +
      val b t (xor (bits i).1 (bits i).2) (xor (bits j).1 (bits j).2) = (if b=t then 1 else 0) := by decide
  let b (x : V) := decide (x∈D)
  let c (x : V) := xor (b x) (bits (f x)).1
  let d (x : V) := xor (b x) (bits (f x)).2
  let e (x : V) := xor (b x) (xor (bits (f x)).1 (bits (f x)).2)
  have row (x y : V) : mono G c x y+mono G d x y+mono G e x y=mono G b x y := by
    by_cases adj : G.Adj x y
    · have eq : f x=f y ↔ b x≠b y := by
        by_cases hx : x∈D <;> by_cases hy : y∈D
        · simp [b,hx,hy,internalD x hx y hy adj]
        · simp [b,hx,hy,bridge x hx y (mem_compl.mpr hy) adj]
        · simp [b,hx,hy,(bridge y hy x (mem_compl.mpr hx) adj.symm).symm]
        · simp [b,hx,hy,internalC x (mem_compl.mpr hx) y (mem_compl.mpr hy) adj]
      simpa only [mono,adj,true_and,c,d,e,val] using table (f x) (f y) (b x) (b y) eq
    · simp [mono,adj]
  have tot := congrArg (fun h : V → V → ℕ => ∑ x, ∑ y,h x y) (funext fun x => funext fun y => row x y)
  simp only [sum_add_distrib] at tot
  change lossOn G univ c+lossOn G univ d+lossOn G univ e=lossOn G univ b at tot
  change lossOn G univ b≤106 at bound
  by_contra! bad
  obtain ⟨k,hk⟩ := even_loss G c; obtain ⟨l,hl⟩ := even_loss G d; obtain ⟨m,hm⟩ := even_loss G e
  have h1 := bad c; have h2 := bad d; have h3 := bad e; omega

private theorem base_bound (D : Finset V) (mass : G.edgeFinset.card=85)
    (cross : 32≤∑ x∈D,(mask G Dᶜ x).card) : lossOn G univ (fun x => decide (x∈D))≤106 := by
  rw [loss_by_sides]
  have vol := volume_union G D Dᶜ disjoint_compl_right
  rw [union_compl,internal_sum G Dᶜ D] at vol
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at vol ⊢ cross
  omega


/-- An exterior degree-eight vertex adjacent to both deficient neighbours gives a cut. -/
theorem high_double_attachment_cut_85 (tri : G.CliqueFree 3) (order : Fintype.card V = 22)
    (mass : G.edgeFinset.card = 85) (cap : ∀ v, G.degree v ≤ 8)
    (floor : ∀ v, 7 ≤ G.degree v)
    {x z : V} (dx : G.degree x=8) (dz : G.degree z=8) (xz : x ≠ z) (za : z ∉ G.neighborFinset x)
    (P : Finset V) (common : G.neighborFinset x ∩ G.neighborFinset z = P) (two : P.card=2)
    (low : ∀ p ∈ P, G.degree p=7)
    (twins : 2 ≤ (univ.filter fun v => G.neighborFinset v = insert z (G.neighborFinset x \ P)).card)
    : ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Z := N z
  let Q := A \ P
  let U := (A ∪ Z)ᶜ \ {x,z}
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have sizeA : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have sizeZ : Z.card=8 := (G.card_neighborFinset_eq_degree z).trans dz
  have inA : P⊆A := common ▸ inter_subset_left
  have inZ : P⊆Z := common ▸ inter_subset_right
  have six : Q.card=6 := by change (A\P).card=6; rw [card_sdiff_of_subset inA,sizeA,two]
  have sz : x ∉ Z := fun h => za (sym h)
  have loop (v) : v ∉ N v := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp h)
  have pair : ({x,z} : Finset V) ⊆ (A ∪ Z)ᶜ := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_compl.mpr fun m => (mem_union.mp m).elim (loop _) sz
    · exact mem_compl.mpr fun m => (mem_union.mp m).elim za (loop _)
  have sizeU : U.card=6 := by
    have count := card_union_add_card_inter A Z
    change A∩Z=P at common
    rw [common,two,sizeA] at count
    change ((A∪Z)ᶜ \ {x,z}).card=6
    rw [card_sdiff_of_subset pair,card_compl,order,card_pair xz]
    omega
  have um (v) : v ∈ U ↔ (v ∉ A ∧ v ∉ Z) ∧ (v ≠ x ∧ v ≠ z) := by
    simp [U,not_or]
  let H := univ.filter fun v => N v = insert z Q
  obtain ⟨Y,subY,sy⟩ := exists_subset_card_eq (show 2 ≤ H.card from twins)
  have ny {v} (vy : v ∈ Y) : N v=insert z Q := (mem_filter.mp (subY vy)).2
  have dy {v} (vy : v ∈ Y) : G.degree v = 7 := by
    rw [← G.card_neighborFinset_eq_degree]
    change (N v).card=7
    rw [ny vy,card_insert_of_notMem (fun h => za (mem_sdiff.mp h).1),six]
  have yz {v} (vy : v ∈ Y) : v ∈ Z := sym ((ny vy).symm ▸ mem_insert_self _ _)
  have dyA : Disjoint Y A := by
    apply Finset.disjoint_left.mpr
    intro v vy va
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by omega)
    have qv : q ∈ N v := (ny vy).symm ▸ mem_insert_of_mem hq
    exact neighbor_independent G tri x v q va (mem_sdiff.mp hq).1 ((G.mem_neighborFinset _ _).mp qv)
  let K := P ∪ Y
  have pd : Disjoint P Y := (dyA.mono_right inA).symm
  have sizeK : K.card=4 := by change (P∪Y).card=4; rw [card_union_of_disjoint pd,two,sy]
  have near {p} (pm : p ∈ P) : N p ⊆ insert x (insert z U) := by
    intro v vp
    by_cases vx : v=x
    · exact mem_insert.mpr (Or.inl vx)
    by_cases vz : v=z
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl vz))
    exact mem_insert_of_mem (mem_insert_of_mem ((um _).mpr
      ⟨⟨fun va => neighbor_independent G tri x p v (inA pm) va ((G.mem_neighborFinset _ _).mp vp),
        fun vz' => neighbor_independent G tri z p v (inZ pm) vz' ((G.mem_neighborFinset _ _).mp vp)⟩,vx,vz⟩))
  have miss (p) (pm : p ∈ P) : (U \ N p).card=1 := by
    have add : (N p \ U) = {x,z} := by
      ext v
      constructor
      · intro h
        rcases mem_insert.mp (near pm (mem_sdiff.mp h).1) with v1|h1
        · exact mem_insert.mpr (Or.inl v1)
        rcases mem_insert.mp h1 with v2|h2
        · exact mem_insert_of_mem (mem_singleton.mpr v2)
        · exact False.elim ((mem_sdiff.mp h).2 h2)
      · intro h
        rcases mem_insert.mp h with vx|vz
        · subst v; exact mem_sdiff.mpr ⟨sym (inA pm),fun hu => ((um _).mp hu).2.1 rfl⟩
        · have eq := mem_singleton.mp vz; subst v
          exact mem_sdiff.mpr ⟨sym (inZ pm),fun hu => ((um _).mp hu).2.2 rfl⟩
    have c := card_sdiff_add_card_inter (N p) U
    have d := card_sdiff_add_card_inter U (N p)
    rw [add,card_pair xz,inter_comm] at c
    change _ = (G.neighborFinset p).card at c
    rw [G.card_neighborFinset_eq_degree,low p pm] at c
    omega
  obtain ⟨p,pm⟩ := card_pos.mp (show 0<P.card by omega)
  have same (j) (jp : j∈P) : N j=N p := by
    by_contra different
    exact bad (distinct_double_attachment_cut_85 G tri order mass cap floor dx xz za P common two low twins p j pm jp different)
  let W := N p
  let D := insert x (insert z K)
  have memD (w) : w∈D ↔ w=x ∨ w=z ∨ w∈P ∨ w∈Y := by simp only [D,K,mem_insert,mem_union]
  have xp : x∉P := fun h => loop x (inA h)
  have zp : z∉P := fun h => loop z (inZ h)
  have xy : x∉Y := fun h => sz (yz h)
  have zy : z∉Y := fun h => loop z (yz h)
  have xk : x∉K := fun h => (mem_union.mp h).elim xp xy
  have zk : z∉K := fun h => (mem_union.mp h).elim zp zy
  have noA {w} (ww : w∈W) : w∉A := fun wa =>
    neighbor_independent G tri x p w (inA pm) wa ((G.mem_neighborFinset _ _).mp ww)
  have noZ {w} (ww : w∈W) : w∉Z := fun wz =>
    neighbor_independent G tri z p w (inZ pm) wz ((G.mem_neighborFinset _ _).mp ww)
  have qout {w} (wq : w∈Q) : w∈Dᶜ := by
    obtain ⟨wa,wp⟩ := mem_sdiff.mp wq
    apply mem_compl.mpr; intro h
    rcases (memD _).mp h with e|e|h|h
    · subst w; exact loop x wa
    · subst w; exact za wa
    · exact wp h
    · exact Finset.disjoint_left.mp dyA h wa
  let inner (w : V) : Fin 4 := if w∈P then 1 else if w=z then 2 else 0
  let outer (w : V) : Fin 4 := if w∈A then 0 else if w∈W then 1 else if w∈Z then 2 else 3
  let f (w : V) := if w∈D then inner w else outer w
  have eqX : inner x=0 := by simp [inner,xp,xz]
  have eqZ : inner z=2 := by simp [inner,zp]
  have eqY (j) (yj : j∈Y) : inner j=0 := by
    have np : j∉P := fun jp => Finset.disjoint_left.mp pd jp yj
    have nz : j≠z := fun e => zy (e ▸ yj)
    simp [inner,np,nz]
  have eqP (j) (jp : j∈P) : inner j=1 := by simp [inner,jp]
  have sameD (a) (ad : a∈D) (b) (bd : b∈D) (ab : G.Adj a b) : f a≠f b := by
    simp only [f,if_pos ad,if_pos bd]
    have independentX (j) (y : j∈Y) : ¬G.Adj x j := fun h =>
      Finset.disjoint_left.mp dyA y ((G.mem_neighborFinset _ _).mpr h)
    rcases (memD a).mp ad with rfl|rfl|ap|ay <;> rcases (memD b).mp bd with rfl|rfl|bp|by'
    · exact False.elim (G.loopless.irrefl _ ab)
    · rw [eqX,eqZ]; decide
    · rw [eqX,eqP _ bp]; decide
    · exact False.elim (independentX _ by' ab)
    · rw [eqZ,eqX]; decide
    · exact False.elim (G.loopless.irrefl _ ab)
    · rw [eqZ,eqP _ bp]; decide
    · rw [eqZ,eqY _ by']; decide
    · rw [eqP _ ap,eqX]; decide
    · rw [eqP _ ap,eqZ]; decide
    · exact False.elim (neighbor_independent G tri x _ _ (inA ap) (inA bp) ab)
    · rw [eqP _ ap,eqY _ by']; decide
    · exact False.elim (independentX _ ay ab.symm)
    · rw [eqY _ ay,eqZ]; decide
    · rw [eqY _ ay,eqP _ bp]; decide
    · exact False.elim (neighbor_independent G tri z _ _ (yz ay) (yz by') ab)
  have remain {w} (wc : w∈Dᶜ) (a : w∉A) (b : w∉W) (c : w∉Z) : w∈U\N p := by
    have wd := mem_compl.mp wc
    apply mem_sdiff.mpr; refine ⟨(um _).mpr ⟨⟨a,c⟩,?_,?_⟩,b⟩
    · exact fun e => wd ((memD _).mpr (.inl e))
    · exact fun e => wd ((memD _).mpr (.inr (.inl e)))
  have sameC (a) (ac : a∈Dᶜ) (b) (bc : b∈Dᶜ) (ab : G.Adj a b) : f a≠f b := by
    simp only [f,if_neg (mem_compl.mp ac),if_neg (mem_compl.mp bc)]
    have ia := neighbor_independent G tri x a b
    have iw := neighbor_independent G tri p a b
    have iz := neighbor_independent G tri z a b
    have last (ma : a∈U\N p) (mb : b∈U\N p) : False := by
      have eq := card_eq_one.mp (miss p pm)
      obtain ⟨r,hr⟩ := eq
      exact ab.ne ((mem_singleton.mp (hr ▸ ma)).trans (mem_singleton.mp (hr ▸ mb)).symm)
    dsimp only [outer]
    split_ifs
    all_goals first
      | decide
      | exact False.elim (ia (by assumption) (by assumption) ab)
      | exact False.elim (iw (by assumption) (by assumption) ab)
      | exact False.elim (iz (by assumption) (by assumption) ab)
      | exact False.elim (last (remain ac (by assumption) (by assumption) (by assumption))
          (remain bc (by assumption) (by assumption) (by assumption)))
  have bridges (a) (ad : a∈D) (b) (bc : b∈Dᶜ) (ab : G.Adj a b) : f a=f b := by
    have bm := (G.mem_neighborFinset _ _).mpr ab
    have bp : b∉P := fun h => mem_compl.mp bc ((memD _).mpr (.inr (.inr (.inl h))))
    have bz : b≠z := fun h => mem_compl.mp bc ((memD _).mpr (.inr (.inl h)))
    simp only [f,if_pos ad,if_neg (mem_compl.mp bc)]
    rcases (memD a).mp ad with rfl|rfl|aj|yj
    · exact eqX.trans (if_pos (show b∈A from bm)).symm
    · have bz' : b∈Z := bm
      have ba : b∉A := fun h => bp (common ▸ mem_inter.mpr ⟨h,bz'⟩)
      have bw : b∉W := fun h => noZ h bz'
      simp [eqZ,outer,ba,bw,bz']
    · have bw : b∈W := by change b∈N p; rw [← same a aj]; exact bm
      simp [eqP _ aj,outer,noA bw,bw]
    · have nq : b∈Q := (mem_insert.mp (ny yj ▸ bm)).resolve_left bz
      simp [eqY _ yj,outer,(mem_sdiff.mp nq).1]
  have subWY (w) (h : w∈W\{x,z}) : w∈Dᶜ := by
    obtain ⟨ww,n⟩ := mem_sdiff.mp h
    apply mem_compl.mpr; intro wd
    rcases (memD w).mp wd with e|e|wp|wy
    · exact n (mem_insert.mpr (.inl e))
    · exact n (mem_insert.mpr (.inr (mem_singleton.mpr e)))
    · exact noA ww (inA wp)
    · exact noZ ww (yz wy)
  have degP (j) (jp : j∈P) : 5≤(mask G Dᶜ j).card := by
    have sub : W\{x,z}⊆mask G Dᶜ j := by
      intro w hw
      refine mem_inter.mpr ⟨?_,subWY w hw⟩
      change w∈N j; rw [same j jp]; exact (mem_sdiff.mp hw).1
    have c := card_le_card sub
    have inW : ({x,z} : Finset V)⊆W := insert_subset (sym (inA pm)) (singleton_subset_iff.mpr (sym (inZ pm)))
    rw [card_sdiff_of_subset inW,card_pair xz] at c
    have ws : W.card=7 := (G.card_neighborFinset_eq_degree p).trans (low p pm)
    omega
  have crossQ (j) (qj : Q⊆N j) : 6≤(mask G Dᶜ j).card := six ▸ card_le_card
    (show Q⊆mask G Dᶜ j from fun _ h => mem_inter.mpr ⟨qj h,qout h⟩)
  have degZ : 4≤(mask G Dᶜ z).card := by
    have kz : K⊆Z := union_subset inZ (fun _ hy => yz hy)
    have sub : Z\K⊆mask G Dᶜ z := by
      intro w hw; obtain ⟨wz,n⟩ := mem_sdiff.mp hw
      refine mem_inter.mpr ⟨wz,mem_compl.mpr ?_⟩; intro wd
      rcases (memD _).mp wd with e|e|hp|hy
      · exact sz (e ▸ wz)
      · subst w; exact loop z wz
      · exact n (mem_union_left _ hp)
      · exact n (mem_union_right _ hy)
    have c := card_le_card sub; rw [card_sdiff_of_subset kz,sizeZ,sizeK] at c; exact c
  apply bad
  apply average_four G D f sameD sameC bridges (base_bound G D mass ?_)
  have xb := crossQ x sdiff_subset
  have yb := sum_le_sum (s:=Y) (fun j (hj : j∈Y) => crossQ j (fun w hw => (ny hj).symm ▸ mem_insert_of_mem hw))
  have pb := sum_le_sum degP
  rw [sum_const,Nat.nsmul_eq_mul,sy] at yb
  rw [sum_const,Nat.nsmul_eq_mul,two] at pb
  change 32≤∑ j∈insert x (insert z K),(mask G Dᶜ j).card
  rw [sum_insert (show x∉insert z K by simp [xz,xk]),sum_insert zk,show K=P∪Y from rfl,sum_union pd]
  omega

/-- The unique exterior extension has degree seven and meets at least one
of the two degree-seven neighbours of the root. -/
theorem deficient_exchange_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v, G.degree v ≤ 8)
    (floor : ∀ v, 7 ≤ G.degree v) {x : V} (dx : G.degree x=8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (two : P.card=2)
    (low : ∀ l ∈ P, G.degree l=7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j=8)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := G.neighborFinset x
    let Q := A \ P
    ∃ z ∉ A, G.degree z=7 ∧ (G.neighborFinset z ∩ P).Nonempty ∧
      Disjoint (G.neighborFinset z) Q ∧
      let T := insert z (A \ G.neighborFinset z)
      (∀ y, Q ⊆ G.neighborFinset y → y ≠ x → G.neighborFinset y=T) ∧
      2 ≤ (univ.filter fun y => G.neighborFinset y=T).card := by
  classical
  intro A Q
  let N (v : V) := G.neighborFinset v
  obtain ⟨z,za,meet,dis,forced,many⟩ :=
    exchange_class_85 G sat order mass cap floor dx unique P inside two low full bad
  refine ⟨z,za,?_,meet,dis,forced,many⟩
  by_contra nz
  have dz : G.degree z=8 := by have a := floor z; have b := cap z; omega
  have size : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have six : Q.card=6 := by change (A\P).card=6; rw [card_sdiff_of_subset inside,size,two]
  have c : N z ∩ A = N z ∩ P := by
    apply Subset.antisymm
    · intro j h
      refine mem_inter.mpr ⟨(mem_inter.mp h).1,?_⟩
      by_contra jp
      exact Finset.disjoint_left.mp dis (mem_inter.mp h).1 (mem_sdiff.mpr ⟨(mem_inter.mp h).2,jp⟩)
    · exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,inside (mem_inter.mp h).2⟩
  by_cases all : N z ∩ P=P
  · have eq : A∩N z=P := (inter_comm A (N z)).trans (c.trans all)
    have xz : x≠z := by
      intro e
      obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by omega)
      exact Finset.disjoint_left.mp dis (e ▸ (mem_sdiff.mp hq).1) hq
    have diff : A\N z=A\P := by
      ext j
      simp only [mem_sdiff]
      constructor
      · rintro ⟨ja,jn⟩
        exact ⟨ja,fun jp => jn (mem_inter.mp (eq.symm ▸ jp)).2⟩
      · rintro ⟨ja,jp⟩
        exact ⟨ja,fun jn => jp (eq ▸ mem_inter.mpr ⟨ja,jn⟩)⟩
    change 2≤(univ.filter fun v => N v = insert z (A\N z)).card at many
    rw [diff] at many
    exact bad (high_double_attachment_cut_85 G sat.prop order mass cap floor dx dz xz za P eq two low many)
  · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,all⟩)
    change (N z ∩ P).card < P.card at lt
    have small : (mask G A z).card≤1 := by change (N z ∩ A).card≤1; rw [c]; omega
    have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
    have iz : Independent G {z} := fun a ha b hb => by
      rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.loopless.irrefl _
    have dzA : Disjoint A {z} := Finset.disjoint_left.mpr fun a ha hz => za (mem_singleton.mp hz ▸ ha)
    have weight : (∑ j ∈ A, G.degree j)=62 := by
      have split := sum_sdiff inside (f:=fun j => G.degree j)
      rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at split
      simp only [sum_const,Nat.nsmul_eq_mul,two] at split
      change Q.card * 8 + 2 * 7 = ∑ j ∈ A, G.degree j at split
      omega
    have cut := transfer G A {z} dzA ia iz
    simp only [sum_singleton,dz,mass,weight] at cut
    exact bad ⟨fun v => decide (v∈A∪{z}),by omega⟩

/-- If the degree-seven vertices are independent, every singleton
degree-eight neighbourhood has at least three degree-seven neighbours
in an obstruction to the seventeen-deletion cut. -/
theorem independent_seven_three_neighbors_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v, G.degree v ≤ 8)
    (floor : ∀ v, 7 ≤ G.degree v)
    (separate : ∀ a b, G.degree a=7 → G.degree b=7 → ¬G.Adj a b)
    (x : V) (dx : G.degree x=8) (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    3 ≤ ((G.neighborFinset x).filter fun v => G.degree v=7).card := by
  classical
  let P := (G.neighborFinset x).filter fun v => G.degree v=7
  change 3≤P.card
  by_contra h
  have lb := Paired85.singleton_seven_neighbors_85 G sat order mass cap floor x dx unique bad
  change 2≤P.card at lb
  have two : P.card=2 := by omega
  have inside : P⊆G.neighborFinset x := filter_subset _ _
  have low (l) (lp : l∈P) : G.degree l=7 := (mem_filter.mp lp).2
  have full (j) (jq : j∈G.neighborFinset x\P) : G.degree j=8 := by
    obtain ⟨ja,jp⟩ := mem_sdiff.mp jq
    have n : G.degree j≠7 := fun d => jp (mem_filter.mpr ⟨ja,d⟩)
    have a := floor j; have b := cap j; omega
  obtain ⟨z,_,dz,⟨p,hp⟩,_⟩ := deficient_exchange_85 G sat order mass cap floor dx unique P inside two low full bad
  obtain ⟨pz,pp⟩ := mem_inter.mp hp
  exact separate z p dz (low p pp) ((G.mem_neighborFinset _ _).mp pz)

#print axioms unique_extension_85
#print axioms exchange_class_85
#print axioms distinct_double_attachment_cut_85
#print axioms high_double_attachment_cut_85
#print axioms deficient_exchange_85
#print axioms independent_seven_three_neighbors_85
end Erdos23AdjacentNine.Singleton85
