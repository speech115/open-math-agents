import FivePair85

/-! A single exterior vertex avoiding the five full neighbours of a singleton root. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveOne85
open private Independent mask mask_add mask_disjoint neighbor_independent maximum_family
  equal_of_neighbor_subset complete_to_independent internal_sum volume_union independent_zero
  transfer loss_by_sides orient_bipartite_blocks from AdjacentNine
open private ind_union from FiveAvoid85
open private stable from Residual85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Two low common neighbours and two copies of the exchanged neighbourhood
suffice, without degree restrictions on the six other neighbours of x. -/
theorem two_attachment_cut_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8) (floor : ∀ v,7≤G.degree v)
    (x z : V) (dx : G.degree x=8) (xz : x≠z) (za : z∉G.neighborFinset x)
    (K : Finset V) (common : G.neighborFinset z∩G.neighborFinset x=K) (two : K.card=2)
    (low : ∀ p∈K,G.degree p=7)
    (many : 2≤(univ.filter fun y => G.neighborFinset y=insert z (G.neighborFinset x\K)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  have symm := (inter_comm (G.neighborFinset x) (G.neighborFinset z)).trans common
  by_cases high : G.degree z=8
  · exact Singleton85.high_double_attachment_cut_85 G tri order mass cap floor dx high xz za K symm two low many
  have dz : G.degree z=7 := by have := floor z; have := cap z; omega
  by_cases same : ∀ a∈K,∀ b∈K,G.neighborFinset a=G.neighborFinset b
  · exact Double85.double_attachment_general_cut_85 G tri order mass cap floor x z dx dz za K common two low same many
  push Not at same
  obtain ⟨a,ha,b,hb,ne⟩ := same
  exact Singleton85.distinct_double_attachment_cut_85 G tri order mass cap floor dx xz za K symm two low many b a hb ha ne

#print axioms two_attachment_cut_85

private theorem exchange (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (full : ∀ j∈G.neighborFinset x\P,G.degree j=8) (z : V)
    (ez : ((G.neighborFinset x)ᶜ.filter fun v => Disjoint (G.neighborFinset v) (G.neighborFinset x\P))={z})
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let T := insert z (A\G.neighborFinset z)
    (∀ y,A\P⊆G.neighborFinset y → y≠x → G.neighborFinset y=T) ∧
      2≤(univ.filter fun y => G.neighborFinset y=T).card := by
  classical
  intro A T'
  let N (v : V) := G.neighborFinset v
  let Q := A\P
  let E := Aᶜ.filter fun z => Disjoint (N z) Q
  let B := Q.biUnion N
  let F := univ.filter fun v => ∀ j ∈ Q, v ∈ N j
  change E={z} at ez
  have zm : z ∈ E := ez ▸ mem_singleton_self _
  have za : z ∉ A := mem_compl.mp (mem_filter.mp zm).1
  have dis : Disjoint (N z) Q := (mem_filter.mp zm).2
  have size : A.card = 8 := (G.card_neighborFinset_eq_degree _).trans dx
  have five : Q.card = 5 := by change (A\P).card=5; rw [card_sdiff_of_subset inside,size,three]
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have bound (I : Finset V) (hi : Independent G I) : I.card ≤ 8 :=
    (show G.IsIndepSet I from fun _ ha _ hb _ => hi _ ha _ hb).card_le_indepNum.trans alpha
  let T := insert z (A \ N z)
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

/-- A unique exterior vertex avoiding the five full neighbours meets the root
neighbourhood in one low vertex. Exactly two vertices have the exchanged row. -/
theorem single_exterior_trace_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (z : V) (ez : ((G.neighborFinset x)ᶜ.filter fun v => Disjoint (G.neighborFinset v) (G.neighborFinset x\P))={z})
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    ∃ a∈P, G.neighborFinset z∩A={a} ∧
      let T := insert z (A.erase a)
      (∀ y,A\P⊆G.neighborFinset y → y≠x → G.neighborFinset y=T) ∧
      (univ.filter fun y => G.neighborFinset y=T).card=2 := by
  classical
  intro A
  let N (v : V) := G.neighborFinset v
  let K := N z∩A
  let Q := A\P
  have zm : z∈(Aᶜ.filter fun v => Disjoint (N v) Q) := ez ▸ mem_singleton_self _
  have za : z∉A := mem_compl.mp (mem_filter.mp zm).1
  have dis := (mem_filter.mp zm).2
  have kp : K⊆P := by
    intro v hv
    by_contra np
    exact Finset.disjoint_left.mp dis (mem_inter.mp hv).1 (mem_sdiff.mpr ⟨(mem_inter.mp hv).2,np⟩)
  have size : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have xz : x≠z := by
    intro h
    have ak : A⊆K := fun _ ma => mem_inter.mpr ⟨h ▸ ma,ma⟩
    have := card_le_card (ak.trans kp)
    omega
  obtain ⟨forced,many⟩ := exchange G sat order mass cap x dx unique P inside three full z ez bad
  have diff : A\N z=A\K := by
    ext j
    simp only [K,mem_sdiff,mem_inter]
    tauto
  let Y := univ.filter fun y => N y=insert z (A\K)
  change 2≤(univ.filter fun y => N y=insert z (A\N z)).card at many
  rw [diff] at many
  change 2≤Y.card at many
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<Y.card by omega)
  have ct := congrArg Finset.card (mem_filter.mp hy).2
  have notin : z∉A\K := fun h => za (mem_sdiff.mp h).1
  change (G.neighborFinset y).card=(insert z (A\K)).card at ct
  rw [G.card_neighborFinset_eq_degree,card_insert_of_notMem notin,
    card_sdiff_of_subset (show K⊆A from inter_subset_right),size] at ct
  have upper := cap y
  have lower := floor y
  have one : K.card=1 := by
    have two : K.card≠2 := fun h => bad (two_attachment_cut_85 G sat.prop order mass cap floor x z dx xz za K rfl h
      (fun p m => low p (kp m)) many)
    omega
  obtain ⟨a,form⟩ := card_eq_one.mp one
  have ak : a∈K := form ▸ mem_singleton_self _
  have ap := kp ak
  have ax : a∈A := inside ap
  have az : a∈N z := (mem_inter.mp ak).1
  have erase : A\K=A.erase a := by ext j; simp [form,mem_erase,and_comm]
  let T := insert z (A.erase a)
  have row {v} (m : v∈Y) : N v=T := ((mem_filter.mp m).2).trans (congrArg (insert z) erase)
  have sym {v w : V} (h : v∈N w) : w∈N v := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have yz {v} (m : v∈Y) : v∈N z := sym ((row m).symm ▸ mem_insert_self z (A.erase a))
  let U := (N a).erase z
  have indep : Independent G (U∪Y) := by
    apply ind_union
    · exact fun i hi j hj => neighbor_independent G sat.prop a i j (mem_of_mem_erase hi) (mem_of_mem_erase hj)
    · exact fun i hi j hj => neighbor_independent G sat.prop z i j (yz hi) (yz hj)
    · intro i hi j hj e
      have ij : i∈N j := (G.mem_neighborFinset _ _).mpr e.symm
      have am := mem_of_mem_erase hi
      rw [row hj] at ij
      rcases mem_insert.mp ij with eq|m
      · exact (ne_of_mem_erase hi) eq
      · exact neighbor_independent G sat.prop x a i ax (mem_of_mem_erase m) ((G.mem_neighborFinset _ _).mp am)
  have sep : Disjoint U Y := Finset.disjoint_left.mpr fun v vu vy =>
    neighbor_independent G sat.prop z a v az (yz vy) ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase vu))
  have b := (show G.IsIndepSet ((U∪Y : Finset V) : Set V) from fun _ ha _ hb _ => indep _ ha _ hb).card_le_indepNum
  have uc : U.card=6 := by
    change ((G.neighborFinset a).erase z).card=6
    rw [card_erase_of_mem (sym az),G.card_neighborFinset_eq_degree,low a ap]
  rw [Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad,card_union_of_disjoint sep,uc] at b
  refine ⟨a,ap,form,fun v h ne => (forced v h ne).trans (congrArg (insert z) (diff.trans erase)),?_⟩
  have eY : Y=(univ.filter fun v => N v=T) := by simp only [Y,T,erase]
  change (univ.filter fun v => N v=T).card=2
  rw [←eY]
  omega

#print axioms single_exterior_trace_85

/-- A unique exterior vertex of degree eight gives a seventeen-edge cut. -/
theorem high_single_exterior_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (three : P.card=3)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (z : V) (ez : ((G.neighborFinset x)ᶜ.filter fun v => Disjoint (G.neighborFinset v) (G.neighborFinset x\P))={z})
    (dz : G.degree z=8) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A \ P
  have zm : z∈(Aᶜ.filter fun v => Disjoint (N v) Q) := ez ▸ mem_singleton_self _
  have za := mem_compl.mp (mem_filter.mp zm).1
  obtain ⟨a,ap,common,_,sy⟩ := single_exterior_trace_85 G sat order mass cap floor x dx unique P inside three low full z ez bad
  let Y := univ.filter fun y => N y = insert z (A.erase a)
  let C := insert x Y
  let U := N a \ {x,z}
  let W := N z \ insert a Y
  let H := U ∪ C
  let S := A ∪ {z}
  change Y.card=2 at sy
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have loop (v) : v ∉ N v := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp h)
  have ni (v) : Independent G (N v) := fun i hi j hj => neighbor_independent G sat.prop v i j hi hj
  have ia : Independent G A := ni x
  have ax := inside ap
  have az : a ∈ N z := (mem_inter.mp (common.symm ▸ mem_singleton_self a)).1
  have xz : x ≠ z := by
    intro e
    have h : N z ∩ A = A := by change N z ∩ N x = N x; simp only [←e,inter_self]
    have ct := congrArg Finset.card (h.symm.trans common)
    rw [card_singleton] at ct
    change (G.neighborFinset x).card=1 at ct
    rw [G.card_neighborFinset_eq_degree,dx] at ct; omega
  have ny {y} (m : y ∈ Y) : N y=insert z (A.erase a) := (mem_filter.mp m).2
  have yz {y} (m : y ∈ Y) : y ∈ N z := sym ((ny m).symm ▸ mem_insert_self _ _)
  have noY : a ∉ Y := by
    intro h
    have n := congrArg Finset.card (ny h)
    rw [card_insert_of_notMem (fun j => za (mem_of_mem_erase j)),card_erase_of_mem ax] at n
    change (G.neighborFinset a).card = (G.neighborFinset x).card - 1 + 1 at n
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dx,low a ap] at n; omega
  have yiA {y} (hy : y ∈ Y) : y ∉ A := by
    intro ya
    exact noY ((mem_singleton.mp (common ▸ mem_inter.mpr ⟨yz hy,ya⟩)) ▸ hy)
  have xy : x ∉ Y := fun m => za (sym (yz m))
  have xn : x ∈ N a := sym ax
  have zn : z ∈ N a := sym az
  have size (v) : (N v).card=G.degree v := G.card_neighborFinset_eq_degree v
  have sizeA : A.card=8 := (size x).trans dx
  have qc : Q.card=5 := by change (A\P).card=5; rw [card_sdiff_of_subset inside,sizeA,three]
  have cc : C.card=3 := by change (insert x Y).card=3; rw [card_insert_of_notMem xy,sy]
  have uc : U.card=5 := by
    change (N a\{x,z}).card=5
    rw [card_sdiff_of_subset (insert_subset xn (singleton_subset_iff.mpr zn)),card_pair xz,size,low a ap]
  have wc : W.card=5 := by
    change (N z\insert a Y).card=5
    rw [card_sdiff_of_subset (insert_subset az (fun _ hy => yz hy)),card_insert_of_notMem noY,sy,size,dz]
  have wy {w} (m : w∈W) : w∉Y := fun y => (mem_sdiff.mp m).2 (mem_insert_of_mem y)
  have wa {w} (m : w∈W) : w∉A := fun h => (mem_sdiff.mp m).2 (mem_insert.mpr (Or.inl
    (mem_singleton.mp (common ▸ mem_inter.mpr ⟨(mem_sdiff.mp m).1,h⟩))))
  have wz {w} (m : w∈W) : w≠z := fun e => loop z (e ▸ (mem_sdiff.mp m).1)
  have wx {w} (m : w∈W) : w≠x := fun e => za (sym (e ▸ (mem_sdiff.mp m).1))
  have ua {u} (m : u∈U) : u∉A := fun h => ia a ax u h ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp m).1)
  have ux {u} (m : u∈U) : u≠x := fun e => (mem_sdiff.mp m).2 (mem_insert.mpr (Or.inl e))
  have uz {u} (m : u∈U) : u≠z := fun e => (mem_sdiff.mp m).2 (mem_insert_of_mem (mem_singleton.mpr e))
  have unz {u} (m : u∈U) : u∉N z := fun h => ni a z zn u (mem_sdiff.mp m).1 ((G.mem_neighborFinset _ _).mp h)
  have cn {c} (hc : c∈C) {v} (nv : v ∉ A) (vz : v ≠ z) : ¬G.Adj c v := by
    rcases mem_insert.mp hc with e|y
    · subst c; exact fun h => nv ((G.mem_neighborFinset _ _).mpr h)
    · intro h
      have m : v ∈ N c := (G.mem_neighborFinset _ _).mpr h
      rw [ny y] at m
      exact (mem_insert.mp m).elim vz (fun t => nv (mem_of_mem_erase t))
  have ca {c} (hc : c∈C) : c ∉ A := (mem_insert.mp hc).elim (fun e => e ▸ loop x) yiA
  have cz {c} (hc : c∈C) : c ≠ z := (mem_insert.mp hc).elim (fun e => e ▸ xz) (fun h e => loop z (e ▸ yz h))
  have dUC : Disjoint U C := Finset.disjoint_left.mpr fun u m hc =>
    (mem_insert.mp hc).elim (ux m) (fun h => unz m (yz h))
  have dHW : Disjoint H W := Finset.disjoint_left.mpr fun v hv w =>
    (mem_union.mp hv).elim (fun u => unz u (mem_sdiff.mp w).1)
      (fun c => (mem_insert.mp c).elim (wx w) (wy w))
  have hS {v} (na : v∉A) (ne : v≠z) : v∈Sᶜ := mem_compl.mpr fun s =>
    (mem_union.mp s).elim na (fun h => ne (mem_singleton.mp h))
  have part : H∪W=Sᶜ := by
    have sub : H∪W⊆Sᶜ := by
      intro v m
      rcases mem_union.mp m with h|w
      · exact (mem_union.mp h).elim (fun u => hS (ua u) (uz u)) (fun c => hS (ca c) (cz c))
      · exact hS (wa w) (wz w)
    have ds : Disjoint A {z} := Finset.disjoint_left.mpr fun v va vz => za (mem_singleton.mp vz ▸ va)
    apply eq_of_subset_of_card_le sub
    change (A∪{z})ᶜ.card ≤ (H∪W).card
    rw [card_compl,order,card_union_of_disjoint ds,sizeA,card_singleton,card_union_of_disjoint dHW,
      show H.card=8 by change (U∪C).card=8; rw [card_union_of_disjoint dUC,uc,cc],wc]
  have ds : Disjoint A {z} := Finset.disjoint_left.mpr fun _ h m => za (mem_singleton.mp m ▸ h)
  have isz : Independent G {z} := fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  have score : (∑ j∈A,G.degree j)=61 := by
    have spl := sum_sdiff inside (f:=fun j => G.degree j)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at spl
    simp only [sum_const,Nat.nsmul_eq_mul,three] at spl
    change Q.card*8+3*7=∑ j∈A,G.degree j at spl; omega
  have single : (mask G A z).card=1 := by change (N z∩A).card=1; rw [common,card_singleton]
  have scost : lossOn G univ (fun v => decide (v∈S))=36 := by
    have cut := transfer G A {z} ds ia isz
    rw [score,sum_singleton,sum_singleton,dz,mass,single] at cut
    change lossOn G univ (fun v => decide (v∈A∪{z}))=36; omega
  have ih : Independent G H := by
    intro i hi j hj
    rcases mem_union.mp hi with iu|ic <;> rcases mem_union.mp hj with ju|jc
    · exact ni a i (mem_sdiff.mp iu).1 j (mem_sdiff.mp ju).1
    · exact fun e => cn jc (ua iu) (uz iu) e.symm
    · exact cn ic (ua ju) (uz ju)
    · exact cn ic (ca jc) (cz jc)
  have iw : Independent G W := fun i hi j hj => ni z i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  have mH (v) (na : v∉A) (vz : v≠z) : mask G H v=mask G U v := by
    apply Subset.antisymm _ (inter_subset_inter (Subset.rfl) (subset_union_left (s₁:=U) (s₂:=C)))
    intro j h
    obtain ⟨jv,jh⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨jv,(mem_union.mp jh).elim id (fun jc => False.elim (cn jc na vz ((G.mem_neighborFinset _ _).mp jv).symm))⟩
  have uw (w) (hw : w∈W) : mask G Sᶜ w=mask G U w := by
    rw [←part,←mH w (wa hw) (wz hw)]
    apply Subset.antisymm _ (inter_subset_inter (Subset.rfl) subset_union_left)
    intro j h
    obtain ⟨jw,m⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨jw,(mem_union.mp m).elim id (fun jW => False.elim (iw w hw j jW ((G.mem_neighborFinset _ _).mp jw)))⟩
  have edges : (∑ u∈U,(mask G W u).card)=17 := by
    have h := loss_by_sides G S
    rw [scost,←part,volume_union G H W dHW,independent_zero G H ih,independent_zero G W iw] at h
    change 36=(∑ j∈A∪{z},(mask G (A∪{z}) j).card)+_ at h
    rw [volume_union G A {z} ds,independent_zero G A ia,independent_zero G {z} isz,sum_singleton,single,
      sum_congr (s₁:=W) rfl (fun w hw => congrArg Finset.card (mH w (wa hw) (wz hw))),← internal_sum G U W] at h
    omega
  have qC (q) (hq : q∈Q) : C⊆N q := by
    intro c cm
    rcases mem_insert.mp cm with cx|cy
    · exact cx ▸ sym (mem_sdiff.mp hq).1
    · exact sym ((ny cy).symm ▸ mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => (mem_sdiff.mp hq).2 (e ▸ ap),(mem_sdiff.mp hq).1⟩))
  have qz (q) (hq : q∈Q) : z∉N q := fun m =>
    (mem_sdiff.mp hq).2 ((mem_singleton.mp (common ▸ mem_inter.mpr ⟨sym m,(mem_sdiff.mp hq).1⟩)) ▸ ap)
  have rows (q) (hq : q∈Q) : (mask G U q).card+(mask G W q).card=5 := by
    have sub : N q⊆Sᶜ := fun j hj => hS (fun ja => ia q (mem_sdiff.mp hq).1 j ja ((G.mem_neighborFinset _ _).mp hj))
      (fun e => qz q hq (e ▸ hj))
    have eq : mask G (H∪W) q = N q := by change N q ∩ (H∪W)=N q; rw [part]; exact inter_eq_left.mpr sub
    have h := mask_add G q H W dHW
    rw [eq,size,full q hq] at h
    change _=(mask G (U∪C) q).card+_ at h
    have mc : mask G C q=C := inter_eq_right.mpr (qC q hq)
    rw [mask_add G q U C dUC,mc,cc] at h
    omega
  have incompatible (J : Finset V) {v w : V} (vw : G.Adj v w) :
      (mask G J v).card+(mask G J w).card≤J.card := by
    rw [←card_union_of_disjoint (mask_disjoint G sat.prop J vw)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have ssz : S.card=9 := by change (A∪{z}).card=9; rw [card_union_of_disjoint ds,sizeA,card_singleton]
  have twoU (w) (hw : w∈W) : 2≤(mask G U w).card := by
    have pos : (mask G U w).Nonempty := by
      by_contra empty
      have zero := Finset.not_nonempty_iff_eq_empty.mp empty
      obtain ⟨y,hy⟩ := card_pos.mp (show 0<Y.card by omega)
      have incl : N w⊆N y := by
        intro v hv
        rw [ny hy]
        by_cases eq : v=z
        · exact mem_insert.mpr (Or.inl eq)
        have va : v∈A := by
          by_contra n
          have mem : v∈mask G Sᶜ w := mem_inter.mpr ⟨hv,hS n eq⟩
          rw [uw w hw,zero] at mem
          exact notMem_empty _ mem
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => ni z w (mem_sdiff.mp hw).1 a az
          ((G.mem_neighborFinset _ _).mp (e ▸ hv)),va⟩)
      exact wy hw (mem_filter.mpr ⟨mem_univ _,(equal_of_neighbor_subset G sat incl).trans (ny hy)⟩)
    obtain ⟨u,hu⟩ := pos
    have wu := (G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1
    have um := (mem_inter.mp hu).2
    have st := stable G S scost bad (mem_compl.mp (hS (ua um) (uz um))) (floor u)
    have bound := incompatible S wu
    have split := mask_add G w S Sᶜ disjoint_compl_right
    rw [union_compl,show mask G univ w=N w by simp [mask,N],size,uw w hw] at split
    have := floor w
    omega
  obtain ⟨u,um,large⟩ : ∃ u∈U,4≤(mask G W u).card := by
    by_contra! small
    have le := sum_le_sum (s:=U) (fun v hv => show (mask G W v).card≤3 by have := small v hv; omega)
    rw [edges,sum_const,Nat.nsmul_eq_mul,uc] at le
    omega
  have cover : ¬Disjoint (N u) Q := by
    intro dis
    exact uz um (mem_singleton.mp (ez ▸ (show u∈(Aᶜ.filter fun v => Disjoint (N v) Q) from
      mem_filter.mpr ⟨mem_compl.mpr (ua um),dis⟩)))
  obtain ⟨q,qu,qm⟩ := Finset.not_disjoint_iff.mp cover
  have uq := (G.mem_neighborFinset _ _).mp qu
  have narrow := incompatible W uq
  have rq := rows q qm
  have noW : mask G W q=∅ := by
    by_contra non
    obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr non
    have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1
    have upper := incompatible U edge
    have lower := twoU w (mem_inter.mp hw).2
    omega
  have pure : N q=H := by
    have allU : U=mask G U q := by
      apply (eq_of_subset_of_card_le (show mask G U q⊆U from inter_subset_right) ?_).symm
      rw [noW,card_empty] at rq; omega
    have inc : H⊆N q := union_subset (fun v m => (mem_inter.mp (allU ▸ m)).1) (qC q qm)
    apply (eq_of_subset_of_card_le inc ?_).symm
    change (N q).card≤(U∪C).card
    rw [size,full q qm,card_union_of_disjoint dUC,uc,cc]
  let J := (A.erase a).erase q
  let L := insert z U
  let M := insert a (insert q W)
  let R := J∪C
  have qa : q∈A := (mem_sdiff.mp qm).1
  have nqa : q≠a := fun e => (mem_sdiff.mp qm).2 (e ▸ ap)
  have qa' := mem_erase.mpr ⟨nqa,qa⟩
  have jsub : J⊆A := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have jc : J.card=6 := by change ((A.erase a).erase q).card=6; rw [card_erase_of_mem qa',card_erase_of_mem ax,sizeA]
  have LC {v} (h : v∈L) : v∉A ∧ v∉C := by
    rcases mem_insert.mp h with e|u
    · subst v; exact ⟨za,fun c => cz c rfl⟩
    · exact ⟨ua u,fun c => disjoint_left.mp dUC u c⟩
  have dLM : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro v h m
    rcases mem_insert.mp m with e|m
    · exact (LC h).1 (e ▸ ax)
    rcases mem_insert.mp m with e|w
    · exact (LC h).1 (e ▸ qa)
    exact (mem_insert.mp h).elim (wz w) (fun u => disjoint_left.mp dHW (mem_union_left _ u) w)
  have dJC : Disjoint J C := disjoint_left.mpr fun _ j c => ca c (jsub j)
  have sep : Disjoint (L∪M) R := by
    apply Finset.disjoint_left.mpr
    intro v hs hr
    rcases mem_union.mp hs with l|m
    · exact (mem_union.mp hr).elim (fun j => (LC l).1 (jsub j)) (LC l).2
    rcases mem_insert.mp m with e|m
    · subst v
      exact (mem_union.mp hr).elim (fun j => (ne_of_mem_erase (mem_of_mem_erase j)) rfl) (fun c => ca c ax)
    rcases mem_insert.mp m with e|w
    · subst v
      exact (mem_union.mp hr).elim (fun j => ne_of_mem_erase j rfl) (fun c => ca c qa)
    exact (mem_union.mp hr).elim (fun j => wa w (jsub j)) (fun c => disjoint_left.mp dHW (mem_union_right _ c) w)
  have rc : R.card=9 := by change (J∪C).card=9; rw [card_union_of_disjoint dJC,jc,cc]
  have cov : (L∪M)∪R=univ := by
    apply eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_univ,order,card_union_of_disjoint sep,rc,card_union_of_disjoint dLM]
    change 22≤(insert z U).card+(insert a (insert q W)).card+9
    rw [card_insert_of_notMem (fun h => uz h rfl),
      card_insert_of_notMem (fun h => (mem_insert.mp h).elim (Ne.symm nqa) (fun w => wa w ax)),
      card_insert_of_notMem (fun w => wa w qa),uc,wc]
  have iL : Independent G L := fun i hi j hj => ni a i ((mem_insert.mp hi).elim (fun e => e ▸ zn) (fun u => (mem_sdiff.mp u).1))
    j ((mem_insert.mp hj).elim (fun e => e ▸ zn) (fun u => (mem_sdiff.mp u).1))
  have iM : Independent G M := by
    have base : Independent G (insert a W) := fun i hi j hj =>
      ni z i ((mem_insert.mp hi).elim (fun e => e ▸ az) (fun w => (mem_sdiff.mp w).1))
        j ((mem_insert.mp hj).elim (fun e => e ▸ az) (fun w => (mem_sdiff.mp w).1))
    have no (v) (m : v∈insert a W) : ¬ G.Adj q v := by
      rcases mem_insert.mp m with va|w
      · exact ia q qa v (va ▸ ax)
      · intro e
        have n : v∈N q := (G.mem_neighborFinset _ _).mpr e
        exact disjoint_left.mp dHW (pure ▸ n) w
    have form : M={q}∪insert a W := by ext v; simp [M]
    rw [form]
    refine ind_union G {q} (insert a W) ?_ base ?_
    · intro i mi j mj; rw [mem_singleton.mp mi,mem_singleton.mp mj]; exact G.loopless.irrefl _
    · intro i mi; rw [mem_singleton.mp mi]; exact no
  have iC : Independent G C := fun i hi j hj => cn hi (ca hj) (cz hj)
  have iJ : Independent G J := fun i hi j hj => ia i (jsub hi) j (jsub hj)
  obtain ⟨c,k,loss,bd⟩ := orient_bipartite_blocks G L M J C dLM dJC sep cov iL iM iJ iC
  have jdeg : (∑ j∈J,G.degree j)=46 := by
    have s := sum_erase_add A (G.degree ·) ax
    have t := sum_erase_add (A.erase a) (G.degree ·) qa'
    change (∑ v∈J,G.degree v)+G.degree q=_ at t
    rw [low a ap,score] at s
    rw [full q qm] at t
    omega
  have cdeg (v) (vm : v∈C) : G.degree v=8 := by
    rcases mem_insert.mp vm with e|y
    · exact e ▸ dx
    · rw [←size,ny y,card_insert_of_notMem (fun h => za (mem_of_mem_erase h)),card_erase_of_mem ax,sizeA]
  have degR : (∑ v∈R,G.degree v)=70 := by
    change (∑ v∈J∪C,G.degree v)=70
    rw [sum_union dJC,jdeg,sum_congr rfl cdeg,sum_const,Nat.nsmul_eq_mul,cc]
  have hit (v) (vm : v∈C) : mask G J v=J := by
    apply inter_eq_right.mpr
    rcases mem_insert.mp vm with e|y
    · exact e ▸ jsub
    · change J⊆N v; rw [ny y]
      exact fun j jm => mem_insert_of_mem (mem_of_mem_erase jm)
  have insideR : (∑ v∈R,(mask G R v).card)=36 := by
    change (∑ v∈J∪C,(mask G (J∪C) v).card)=36
    rw [volume_union G J C dJC,independent_zero G J iJ,independent_zero G C iC,
      sum_congr rfl (fun v h => congrArg Finset.card (hit v h)),sum_const,Nat.nsmul_eq_mul,jc,cc]
  have decomp (v) : G.degree v=(mask G (L∪M) v).card+(mask G R v).card := by
    have h := mask_add G v (L∪M) R sep
    rw [cov,show mask G univ v=N v by simp [mask,N],size] at h
    exact h
  rw [sum_congr rfl (fun v _ => decomp v),sum_add_distrib,insideR] at degR
  change 2*k≤∑ v∈R,(mask G (L∪M) v).card at bd
  exact bad ⟨c,by omega⟩

#print axioms high_single_exterior_cut_85
end Erdos23AdjacentNine.FiveOne85
