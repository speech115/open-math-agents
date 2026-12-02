import StarShared

/-! Closing the six-vertex four-leaf star at 86 edges by switching the
centre's neighbourhood and applying the maximum independent set bound
to the seven full neighbours of the isolate. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourLeaf
open private mask mask_add mask_disjoint internal_sum neighbor_independent Independent transfer maximum_family from AdjacentNine
open private HubStar.root_sizes HubStar.touches HubStar.move_one from HubStar
open private FourStar.hub_cut_count from FourStar
open private SixCycleCut.nonedge_common from SixCycleCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)


-- D is the total deficit in the residual. The centre has attachments a,b
-- and deficit d. The isolate has attachments A,B and deficit e. There
-- are h common attachments on the first side and none on the second.
private theorem one_side_arithmetic (D a b A B d e h : ℕ)
    (small : 1≤D ∧ D≤2) (paid : d+e≤D) (hub : a+b+d=4) (iso : A+B+e=8)
    (positive : 1≤a ∧ 1≤b ∧ 1≤h ∧ h≤a ∧ h≤A)
    (pivot : D+e+2*max A B≤12)
    (external : D+h*(b+B-2)+(a-1)≤4)
    (first : 18+8*(10-d)≤86+2*(1+a+b)+(4-e-d))
    (second : 18+8*(11-d)≤86+2*(1+a+b+h)+(4-d)) :
    A=5 ∧ B=3 ∧ e=0 ∧ h=1 ∧ d=D ∧
      ((a=1 ∧ b=2 ∧ D=1) ∨ (a=2 ∧ b=1 ∧ D=1) ∨ (a=1 ∧ b=1 ∧ D=2)) := by
  have choices : h=1 ∨ h=2 ∨ h=3 := by omega
  rcases choices with rfl|rfl|rfl <;> omega

private theorem extension (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    {w p : V} (dw : G.degree w=8) (wp : G.Adj w p)
    (full : ∀ x∈(G.neighborFinset w).erase p,G.degree x=8) :
    ∃ i≠w, (G.neighborFinset w).erase p⊆G.neighborFinset i := by
  classical
  let N (x : V) := G.neighborFinset x
  let Q := (N w).erase p
  let F := univ.filter fun x => ∀ j∈Q,x∈N j
  have bound (I : Finset V) (ind : Independent G I) : I.card≤8 := by
    by_contra! large
    obtain ⟨J,sub,nine⟩ := exists_subset_card_eq (show 9≤I.card by omega)
    exact bad (independent_nine_cut_86 G ht order mass cap J nine (fun x xm y ym => ind x (sub xm) y (sub ym)))
  have size : (N w).card=8 := (G.card_neighborFinset_eq_degree _).trans dw
  have qs : Q.card=7 := by rw [show Q=(N w).erase p from rfl,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr wp),size]
  have h := maximum_family G N Q 8 (fun x xm => (G.card_neighborFinset_eq_degree _).trans (full x xm))
    (fun j _ x xm y ym => neighbor_independent G ht j x y xm ym) bound (card_pos.mp (by omega))
  change 16≤(Q.biUnion N).card+F.card at h
  have sub : Q.biUnion N⊆(N w)ᶜ := by
    intro x xm
    obtain ⟨j,jm,xj⟩ := mem_biUnion.mp xm
    exact mem_compl.mpr fun xw => neighbor_independent G ht w j x (mem_of_mem_erase jm) xw ((G.mem_neighborFinset _ _).mp xj)
  have ub := card_le_card sub
  rw [card_compl,size,order] at ub
  obtain ⟨i,im,ne⟩ := Finset.exists_mem_ne (s:=F) (by omega) w
  exact ⟨i,ne,fun j jm => (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp im).2 j jm)).symm⟩

-- The two trial cuts constrain the number of common neighbours h.
private theorem trials (ht : G.CliqueFree 3) (mass : G.edgeFinset.card=86)
    (cap : ∀ i,G.degree i≤8) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    {u v z w : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let H (S : Finset V) := mask G S z∩mask G S w
    let d (i : V) := 8-G.degree i
    z∈R → w∈R → z≠w → ¬G.Adj z w → (mask G R z).card=4 → mask G R w=∅ → H B=∅ →
    (∑ i,d i)=4 →
    let n := (mask G A z).card+(mask G B z).card
    n+4=G.degree z →
    18+8*(10-d z)≤86+2*(1+n)+(4-d w-d z) ∧
    18+8*(11-d z)≤86+2*(1+n+(H A).card)+(4-d z) := by
  classical
  intro A B R H d zr wr zw no four iso eb total n ext
  let N := G.neighborFinset z
  let S := N∪{u,v}
  obtain ⟨uw,vw⟩ : ¬G.Adj u w ∧ ¬G.Adj v w := by simpa [R,A,B] using wr
  obtain ⟨uz,vz⟩ : ¬G.Adj u z ∧ ¬G.Adj v z := by simpa [R,A,B] using zr
  have wu : w≠u := fun e => vw (e ▸ uv.symm)
  have wv : w≠v := fun e => uw (e ▸ uv)
  have wn : w∉S := by simp [S,N,no,wu,wv]
  have zn : z∉S := by simp [S,N,show z≠u from fun e => vz (e ▸ uv.symm),show z≠v from fun e => uz (e ▸ uv)]
  have pay := sum_le_sum_of_subset (f:=d) (subset_univ (insert z (insert w S)))
  rw [sum_insert (show z∉insert w S by simp [zw,zn]),sum_insert wn,total] at pay
  have cnt := FourStar.hub_cut_count G ht cap uv zr
  change lossOn G univ (fun i => decide (i∈S))+16*(G.degree z+2)=
    2*G.edgeFinset.card+4*(1+(G.degree z-(mask G R z).card))+2*(∑ i∈S,d i) at cnt
  rw [mass,four] at cnt
  have seteq : mask G S w=H A∪H B := by
    ext t
    simp only [H,mask,mem_inter,mem_union,S,N,mem_insert,mem_singleton]
    constructor
    · rintro ⟨tw,tz|tu|tv⟩
      · have side : t∈A∪B := by
          by_contra h
          exact notMem_empty t (iso ▸ (mem_inter.mpr ⟨tw,mem_compl.mpr h⟩ : t∈mask G R w))
        rcases mem_union.mp side with m|m
        · exact Or.inl ⟨⟨tz,m⟩,tw,m⟩
        · exact Or.inr ⟨⟨tz,m⟩,tw,m⟩
      · exact (uw (tu ▸ (G.mem_neighborFinset _ _).mp tw).symm).elim
      · exact (vw (tv ▸ (G.mem_neighborFinset _ _).mp tw).symm).elim
    · rintro (⟨⟨tz,_⟩,tw,_⟩|⟨⟨tz,_⟩,tw,_⟩) <;> exact ⟨tw,Or.inl tz⟩
  have moved := HubStar.move_one G S w wn
  rw [seteq,eb,union_empty] at moved
  have fail (T : Finset V) : 34<lossOn G univ (fun i => decide (i∈T)) := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
  have f := fail S
  have f' := fail (S∪{w})
  have dz : d z+G.degree z=8 := Nat.sub_add_cancel (cap z)
  have dw : d w+G.degree w=8 := Nat.sub_add_cancel (cap w)
  constructor <;> omega

set_option maxHeartbeats 800000 in
private theorem one_side (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    ∀ z∈R,(mask G R z).card=4 → ∀ w∈R,mask G R w=∅ →
    (mask G A z∩mask G A w).Nonempty → mask G B z∩mask G B w=∅ →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six four z zr deg4 w wr iso near far
  by_contra bad
  obtain ⟨p,pm⟩ := near
  obtain ⟨pz,pw⟩ := mem_inter.mp pm
  have pa := (mem_inter.mp pz).2
  have zp := (G.mem_neighborFinset _ _).mp (mem_inter.mp pz).1
  have wp := (G.mem_neighborFinset _ _).mp (mem_inter.mp pw).1
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  obtain ⟨du,dv⟩ := HubStar.root_sizes G sat.prop order cap uv six
  have ac : A.card=8 := by simpa [A] using du
  have bc : B.card=8 := by simpa [B] using dv
  have account (x : V) : (mask G A x).card+(mask G B x).card+(mask G R x).card=G.degree x := by
    have h := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B sep] at h
    simpa [mask] using h.symm
  have empty_side (r x : V) (m : x∈G.neighborFinset r) : mask G (G.neighborFinset r) x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G sat.prop r x y m (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  let L := mask G R z
  have lc : L.card=4 := deg4
  have zw : z≠w := fun e => by subst w; rw [iso,card_empty] at deg4; omega
  have nz : z∉L := fun m => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have nw : w∉L := fun m => notMem_empty z (iso ▸ (mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm,zr⟩ : z∈mask G R w))
  have cover : insert z (insert w L)=R := by
    apply eq_of_subset_of_card_le (show insert z (insert w L)⊆R from insert_subset zr (insert_subset wr inter_subset_right))
    rw [card_insert_of_notMem (show z∉insert w L by simp [zw,nz]),card_insert_of_notMem nw,six,lc]
  have only (x) (zx : G.Adj z x) : mask G R x⊆{z,w} := by
    intro y ym
    rcases mem_insert.mp (cover.symm ▸ (mem_inter.mp ym).2 : y∈insert z (insert w L)) with eq|m
    · simp [eq]
    rcases mem_insert.mp m with eq|l
    · simp [eq]
    exact (Finset.disjoint_left.mp (mask_disjoint G sat.prop R zx) l ym).elim
  let P := mask G A z∩mask G A w
  let T := mask G B w
  let Z := mask G B z
  let a := (mask G A z).card
  let b := Z.card
  let m := (mask G A w).card
  let d (i : V) := 8-G.degree i
  let D := ∑ i∈R,d i
  have allD : (∑ i,d i)=4 := by
    have t := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
    rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at t
    dsimp only [d]; omega
  have apos : 0<a := HubStar.touches G sat uv zr
  have bpos : 0<b := HubStar.touches G sat uv.symm (by simpa [R,A,B,union_comm] using zr : z∈(G.neighborFinset v∪G.neighborFinset u)ᶜ)
  obtain ⟨q,qm⟩ := card_pos.mp bpos
  have zq := (G.mem_neighborFinset _ _).mp (mem_inter.mp qm).1
  have qb := (mem_inter.mp qm).2
  have wq : ¬G.Adj w q := fun e => notMem_empty q (far ▸ (mem_inter.mpr ⟨qm,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,qb⟩⟩ : q∈Z∩T))
  have no : ¬G.Adj z w := fun e => nw (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,wr⟩)
  have pr : p∉R := fun h => mem_compl.mp h (mem_union_left B pa)
  have qr : q∉R := fun h => mem_compl.mp h (mem_union_right A qb)
  have pq : p≠q := fun e => Finset.disjoint_left.mp sep pa (e ▸ qb)
  have qn : q∉P := fun h => Finset.disjoint_left.mp sep (mem_inter.mp (mem_inter.mp h).1).2 qb
  have chargeP (x) (xm : x∈P) : b+T.card-2≤d x := by
    obtain ⟨u1,u2⟩ := mem_inter.mp xm
    have zx := (G.mem_neighborFinset _ _).mp (mem_inter.mp u1).1
    have wx := (G.mem_neighborFinset _ _).mp (mem_inter.mp u2).1
    have ax := (mem_inter.mp u1).2
    have ds : Disjoint Z T := Finset.disjoint_iff_inter_eq_empty.mpr far
    have avoid : Disjoint (mask G B x) (Z∪T) := disjoint_union_right.mpr
      ⟨mask_disjoint G sat.prop B zx.symm,mask_disjoint G sat.prop B wx.symm⟩
    have h := card_le_card (union_subset (show mask G B x⊆B from inter_subset_right)
      (union_subset (show Z⊆B from inter_subset_right) (show T⊆B from inter_subset_right)))
    rw [card_union_of_disjoint avoid,card_union_of_disjoint ds,bc] at h
    change (mask G B x).card+(b+T.card)≤8 at h
    have lim := (card_le_card (only x zx)).trans_eq (card_pair zw)
    have row := account x
    rw [empty_side u x ax,card_empty,zero_add] at row
    dsimp only [d]; omega
  have chargeQ : a-1≤d q := by
    have sub : mask G R q⊆{z} := by
      intro i im
      rcases mem_insert.mp (only q zq im) with e|e
      · simpa using e
      · exact (wq (((mem_singleton.mp e) ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1).symm)).elim
    have lim := (card_le_card sub).trans_eq (card_singleton z)
    have cnt := card_le_card (union_subset (show mask G A q⊆A from inter_subset_right) (show mask G A z⊆A from inter_subset_right))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop A zq.symm),ac] at cnt
    change (mask G A q).card+a≤8 at cnt
    have row := account q
    rw [empty_side v q qb,card_empty,add_zero] at row
    dsimp only [d]; omega
  have external : D+P.card*(b+T.card-2)+(a-1)≤4 := by
    have sub : insert q P⊆Rᶜ := by
      refine insert_subset (mem_compl.mpr qr) ?_
      intro x xm
      exact mem_compl.mpr fun h => mem_compl.mp h (mem_union_left B (mem_inter.mp (mem_inter.mp xm).1).2)
    have h := sum_le_sum_of_subset (f:=d) sub
    rw [sum_insert qn] at h
    have cnt := sum_le_sum (s:=P) (f:=fun _ => b+T.card-2) chargeP
    rw [sum_const,Nat.nsmul_eq_mul] at cnt
    have total : D+(∑ i∈Rᶜ,d i)=4 := (sum_add_sum_compl R d).trans allD
    omega
  have pay : d z+d w≤D := by
    have h := sum_le_sum_of_subset (f:=d) (insert_subset zr (singleton_subset_iff.mpr wr))
    rwa [sum_pair zw] at h
  have zsum := account z
  change a+b+(mask G R z).card=G.degree z at zsum
  rw [deg4] at zsum
  have wsum := account w
  change m+T.card+(mask G R w).card=G.degree w at wsum
  rw [iso,card_empty,add_zero] at wsum
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
  have f := fun h => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six w wr
    ⟨g,fun i im j jm ij => proper i (mem_erase.mp im).2 j (mem_erase.mp jm).2 ij⟩ h)
  change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+D+d w+2*max m T.card at f
  rw [four] at f
  obtain ⟨dpos,dlim,_⟩ := FourStar.star_obstruction G sat order mass cap uv six four z zr deg4 w wr iso bad
  have cuts := trials G sat.prop mass cap bad uv zr wr zw no deg4 iso far allD zsum
  change (18+8*(10-d z)≤86+2*(1+(a+b))+(4-d w-d z)) ∧
    (18+8*(11-d z)≤86+2*(1+(a+b)+P.card)+(4-d z)) at cuts
  have zd : d z+G.degree z=8 := Nat.sub_add_cancel (cap z)
  have wd : d w+G.degree w=8 := Nat.sub_add_cancel (cap w)
  have prof := one_side_arithmetic D a b m T.card (d z) (d w) P.card ⟨dpos,dlim⟩ pay
    (by omega) (by omega)
    ⟨apos,bpos,card_pos.mpr ⟨p,pm⟩,card_le_card inter_subset_left,card_le_card inter_subset_right⟩
    (by omega) external (by omega) (by omega)
  obtain ⟨five,three,we,h1,zD,shape⟩ := prof
  have spent : 4≤d p+d q+d z := by
    have h := chargeP p pm
    rw [three] at h
    rcases shape with h|h|h <;> omega
  -- All vertices outside the three charged ones are full. In particular
  -- the isolate loses no degree and seven of its neighbours are full.
  have zpne : z≠p := fun e => pr (e ▸ zr)
  have zqne : z≠q := fun e => qr (e ▸ zr)
  have full (x) (xp : x≠p) (xq : x≠q) (xz : x≠z) : G.degree x=8 := by
    have h := sum_le_sum_of_subset (f:=d) (subset_univ (insert x (insert z ({p,q}:Finset V))))
    rw [sum_insert (show x∉insert z ({p,q}:Finset V) by simp [xz,xp,xq]),
      sum_insert (show z∉({p,q}:Finset V) by simp [zpne,zqne]),sum_pair pq,allD] at h
    have lim := cap x
    change 8-G.degree x+(d z+(d p+d q))≤4 at h
    omega
  have dw : G.degree w=8 := by omega
  have clean (x) (xm : x∈(G.neighborFinset w).erase p) : G.degree x=8 := by
    obtain ⟨xp,wx⟩ := mem_erase.mp xm
    exact full x xp (fun eq => wq (eq ▸ (G.mem_neighborFinset _ _).mp wx))
      (fun eq => no (eq ▸ (G.mem_neighborFinset _ _).mp wx).symm)
  obtain ⟨i,_,sees⟩ := extension G sat.prop order mass cap bad dw wp clean
  let M := (mask G A w).erase p
  have allM : M⊆G.neighborFinset i := fun t tm => sees (mem_erase.mpr ⟨(mem_erase.mp tm).1,(mem_inter.mp (mem_erase.mp tm).2).1⟩)
  have allT : T⊆G.neighborFinset i := fun t tm => sees (mem_erase.mpr
    ⟨fun eq => Finset.disjoint_left.mp sep pa (eq ▸ (mem_inter.mp tm).2),(mem_inter.mp tm).1⟩)
  let I := insert w L
  have ic : I.card=5 := by rw [show I=insert w L from rfl,card_insert_of_notMem nw,lc]
  have disz : z∉I := by simp [I,zw,nz]
  have Isub : I⊆R := insert_subset wr inter_subset_right
  have free : Independent G I := by
    intro x xm y ym xy
    have wi (t) (tr : t∈R) : ¬G.Adj w t := fun e => notMem_empty t (iso ▸ (mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr e,tr⟩ : t∈mask G R w))
    rcases mem_insert.mp xm with xw|xl
    · exact wi y (Isub ym) (xw ▸ xy)
    rcases mem_insert.mp ym with yw|yl
    · exact wi x (Isub xm) (yw ▸ xy.symm)
    exact neighbor_independent G sat.prop z x y (mem_inter.mp xl).1 (mem_inter.mp yl).1 xy
  have Isize (x) (xm : x∈I) : G.degree x=8 :=
    full x (fun e => pr (e ▸ Isub xm)) (fun e => qr (e ▸ Isub xm)) (fun e => disz (e ▸ xm))
  have tsi (y) (ym : y∈T) : mask G R y=I := by
    have yb := (mem_inter.mp ym).2
    have wy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    have iy := (G.mem_neighborFinset _ _).mp (allT ym)
    have yz : ¬G.Adj y z := fun e => notMem_empty y (far ▸ (mem_inter.mpr
      ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,yb⟩,ym⟩ : y∈Z∩T))
    have ok : mask G R y⊆I := by
      intro t tm
      rcases mem_insert.mp (cover.symm ▸ (mem_inter.mp tm).2 : t∈insert z I) with eq|m
      · exact (yz (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1)).elim
      · exact m
    have missing : mask G A w⊆A\G.neighborFinset y := by
      intro t tm
      refine mem_sdiff.mpr ⟨(mem_inter.mp tm).2,?_⟩
      by_cases tp : t=p
      · exact fun ty => neighbor_independent G sat.prop w y p (mem_inter.mp ym).1 (mem_inter.mp pw).1
          (tp ▸ (G.mem_neighborFinset _ _).mp ty)
      · exact fun ty => neighbor_independent G sat.prop i y t (allT ym) (allM (mem_erase.mpr ⟨tp,tm⟩))
          ((G.mem_neighborFinset _ _).mp ty)
    have le := card_le_card missing
    have sz := card_sdiff_add_card_inter A (G.neighborFinset y)
    rw [inter_comm,ac] at sz
    change _+(mask G A y).card=8 at sz
    have yf := full y (fun e => Finset.disjoint_left.mp sep pa (e ▸ yb))
      (fun e => wq (e ▸ wy)) (fun e => mem_compl.mp zr (mem_union_right A (e ▸ yb)))
    have row := account y
    rw [empty_side v y yb,card_empty,add_zero,yf] at row
    change m≤_ at le
    exact eq_of_subset_of_card_le ok (by omega)
  -- Cut on the five independent residual vertices together with the five
  -- vertices on B that miss w. The missing cross pairs pay for both the
  -- remaining internal incidences and all degree deficits on this side.
  let J := B\T
  have jc : J.card=5 := by rw [show J=B\T from rfl,card_sdiff_of_subset (show T⊆B from inter_subset_right),bc,three]
  have tj : Disjoint T J := disjoint_sdiff
  have jb : J⊆B := sdiff_subset
  have jit : Independent G J := fun x xm y ym => neighbor_independent G sat.prop v x y (jb xm) (jb ym)
  have dis : Disjoint J I := Finset.disjoint_left.mpr fun x xj xi => mem_compl.mp (Isub xi) (mem_union_right A (jb xj))
  have miss (x) (xm : x∈B) : (mask G R x).card+d x=(A\G.neighborFinset x).card := by
    have r := account x
    rw [empty_side v x xm,card_empty,add_zero] at r
    have h := card_sdiff_add_card_inter A (G.neighborFinset x)
    rw [inter_comm,ac] at h
    change _+(mask G A x).card=8 at h
    have := cap x
    dsimp only [d]; omega
  have holes := SixFringe.root_pair_accounting G sat.prop cap uv.symm
  dsimp only at holes
  rw [union_comm (G.neighborFinset v) (G.neighborFinset u)] at holes
  change (∑ x∈B,(A\G.neighborFinset x).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=B.card*A.card+8*R.card at holes
  rw [←sum_congr rfl miss,sum_add_distrib,internal_sum G B R,mass,four,bc,ac,six,←cover] at holes
  rw [sum_insert disz] at holes
  change b+(∑ x∈I,(mask G B x).card)+(∑ x∈B,d x)+D+86+4=8*8+8*6 at holes
  have id (y) (ym : y∈T) : mask G I y=I := by
    apply eq_of_subset_of_card_le inter_subset_right
    have eq := tsi y ym
    have sub : I⊆mask G I y := fun x xm => mem_inter.mpr ⟨(mem_inter.mp (eq ▸ xm : x∈mask G R y)).1,xm⟩
    exact card_le_card sub
  have part := sum_sdiff (f:=fun x => (mask G I x).card) (show T⊆B from inter_subset_right)
  rw [sum_congr rfl (fun y ym => congrArg card (id y ym)),sum_const,ic,three,Nat.nsmul_eq_mul] at part
  change (∑ x∈J,(mask G I x).card)+3*5=∑ x∈B,(mask G I x).card at part
  rw [internal_sum G B I] at part
  have jp := sum_le_sum_of_subset (f:=d) jb
  have degJ := sum_congr (s₁:=J) rfl fun x _ => Nat.sub_add_cancel (cap x)
  rw [sum_add_distrib,sum_const,jc,Nat.nsmul_eq_mul] at degJ
  change (∑ x∈J,d x)+(∑ x∈J,G.degree x)=5*8 at degJ
  have cut := transfer G I J dis.symm free jit
  rw [sum_congr rfl Isize,sum_const,ic,Nat.nsmul_eq_mul,mass] at cut
  have positiveD : 1≤D := dpos
  exact bad ⟨fun x => decide (x∈I∪J),by omega⟩

/-- With four edges among the six common nonneighbours of adjacent roots,
a residual vertex adjacent to four others always gives a cut losing at
most seventeen edges from the whole graph. -/
theorem four_leaf_star_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    ∀ z∈R,4≤(G.neighborFinset z∩R).card → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six four z zr lo
  by_contra bad
  have deg := Nat.le_antisymm (HubStar.residual_degree_at_most_four G sat order mass cap uv six bad z zr) lo
  obtain ⟨w,wr,iso⟩ : ∃ w∈R,G.neighborFinset w∩R=∅ := by
    by_contra! active
    exact bad (FourBlocks.four_edge_no_isolate_cut G sat order mass.ge cap uv six four
      (fun x xm => card_pos.mpr (active x xm)))
  let H (S : Finset V) := mask G S z∩mask G S w
  have zw : z≠w := by intro e; subst w; rw [iso,card_empty] at deg; omega
  have no : ¬G.Adj z w := fun e => notMem_empty z (iso ▸ (mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr e.symm,zr⟩ : z∈G.neighborFinset w∩R))
  obtain ⟨t,zt,wt⟩ := SixCycleCut.nonedge_common G sat zw no
  have inside : t∈A∪B := by
    by_contra h
    exact notMem_empty t (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wt,mem_compl.mpr h⟩ : t∈G.neighborFinset w∩R))
  have hit (S : Finset V) (m : t∈S) : (H S).Nonempty := ⟨t,mem_inter.mpr
    ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zt,m⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wt,m⟩⟩⟩
  by_cases left : (H A).Nonempty
  · by_cases right : (H B).Nonempty
    · exact bad (StarShared.bilateral_star_cut G sat order mass cap uv six four z zr deg w wr iso left right)
    · exact bad (one_side G sat order mass cap uv six four z zr deg w wr iso left (not_nonempty_iff_eq_empty.mp right))
  · have right := hit B ((mem_union.mp inside).resolve_left (fun m => left (hit A m)))
    have run := one_side G sat order mass cap uv.symm
    dsimp only at run
    rw [union_comm (G.neighborFinset v) (G.neighborFinset u)] at run
    exact bad (run six four z zr deg w wr iso right (not_nonempty_iff_eq_empty.mp left))

#print axioms four_leaf_star_cut
/-- A counterexample at 86 edges with six common nonneighbours has at most
three edges there, or exactly four with an isolate and maximum degree three. -/
theorem sparse_or_isolated_subcubic (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (G.induce (R:Set V)).edgeFinset.card≤3 ∨
      ((G.induce (R:Set V)).edgeFinset.card=4 ∧
        (∃ w∈R,G.neighborFinset w∩R=∅) ∧ ∀ z∈R,(G.neighborFinset z∩R).card≤3) := by
  classical
  intro R six bad
  by_cases sparse : (G.induce (R:Set V)).edgeFinset.card≤3
  · exact Or.inl sparse
  have four : (G.induce (R:Set V)).edgeFinset.card=4 := by
    by_contra h
    have many : 5≤(G.induce (R:Set V)).edgeFinset.card := by omega
    exact bad (FiveTrees.five_or_more_cut G sat order mass cap uv six many)
  refine Or.inr ⟨four,?_,?_⟩
  · by_contra! active
    exact bad (FourBlocks.four_edge_no_isolate_cut G sat order mass.ge cap uv six four
      (fun x xm => card_pos.mpr (active x xm)))
  · intro z zr
    by_contra! h
    exact bad (four_leaf_star_cut G sat order mass cap uv six four z zr h)

#print axioms sparse_or_isolated_subcubic
end Erdos23AdjacentNine.FourLeaf
