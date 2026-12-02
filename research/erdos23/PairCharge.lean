import AttachmentCut
/-! Constraints on a missing edge between independent sides of the residual. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace PairCharge

-- The first two terms charge vertices adjacent to exactly one endpoint.
-- The last charges vertices adjacent to both, using the union of opposite neighbors.
private def price (m n w a c k b e l : ℕ) :=
  (a-k)*(b+1-m)+(c-k)*(e+1-n)+k*(b+e+1-l-w)

private def possible (dp dq t s m n w a c k l : ℕ) : Bool :=
  let b := t-dp-a
  let e := s-dq-c
  decide (0<a ∧ 0<b ∧ 0<c ∧ 0<e ∧ b≤6 ∧ e≤6 ∧
    k≤a ∧ k≤c ∧ l≤b ∧ l≤e ∧ a+c≤6+k ∧ b+e≤6+l ∧ 0<k+l ∧
    price m n w a c k b e l+price m n w b e l a c k+dp+dq≤2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ (j : Fin 2) (dp dq : Fin 3) (a c k l : Fin 7),
    possible dp.val dq.val 4 (6+j.val) 3 5 (2+j.val) a.val c.val k.val l.val=false := by
  intro j dp dq
  fin_cases j <;> fin_cases dp <;> fin_cases dq <;> decide +kernel

open scoped Classical
open private mask mask_add mask_disjoint neighbor_independent Independent residual_edge_frame
  volume_union independent_zero internal_sum FiveHighParts.induced_volume from AdjacentNine
open private root_sides from BicliqueRoot
open private central_row from FiveCenters
open private FullCycle.nonroot_budget from FullCycle
open private IsolatedHole.blocked IsolatedHole.Row from IsolatedHole
open private ResidualSupports.common_neighbor from Support13
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def deficit (x : V) := 8-G.degree x

private theorem charge (ht : G.CliqueFree 3) (L R F : Finset V) (p q : V) (m n w : ℕ)
    (row : IsolatedHole.Row G L R F)
    (wp : ∀ z,G.Adj z p → (mask G F z).card≤m)
    (wq : ∀ z,G.Adj z q → (mask G F z).card≤n)
    (wBoth : ∀ z,G.Adj z p → G.Adj z q → (mask G F z).card≤w) :
    let A := mask G L p
    let C := mask G L q
    let B := mask G R p
    let E := mask G R q
    price m n w A.card C.card (A∩C).card B.card E.card (B∩E).card ≤ ∑ z∈L,deficit G z := by
  classical
  intro A C B E
  have joint := card_union_add_card_inter B E
  have mono (X : Finset V) (x : V) (hX : X=mask G L x) (z) (zm : z∈X) : G.Adj z x := by
    exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (hX ▸ zm)).1).symm
  let I := A∩C
  let X := A\C
  let Y := C\A
  have common (z) (zm : z∈I) : B.card+E.card+1-(B∩E).card-w≤deficit G z := by
    obtain ⟨za,zc⟩ := mem_inter.mp zm
    have zp := mono A p rfl z za
    have zq := mono C q rfl z zc
    have bound := card_le_card (union_subset (IsolatedHole.blocked G ht R zp) (IsolatedHole.blocked G ht R zq))
    change (B∪E).card≤_ at bound
    have h := row z (mem_inter.mp za).2
    have width := wBoth z zp zq
    unfold deficit
    omega
  have first (z) (zm : z∈X) : B.card+1-m≤deficit G z := by
    have za := (mem_sdiff.mp zm).1
    have zp := mono A p rfl z za
    have h := row z (mem_inter.mp za).2
    have v := card_le_card (IsolatedHole.blocked G ht R zp)
    change B.card≤_ at v
    have width := wp z zp
    unfold deficit
    omega
  have second (z) (zm : z∈Y) : E.card+1-n≤deficit G z := by
    have zc := (mem_sdiff.mp zm).1
    have zq := mono C q rfl z zc
    have h := row z (mem_inter.mp zc).2
    have v := card_le_card (IsolatedHole.blocked G ht R zq)
    change E.card≤_ at v
    have width := wq z zq
    unfold deficit
    omega
  have dx : Disjoint X Y := Finset.disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  have di : Disjoint (X∪Y) I := Finset.disjoint_left.mpr (by
    intro z zm im
    exact (mem_union.mp zm).elim (fun x => (mem_sdiff.mp x).2 (mem_inter.mp im).2)
      (fun y => (mem_sdiff.mp y).2 (mem_inter.mp im).1))
  have sub : (X∪Y)∪I⊆L := union_subset (union_subset (sdiff_subset.trans inter_subset_right)
    (sdiff_subset.trans inter_subset_right)) (inter_subset_left.trans inter_subset_right)
  have bound := sum_le_sum_of_subset (f:=deficit G) sub
  rw [sum_union di,sum_union dx] at bound
  have hx := sum_le_sum first
  have hy := sum_le_sum second
  have hi := sum_le_sum common
  simp only [sum_const,Nat.nsmul_eq_mul] at hx hy hi
  have xb : X.card=A.card-(A∩C).card := by simp only [X,card_sdiff,inter_comm C A]
  have yb : Y.card=C.card-(A∩C).card := by simp only [Y,card_sdiff]
  rw [xb] at hx
  rw [yb] at hy
  change (A∩C).card* _ ≤ _ at hi
  unfold price
  omega

private theorem profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (F : Finset V) (defF : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ)
    (P Q : Finset V) (cover : P∪Q=F) (dis : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q)
    {p q : V} (pm : p∈P) (qm : q∈Q) (gap : ¬G.Adj p q)
    (m n w : ℕ)
    (wp : ∀ z,G.Adj z p → (mask G F z).card≤m)
    (wq : ∀ z,G.Adj z q → (mask G F z).card≤n)
    (wm : ∀ z,G.Adj z p → G.Adj z q → (mask G F z).card≤w) :
    ∃ (dp dq : Fin 3) (a c k l : Fin 7), possible dp.val dq.val
      (8-(mask G F p).card) (8-(mask G F q).card) m n w a.val c.val k.val l.val=true := by
  classical
  subst F
  let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K : Finset V := ({u,v}:Finset V)ᶜ
  let d := deficit G
  change P∪Q=F at cover
  have pf : p∈F := cover ▸ mem_union_left Q pm
  have qf : q∈F := cover ▸ mem_union_right P qm
  have ne : p≠q := fun eq => Finset.disjoint_left.mp dis pm (eq ▸ qm)
  obtain ⟨split,apart,uc,dc,iu,id'⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at split
  change Disjoint U D at apart
  change U.card=6 at uc
  change D.card=6 at dc
  have fb (x) (xf : x∈F) : x∈K := by
    have both : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact both.2 uv.symm
    · exact both.1 uv
  have info (z) (zm : z∈C) : z∈K ∧ z∉F :=
    ⟨mem_compl.mpr (mem_sdiff.mp zm).2,fun h => (mem_compl.mp h) (mem_sdiff.mp zm).1⟩
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  have disCF : Disjoint C ({p,q}:Finset V) := Finset.disjoint_left.mpr (by
    intro x xm xt
    rcases mem_insert.mp xt with eq|eq
    · exact (info x xm).2 (eq ▸ pf)
    · exact (info x xm).2 ((mem_singleton.mp eq) ▸ qf))
  have total : (∑ z∈U,d z)+(∑ z∈D,d z)+d p+d q≤2 := by
    have bound := sum_le_sum_of_subset (f:=d) (union_subset (show C⊆K from fun x h => (info x h).1)
      (insert_subset (fb p pf) (singleton_subset_iff.mpr (fb q qf))))
    rw [sum_union disCF,sum_pair ne,←split,sum_union apart] at bound
    change (∑ z∈K,d z)≤2 at budget
    omega
  have noCommon (z) (zf : z∈F) (zp : G.Adj z p) (zq : G.Adj z q) : False := by
    exact (mem_union.mp (cover.symm ▸ zf)).elim (fun h => ip z h p pm zp) (fun h => iq z h q qm zq)
  have side (z) (zp : G.Adj z p) (zq : G.Adj z q) : z∈C := by
    have outside : z∉F := fun h => noCommon z h zp zq
    have pn : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [F] using pf
    refine mem_sdiff.mpr ⟨by by_contra h; exact outside (mem_compl.mpr h),?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact pn.1 zp
    · exact pn.2 zp
  let J (x : V) := mask G F x
  have row (P Q : Finset V) (join : P∪Q=C) (pq : Disjoint P Q) (ip : Independent G P)
      (six : Q.card=6) (x) (xm : x∈P) : (Q\G.neighborFinset x).card+1=(J x).card+(8-G.degree x) := by
    have no : mask G P x=∅ := eq_empty_iff_forall_notMem.mpr fun i im =>
      ip x xm i (mem_inter.mp im).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
    have parts := mask_add G x P Q pq
    rw [join,no,card_empty,zero_add] at parts
    have xc : x∈C := join ▸ mem_union_left Q xm
    have center := central_row G sat.prop uv x xc
    change 1+(mask G C x).card+(J x).card=G.degree x at center
    have sub : (mask G Q x).card≤Q.card := card_le_card inter_subset_right
    have gap : (Q\G.neighborFinset x).card=Q.card-(mask G Q x).card := by simp only [card_sdiff,mask]
    have := cap x
    omega
  have rowU : IsolatedHole.Row G U D F := row U D split apart iu dc
  have rowD : IsolatedHole.Row G D U F := row D U ((union_comm ..).trans split) apart.symm id' uc
  let A := mask G U p
  let B := mask G D p
  let X := mask G U q
  let Y := mask G D q
  let k := (A∩X).card
  let l := (B∩Y).card
  have tallyL := charge G sat.prop U D F p q m n w rowU wp wq wm
  have tallyR := charge G sat.prop D U F p q m n w rowD wp wq wm
  change price m n w A.card X.card k B.card Y.card l≤∑ z∈U,d z at tallyL
  change price m n w B.card Y.card l A.card X.card k≤∑ z∈D,d z at tallyR
  have volume (x) (xf : x∈F) : (mask G U x).card+(mask G D x).card+d x+(mask G F x).card=8 := by
    have h := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1 x xf
    change (mask G C x).card+((mask G F x).card+d x)=8 at h
    rw [←split,mask_add G x U D apart] at h
    omega
  have vp := volume p pf
  have vq := volume q qf
  change A.card+B.card+d p+(mask G F p).card=8 at vp
  change X.card+Y.card+d q+(mask G F q).card=8 at vq
  have cols (x) (r s : V) (rs : G.Adj r s) (rn : ¬G.Adj r x) (sn : ¬G.Adj s x) :
      (mask G ((G.neighborFinset r).erase s) x).Nonempty := by
    have rx : r≠x := fun eq => sn (eq ▸ rs.symm)
    obtain ⟨z,rz,xz⟩ := ResidualSupports.common_neighbor G sat rx rn
    exact ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,mem_erase.mpr ⟨fun eq => sn (eq ▸ xz.symm),(G.mem_neighborFinset _ _).mpr rz⟩⟩⟩
  have hit (x) (xf : x∈F) : 0<(mask G U x).card ∧ 0<(mask G D x).card := by
    have h : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    exact ⟨card_pos.mpr (cols x u v uv h.1 h.2),card_pos.mpr (cols x v u uv.symm h.2 h.1)⟩
  have ⟨pa,pb⟩ : 0<A.card ∧ 0<B.card := hit p pf
  have ⟨px,py⟩ : 0<X.card ∧ 0<Y.card := hit q qf
  have join_size (L : Finset V) (six : L.card=6) :
      ((mask G L p)∪(mask G L q)).card≤6 := (card_le_card (union_subset inter_subset_right inter_subset_right)).trans_eq six
  have unA := join_size U uc
  have unB := join_size D dc
  change (A∪X).card≤6 at unA
  change (B∪Y).card≤6 at unB
  have ka : k≤A.card := card_le_card inter_subset_left
  have kx : k≤X.card := card_le_card inter_subset_right
  have lb : l≤B.card := card_le_card inter_subset_left
  have ly : l≤Y.card := card_le_card inter_subset_right
  have ax := card_union_add_card_inter A X
  have by' := card_union_add_card_inter B Y
  change (A∪X).card+k=A.card+X.card at ax
  change (B∪Y).card+l=B.card+Y.card at by'
  obtain ⟨z,pz,qz⟩ := ResidualSupports.common_neighbor G sat ne gap
  have zk : 0<k+l := by
    have mem (L : Finset V) (zm : z∈L) : 0<((mask G L p)∩(mask G L q)).card := card_pos.mpr
      ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pz,zm⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qz,zm⟩⟩⟩
    rcases mem_union.mp (split.symm ▸ side z pz.symm qz.symm) with zu|zd
    · have : 0<k := mem U zu; omega
    · have : 0<l := mem D zd; omega
  have a6 : A.card≤6 := (card_le_card (show A⊆U from inter_subset_right)).trans_eq uc
  have x6 : X.card≤6 := (card_le_card (show X⊆U from inter_subset_right)).trans_eq uc
  have b6 : B.card≤6 := (card_le_card (show B⊆D from inter_subset_right)).trans_eq dc
  have y6 : Y.card≤6 := (card_le_card (show Y⊆D from inter_subset_right)).trans_eq dc
  refine ⟨⟨d p,by omega⟩,⟨d q,by omega⟩,⟨A.card,by omega⟩,⟨X.card,by omega⟩,⟨k,by omega⟩,⟨l,by omega⟩,?_⟩
  have mb : 8-(mask G F p).card-d p-A.card=B.card := by omega
  have ny : 8-(mask G F q).card-d q-X.card=Y.card := by omega
  change possible (d p) (d q) (8-(mask G F p).card) (8-(mask G F q).card) m n w A.card X.card k l=true
  simp only [possible,mb,ny,decide_eq_true_eq]
  exact ⟨pa,pb,px,py,b6,y6,ka,kx,lb,ly,by omega,by omega,zk,by omega⟩

open private AttachmentCut.cover_count from AttachmentCut

-- Each absent edge contributes once to the sum on either side.
private theorem count_missing (P Q : Finset V) :
    (∑ x∈P,(Q\G.neighborFinset x).card)+(∑ x∈P,(mask G Q x).card)=P.card*Q.card := by
  classical
  rw [←sum_add_distrib]
  have tally (x : V) : (Q\G.neighborFinset x).card+(mask G Q x).card=Q.card := by
    rw [card_sdiff]
    exact Nat.sub_add_cancel (card_le_card inter_subset_right)
  simp_rw [tally]
  simp

private theorem all_at (A B : Finset V) (total : (∑ x∈A,(B\G.neighborFinset x).card)=3)
    {p : V} (pa : p∈A) (large : 3≤(B\G.neighborFinset p).card) :
    ∀ x∈A,x≠p → ∀ y∈B,G.Adj x y := by
  classical
  have s := sum_erase_add A (fun x => (B\G.neighborFinset x).card) pa
  have zero : (∑ x∈A.erase p,(B\G.neighborFinset x).card)=0 := by omega
  intro x xa xp y yb
  have e := sum_eq_zero_iff.mp zero x (mem_erase.mpr ⟨xp,xa⟩)
  by_contra no
  have pos : 0<(B\G.neighborFinset x).card := card_pos.mpr
    ⟨y,mem_sdiff.mpr ⟨yb,fun h => no ((G.mem_neighborFinset _ _).mp h)⟩⟩
  omega

/-- In a three-by-five bipartite residual with twelve edges, its three
missing cross pairs share one vertex. This uses no hypothesis about a
maximum cut or a hypothetical counterexample. -/
theorem adjacent_sevens_twelve_three_five_star_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q → P.card=3 → Q.card=5 →
      (∀ i∈P,∀ j∈P,¬G.Adj i j) → (∀ i∈Q,∀ j∈Q,¬G.Adj i j) →
      (∃ p∈P,∀ x∈P,x≠p → ∀ y∈Q,G.Adj x y) ∨
        (∃ q∈Q,∀ y∈Q,y≠q → ∀ x∈P,G.Adj x y) := by
  classical
  intro F size P Q cover dis pc qc ip iq
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have count := volume_union G P Q dis
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [cover,vol,size,independent_zero G P ip,independent_zero G Q iq] at count
  have countP := count_missing G P Q
  have countQ := count_missing G Q P
  rw [pc,qc,←internal_sum G Q P] at countP
  rw [pc,qc] at countQ
  have hp : (∑ x∈P,(Q\G.neighborFinset x).card)=3 := by omega
  have hq : (∑ x∈Q,(P\G.neighborFinset x).card)=3 := by omega
  by_cases starP : ∃ p∈P,3≤(Q\G.neighborFinset p).card
  · obtain ⟨p,pm,h⟩ := starP
    exact Or.inl ⟨p,pm,all_at G P Q hp pm h⟩
  by_cases starQ : ∃ q∈Q,3≤(P\G.neighborFinset q).card
  · obtain ⟨q,qm,h⟩ := starQ
    exact Or.inr ⟨q,qm,fun y ym ne x xm => (all_at G Q P hq qm h y ym ne x xm).symm⟩
  have one : ∃ p∈P,(Q\G.neighborFinset p).card=1 := by
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp pc
    subst P
    simp only [sum_insert (by simp [ab,ac] : a∉({b,c}:Finset V)),
      sum_insert (by simp [bc] : b∉({c}:Finset V)),sum_singleton] at hp
    by_contra! no
    have vals (x) (xm : x∈({a,b,c}:Finset V)) :
        (Q\G.neighborFinset x).card=0 ∨ (Q\G.neighborFinset x).card=2 := by
      have h := no x xm
      have high : ¬3≤(Q\G.neighborFinset x).card := fun k => starP ⟨x,xm,k⟩
      omega
    have := vals a (by simp)
    have := vals b (by simp)
    have := vals c (by simp)
    omega
  obtain ⟨p,pm,one⟩ := one
  obtain ⟨q,eq⟩ := card_eq_one.mp one
  have gapmem : q∈Q\G.neighborFinset p := eq.symm ▸ mem_singleton_self q
  obtain ⟨qm,nq⟩ := mem_sdiff.mp gapmem
  have gap : ¬G.Adj p q := fun h => nq ((G.mem_neighborFinset _ _).mpr h)
  let j := (P\G.neighborFinset q).card
  have pos : 0<j := card_pos.mpr ⟨p,mem_sdiff.mpr ⟨pm,fun h => gap ((G.mem_neighborFinset _ _).mp h).symm⟩⟩
  have small : j≤2 := by by_contra! hi; exact starQ ⟨q,qm,hi⟩
  have inside (A : Finset V) (ia : Independent G A) {a : V} (am : a∈A) : mask G A a=∅ :=
    eq_empty_iff_forall_notMem.mpr fun z zm => ia a am z (mem_inter.mp zm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1)
  have sideCount (A B : Finset V) (join : A∪B=F) (ab : Disjoint A B) (ia : Independent G A) {a : V} (am : a∈A) :
      (mask G F a).card+(B\G.neighborFinset a).card=B.card := by
    have h := mask_add G a A B ab
    rw [join,inside A ia am,card_empty,zero_add] at h
    rw [h,card_sdiff]
    change (mask G B a).card+(B.card-(mask G B a).card)=B.card
    exact Nat.add_sub_of_le (card_le_card inter_subset_right)
  have pd := sideCount P Q cover dis ip pm
  have qd := sideCount Q P ((union_comm ..).trans cover) dis.symm iq qm
  rw [qc,one] at pd
  change (mask G F q).card+j=P.card at qd
  rw [pc] at qd
  have maxdeg (x) (xf : x∈F) : (mask G F x).card≤5 := by
    rcases mem_union.mp (cover.symm ▸ xf) with m|m
    · have := sideCount P Q cover dis ip m; omega
    · have := sideCount Q P ((union_comm ..).trans cover) dis.symm iq m; omega
  have width (z : V) : (mask G F z).card≤5 := by
    let I := mask G F z
    have sub : I⊆F := inter_subset_right
    have ind : Independent G I := fun a am b bm => neighbor_independent G sat.prop z a b (mem_inter.mp am).1 (mem_inter.mp bm).1
    have coverBound := (AttachmentCut.cover_count G F I sub ind).2
    have upper := sum_le_sum (s:=F\I) (fun i im => maxdeg i (mem_sdiff.mp im).1)
    rw [sum_const,card_sdiff_of_subset sub,fc,Nat.nsmul_eq_mul] at upper
    change I.card≤5
    omega
  have avoid (z a : V) (za : G.Adj z a) : mask G F z ⊆ F\G.neighborFinset a := by
    intro i im
    exact mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun ai => neighbor_independent G sat.prop z a i
      ((G.mem_neighborFinset _ _).mpr za) (mem_inter.mp im).1 ((G.mem_neighborFinset _ _).mp ai)⟩
  have both (z) (zp : G.Adj z p) (zq : G.Adj z q) : (mask G F z).card≤1+j := by
    have sub : mask G F z⊆(P\G.neighborFinset q)∪(Q\G.neighborFinset p) := by
      intro i im
      exact (mem_union.mp (cover.symm ▸ (mem_inter.mp im).2)).elim
        (fun a => mem_union_left _ (mem_sdiff.mpr ⟨a,(mem_sdiff.mp (avoid z q zq im)).2⟩))
        (fun b => mem_union_right _ (mem_sdiff.mpr ⟨b,(mem_sdiff.mp (avoid z p zp im)).2⟩))
    have h := (card_le_card sub).trans (card_union_le ..)
    change _≤j+(Q\G.neighborFinset p).card at h
    omega
  have leftWidth (z) (zp : G.Adj z p) : (mask G F z).card≤3 := by
    by_cases zq : G.Adj z q
    · have := both z zp zq; omega
    have sub : mask G F z⊆P := by
      intro i im
      apply (mem_union.mp (cover.symm ▸ (mem_inter.mp im).2)).resolve_right
      intro iq'
      have hi : i∈Q\G.neighborFinset p := mem_sdiff.mpr ⟨iq',(mem_sdiff.mp (avoid z p zp im)).2⟩
      have e : i=q := mem_singleton.mp (eq ▸ hi)
      exact zq (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
    exact (card_le_card sub).trans_eq pc
  obtain ⟨dp,dq,a,c,k,l,feasible⟩ := profile G sat order mass cap uv du dv F rfl P Q cover dis ip iq pm qm gap
    3 5 (1+j) leftWidth (fun z _ => width z) both
  have impossible := table ⟨j-1,by omega⟩ dp dq a c k l
  change possible dp.val dq.val 4 (6+(j-1)) 3 5 (2+(j-1)) a.val c.val k.val l.val=false at impossible
  rw [show 8-(mask G F p).card=4 by omega,show 8-(mask G F q).card=6+(j-1) by omega,
    show 1+j=2+(j-1) by omega,impossible] at feasible
  contradiction

#print axioms adjacent_sevens_twelve_three_five_star_86
/-- Given an independent residual five-set, two disjoint missing cross
pairs force a cut with at most sixteen monochromatic undirected edges in the
whole graph. No independence assumption on the three other vertices is needed. -/
theorem adjacent_sevens_twelve_disjoint_missing_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∀ I⊆F,I.card=5 → (∀ x∈I,∀ y∈I,¬G.Adj x y) →
      ∀ p∈F\I,∀ r∈F\I,p≠r → ∀ q∈I,∀ t∈I,q≠t → ¬G.Adj p q → ¬G.Adj r t →
      ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro F size I sub five ind p pm r rm pr q qm t tm qt pq rt
  rcases AttachmentCut.adjacent_sevens_twelve_five_set_86 G sat order mass cap uv du dv size I sub five ind with free|cut
  · have eight : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
    have three : (F\I).card=3 := by rw [card_sdiff_of_subset sub,eight,five]
    have star := adjacent_sevens_twelve_three_five_star_86 G sat order mass cap uv du dv size (F\I) I
      (sdiff_union_of_subset sub) disjoint_sdiff.symm three five free ind
    exfalso
    rcases star with ⟨x,_,all⟩|⟨y,_,all⟩
    · by_cases px : p=x
      · exact rt (all r rm (px ▸ pr.symm) t tm)
      · exact pq (all p pm px q qm)
    · by_cases qy : q=y
      · exact rt (all t tm (qy ▸ qt.symm) r rm)
      · exact pq (all q qm qy p pm)
  · exact cut

#print axioms adjacent_sevens_twelve_disjoint_missing_cut_86
end PairCharge
end Erdos23AdjacentNine
