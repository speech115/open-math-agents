import SmallCover

/-! An incomparable pair of residual neighbourhoods on the two-vertex
side gives an explicit global cut. The only surviving two-by-six shapes
have both isolated vertices on the six-vertex side. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.CoverTwins
open private mask mask_add mask_disjoint internal_sum residual_edge_frame Independent neighbor_independent
  volume_union independent_zero FiveHighParts.induced_volume from AdjacentNine
open private root_sides from BicliqueRoot
open private FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor from Support13
open private PairCharge.charge PairCharge.price PairCharge.possible PairCharge.deficit from PairCharge
open private TwelveResidual.central_pairs from CubicResidual
open private SmallCover.parts from SmallCover
open private AttachmentCut.augment AttachmentCut.pair_edges AttachmentCut.cover_count from AttachmentCut

-- At a missing pair of residual degrees four and at most one, the
-- narrower endpoint can have at most three common neighbours if full,
-- and at most two if it is one degree short.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem overlap : ∀ (j : Fin 2) (dp dq : Fin 3) (a c k l : Fin 7),
    PairCharge.possible dp.val dq.val 4 (7+j.val) 3 6 3 a.val c.val k.val l.val=true →
      dp.val≤1 ∧ k.val+l.val+dp.val≤3 := by
  intro j dp dq
  fin_cases j <;> fin_cases dp <;> fin_cases dq <;> decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private def fits (m room dp dq extra a c k l : ℕ) : Bool :=
  let b := 4-dp-a
  let e := room-dq-c
  PairCharge.possible dp dq 4 room m 6 m a c k l &&
    decide (PairCharge.price m 6 m a c k b e l+PairCharge.price m 6 m b e l a c k+dp+dq+extra≤2)

-- A full isolate exhausts the allowance for deficit at the other
-- isolate. The only exception to the desired overlap inequality puts
-- at least five neighbours on one side and a shared neighbour opposite.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem isolate_overlap : ∀ (dp dq extra : Fin 3) (a c k l : Fin 7),
    fits 4 8 dp dq extra a c k l=true →
    let e := 8-dq.val-c.val
    (dq.val=0 → extra.val=0) ∧ ((extra.val=0 → dq.val=0) → dp.val≤1 ∧
      (k.val+l.val+dp.val≤3 ∨ (2≤c.val ∧ 5≤e ∧ 0<k.val) ∨ (2≤e ∧ 5≤c.val ∧ 0<l.val))) := by
  intro dp dq extra
  fin_cases dp <;> fin_cases dq <;> fin_cases extra <;> decide +kernel

private theorem profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (F : Finset V) (defF : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ)
    (P Q : Finset V) (cover : P∪Q=F) (dis : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q)
    {p q : V} (pm : p∈P) (qm : q∈Q) (gap : ¬G.Adj p q)
    (four : (mask G F p).card=4) (room m : ℕ) (rq : (mask G F q).card+room=8)
    (wp : ∀ z,G.Adj z p → (mask G F z).card≤m) (wq : ∀ z,G.Adj z q → (mask G F z).card≤6)
    (Z : Finset V) (zf : Z⊆F) (off : Disjoint ({p,q}:Finset V) Z) :
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    ∃ (dp dq : Fin 3) (a c k l : Fin 7),
      fits m room dp dq (∑ z∈Z,(8-G.degree z)) a c k l=true ∧
      dp.val=8-G.degree p ∧ dq.val=8-G.degree q ∧
      (G.neighborFinset q∩G.neighborFinset p).card=k.val+l.val ∧
      (mask G U q).card=c.val ∧ (mask G D q).card=room-dq.val-c.val ∧
      (mask G U p∩mask G U q).card=k.val ∧ (mask G D p∩mask G D q).card=l.val := by
  classical
  subst F
  let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
  change (mask G F p).card=4 at four
  change (mask G F q).card+room=8 at rq
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K : Finset V := ({u,v}:Finset V)ᶜ
  let d := PairCharge.deficit G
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
  have extraDis : Disjoint (C∪{p,q}) Z := disjoint_union_left.mpr
    ⟨disjoint_left.mpr (fun z zc zz => (info z zc).2 (zf zz)),off⟩
  have kz : Z⊆K := fun z zz => fb z (zf zz)
  have total : (∑ z∈U,d z)+(∑ z∈D,d z)+d p+d q+(∑ z∈Z,d z)≤2 := by
    have bound := sum_le_sum_of_subset (f:=d) (union_subset (union_subset (show C⊆K from fun x h => (info x h).1)
      (insert_subset (fb p pf) (singleton_subset_iff.mpr (fb q qf)))) kz)
    rw [sum_union extraDis,sum_union disCF,sum_pair ne,←split,sum_union apart] at bound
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
  obtain ⟨rowU,rowD⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  let A := mask G U p
  let B := mask G D p
  let X := mask G U q
  let Y := mask G D q
  let k := (A∩X).card
  let l := (B∩Y).card
  have tallyL := PairCharge.charge G sat.prop U D F p q m 6 m rowU wp wq (fun z zp _ => wp z zp)
  have tallyR := PairCharge.charge G sat.prop D U F p q m 6 m rowD wp wq (fun z zp _ => wp z zp)
  change PairCharge.price m 6 m A.card X.card k B.card Y.card l≤∑ z∈U,d z at tallyL
  change PairCharge.price m 6 m B.card Y.card l A.card X.card k≤∑ z∈D,d z at tallyR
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

  have mb : 4-d p-A.card=B.card := by omega
  have ny : room-d q-X.card=Y.card := by omega
  have valid : PairCharge.possible (d p) (d q) 4 room m 6 m A.card X.card k l=true := by
    simp only [PairCharge.possible,mb,ny,decide_eq_true_eq]
    exact ⟨pa,pb,px,py,b6,y6,ka,kx,lb,ly,by omega,by omega,zk,by omega⟩
  let common := G.neighborFinset q∩G.neighborFinset p
  have eq : common=(A∩X)∪(B∩Y) := by
    ext z
    have cen (zq : G.Adj q z) (zp : G.Adj p z) : z∈U ∨ z∈D :=
      mem_union.mp (split.symm ▸ side z zp.symm zq.symm)
    simp only [common,A,X,B,Y,mask,mem_union,mem_inter,mem_neighborFinset]
    constructor
    · rintro ⟨zq,zp⟩
      exact (cen zq zp).elim (fun h => Or.inl ⟨⟨zp,h⟩,zq,h⟩) (fun h => Or.inr ⟨⟨zp,h⟩,zq,h⟩)
    · rintro (⟨⟨zp,_⟩,zq,_⟩|⟨⟨zp,_⟩,zq,_⟩) <;> exact ⟨zq,zp⟩
  have size : common.card=k+l := by
    rw [eq,card_union_of_disjoint (apart.mono (inter_subset_left.trans (show A⊆U from inter_subset_right))
      (inter_subset_left.trans (show B⊆D from inter_subset_right)))]
  refine ⟨⟨d p,by omega⟩,⟨d q,by omega⟩,⟨A.card,by omega⟩,⟨X.card,by omega⟩,⟨k,by omega⟩,⟨l,by omega⟩,
    ?_,rfl,rfl,size,rfl,ny.symm,rfl,rfl⟩
  change fits m room (d p) (d q) (∑ z∈Z,d z) A.card X.card k l=true
  simp only [fits,valid,mb,ny,Bool.true_and,decide_eq_true_eq]
  omega

private theorem common_bound (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (F : Finset V) (defF : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ)
    (P Q : Finset V) (cover : P∪Q=F) (dis : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q)
    {p q : V} (pm : p∈P) (qm : q∈Q) (gap : ¬G.Adj p q)
    (four : (mask G F p).card=4) (low : (mask G F q).card≤1)
    (wp : ∀ z,G.Adj z p → (mask G F z).card≤3)
    (wq : ∀ z,G.Adj z q → (mask G F z).card≤6) :
    7≤G.degree p ∧ (G.neighborFinset q∩G.neighborFinset p).card+(8-G.degree p)≤3 := by
  classical
  let j : Fin 2 := ⟨1-(mask G F q).card,by omega⟩
  have val : (mask G F q).card+(7+j.val)=8 := by dsimp [j]; omega
  obtain ⟨dp,dq,a,c,k,l,v,hd,_,hc,_⟩ := profile G sat order mass cap uv du dv F defF P Q cover dis ip iq
    pm qm gap four (7+j.val) 3 val wp wq ∅ (empty_subset _) (by simp)
  have t := overlap j dp dq a c k l (Bool.and_eq_true_iff.mp v).1
  omega

private theorem four_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v p : V} (uv : G.Adj u v) (F : Finset V) (defF : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ)
    (I : Finset V) (fi : I⊆F) (free : Independent G I) (pf : p∈F) (pi : p∉I)
    (fdeg : (mask G F p).card=4) (holes : (I\G.neighborFinset p).card=2)
    (paid : ∀ r∈I\G.neighborFinset p,7≤G.degree p ∧ (G.neighborFinset r∩G.neighborFinset p).card+(8-G.degree p)≤3) :
    ∃ c : V → Bool,lossOn G univ c≤(if G.degree p=8 then 32 else 34) := by
  classical
  let N := G.neighborFinset p
  let H := I\N
  let R : Finset V := {u,v}
  let T := R∪H
  let W := N∪T
  change H.card=2 at holes
  change ∀ r∈H,7≤G.degree p ∧ (G.neighborFinset r∩N).card+(8-G.degree p)≤3 at paid
  have total := sum_le_sum (s:=H) (fun r rh => (paid r rh).2)
  rw [sum_add_distrib,sum_const,sum_const,holes,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at total
  obtain ⟨r,rh⟩ := card_pos.mp (show 0<H.card by omega)
  have hp := (paid r rh).1
  have noR (x) (xf : x∈F) : x∉R := by
    obtain ⟨ux,vx⟩ : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [defF] using xf
    simp only [R,mem_insert,mem_singleton]; rintro (rfl|rfl)
    · exact vx uv.symm
    · exact ux uv
  have sepRH : Disjoint R H := disjoint_left.mpr (fun z zr zh => noR z (fi (mem_sdiff.mp zh).1) zr)
  have pn : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [defF] using pf
  have dn : Disjoint N T := disjoint_union_right.mpr ⟨by
    simp [N,R,disjoint_insert_right,G.adj_comm p u,G.adj_comm p v,pn.1,pn.2],disjoint_sdiff⟩
  have cut := AttachmentCut.augment G sat.prop order mass cap p T dn
  dsimp only at cut
  have tc : T.card=4 := by rw [show T=R∪H from rfl,card_union_of_disjoint sepRH,show R.card=2 from card_pair uv.ne,holes]
  have atRoot (z) (zh : z∈H) : (mask G R z).card=0 := by
    have zf := fi (mem_sdiff.mp zh).1
    obtain ⟨uz,vz⟩ : ¬G.Adj u z ∧ ¬G.Adj v z := by simpa [defF] using zf
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro i im
    have edge := ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1).symm
    rcases mem_insert.mp (mem_inter.mp im).2 with rfl|h
    · exact uz edge
    · exact vz ((mem_singleton.mp h) ▸ edge)
  have vol (S : Finset V) : (∑ z∈S,(mask G S z).card)=2*(G.induce (S:Set V)).edgeFinset.card := FiveHighParts.induced_volume G S
  have inner := volume_union G R H sepRH
  rw [vol,vol,show (G.induce (R:Set V)).edgeFinset.card=1 from AttachmentCut.pair_edges G uv,
    independent_zero G H (fun r hr s hs => free r (mem_sdiff.mp hr).1 s (mem_sdiff.mp hs).1),sum_eq_zero atRoot] at inner
  have edges : (G.induce (T:Set V)).edgeFinset.card=1 := by change 2*(G.induce (T:Set V)).edgeFinset.card=_ at inner; omega
  have outside : p∈Wᶜ := by
    apply mem_compl.mpr; intro h
    rcases mem_union.mp h with n|t
    · exact G.loopless.irrefl p ((G.mem_neighborFinset _ _).mp n)
    · exact (mem_union.mp t).elim (noR p pf) (fun h => pi (mem_sdiff.mp h).1)
  have d := single_le_sum (f:=fun z => 8-G.degree z) (fun _ _ => Nat.zero_le _) outside
  rw [tc,edges,show T=R∪H from rfl,sum_union sepRH,show R={u,v} from rfl,sum_pair uv.ne] at cut
  have sums := SmallCover.parts G sat.prop uv p
  dsimp only at sums
  rw [←defF] at sums
  change _+_+(mask G F p).card=_ at sums
  rw [fdeg] at sums
  simp only [mask,inter_comm (G.neighborFinset p)] at sums
  change (G.neighborFinset u∩N).card+(G.neighborFinset v∩N).card+4=G.degree p at sums
  let c (z : V) := decide (z∈W)
  change lossOn G univ c+16*(G.degree p+4)+2*(∑ z∈Wᶜ,(8-G.degree z))=
    180+4*(1+(((G.neighborFinset u∩N).card+(G.neighborFinset v∩N).card)+∑ z∈H,(G.neighborFinset z∩N).card)) at cut
  have capP := cap p
  exact ⟨c,by split <;> omega⟩

/-- If one residual centre sees four leaves of an independent six-set
and the other sees a leaf outside those four, there is a global cut
with at most seventeen deletions, provided the latter sees at least two. -/
theorem adjacent_sevens_incomparable_hub_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ I⊆F,I.card=6 → (∀ i∈I,∀ j∈I,¬G.Adj i j) →
    ∀ p b : V,p≠b → F\I={p,b} → ¬G.Adj p b →
    (G.neighborFinset p∩I).card=4 → 2≤(G.neighborFinset b∩I).card →
    (∃ y∈I,G.Adj b y ∧ ¬G.Adj p y) →
    ∃ c : V → Bool,lossOn G univ c≤(if G.degree p=8 then 32 else 34) := by
  classical
  intro F I fi ic free p b pb pair gap four two ⟨y,yi,by',py⟩
  let P : Finset V := {p,b}
  let N := G.neighborFinset p
  let H := I\N
  have join : P∪I=F := by rw [show P=F\I from pair.symm]; exact sdiff_union_of_subset fi
  have sep : Disjoint P I := by rw [show P=F\I from pair.symm]; exact disjoint_sdiff.symm
  have pm : p∈P := mem_insert_self _ _
  have bm : b∈P := mem_insert_of_mem (mem_singleton_self _)
  have pf : p∈F := join ▸ mem_union_left _ pm
  have pi : p∉I := disjoint_left.mp sep pm
  have ip : Independent G P := by
    intro i hi j hj
    simp only [P,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact gap | exact fun h => gap h.symm
  have same : N∩I=N∩F := by
    apply Subset.antisymm (inter_subset_inter_left fi)
    intro z zm
    obtain ⟨pz,zf⟩ := mem_inter.mp zm
    exact mem_inter.mpr ⟨pz,(mem_union.mp (join.symm ▸ zf)).resolve_left (fun zp => ip p pm z zp ((G.mem_neighborFinset _ _).mp pz))⟩
  have fdeg : (mask G F p).card=4 := by change (N∩F).card=4; rw [←same]; exact four
  have holes : H.card=2 := by
    dsimp only [H]; rw [card_sdiff,show (N∩I).card=4 from four,ic]
  have wide (x : V) (xp : G.Adj x p) : (mask G F x).card≤3 := by
    have sub : mask G F x⊆P∪H := by
      intro z zm
      rcases mem_union.mp (join.symm ▸ (mem_inter.mp zm).2) with zp|zi
      · exact mem_union_left _ zp
      · exact mem_union_right _ (mem_sdiff.mpr ⟨zi,fun pz => neighbor_independent G sat.prop x p z ((G.mem_neighborFinset _ _).mpr xp)
          (mem_inter.mp zm).1 ((G.mem_neighborFinset _ _).mp pz)⟩)
    have yh : y∈H := mem_sdiff.mpr ⟨yi,fun h => py ((G.mem_neighborFinset _ _).mp h)⟩
    have strict : mask G F x≠P∪H := by
      intro eq
      have hb : b∈mask G F x := eq ▸ mem_union_left _ bm
      have hy : y∈mask G F x := eq ▸ mem_union_right _ yh
      exact neighbor_independent G sat.prop x b y (mem_inter.mp hb).1 (mem_inter.mp hy).1 by'
    have lt := card_lt_card (ssubset_of_subset_of_ne sub strict)
    have le := card_union_le P H
    have pc : P.card=2 := card_pair pb
    omega
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have allwidth (x : V) : (mask G F x).card≤6 := by
    by_cases xp : G.Adj x p
    · exact (wide _ xp).trans (by decide)
    by_cases xb : G.Adj x b
    · have sz := card_le_card (s:=mask G F x∪mask G F b) (union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint (mask_disjoint G sat.prop F xb),fc] at sz
      have hi := two.trans (card_le_card (inter_subset_inter_left (s:=G.neighborFinset b) fi))
      change 2≤(mask G F b).card at hi
      omega
    have sub : mask G F x⊆I := by
      intro z zm
      have no : z∉P := by
        rintro h
        have ad := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
        exact (mem_insert.mp h).elim (fun e => xp (e ▸ ad)) (fun e => xb ((mem_singleton.mp e) ▸ ad))
      exact (mem_union.mp (join.symm ▸ (mem_inter.mp zm).2)).resolve_left no
    exact (card_le_card sub).trans_eq ic
  have paid (r) (rh : r∈H) : 7≤G.degree p ∧ (G.neighborFinset r∩N).card+(8-G.degree p)≤3 := by
    obtain ⟨ri,rn⟩ := mem_sdiff.mp rh
    have pr : ¬G.Adj p r := fun a => rn ((G.mem_neighborFinset _ _).mpr a)
    have small : mask G F r⊆{b} := by
      intro z zm
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
      have zp : z∈P := (mem_union.mp (join.symm ▸ (mem_inter.mp zm).2)).resolve_right (fun zi => free r ri z zi adj)
      exact (mem_insert.mp zp).resolve_left (fun eq => pr (eq ▸ adj.symm))
    apply common_bound G sat order mass cap uv du dv F rfl P I join sep ip free pm ri pr fdeg
      ((card_le_card small).trans_eq (card_singleton b)) wide (fun x _ => allwidth x)
  exact four_cut G sat order mass cap uv F rfl I fi free pf pi fdeg holes paid

#print axioms adjacent_sevens_incomparable_hub_cut_86

/-- In the two-by-six branch, only a complete two-by-four bipartite graph
or that graph with one edge deleted can survive, with two isolated vertices
in both cases. The neighbourhoods below are taken inside the six-set. -/
theorem adjacent_sevens_two_six_nested_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ I⊆F,I.card=6 → (∀ i∈I,∀ j∈I,¬G.Adj i j) →
    ∀ p q : V,p≠q → F\I={p,q} → ¬G.Adj p q →
    let J := fun x => G.neighborFinset x∩I
    ∃ s t : V,{s,t}=({p,q}:Finset V) ∧ (J s).card=4 ∧ J t⊆J s ∧
      ((J t).card=3 ∨ (J t).card=4) ∧
      (I\J s).card=2 ∧ ∀ z∈I\J s,G.neighborFinset z∩F=∅ := by
  classical
  intro bad F I fi ic free p q pq pair gap J
  have bounds := (SmallCover.adjacent_sevens_two_six_obstruction_86 G sat order mass cap uv du dv bad I fi ic free p q pq pair gap).2
  obtain ⟨s,t,st,orient,off,four,other⟩ : ∃ s t : V,s≠t ∧ ({s,t}:Finset V)={p,q} ∧ ¬G.Adj s t ∧
      (J s).card=4 ∧ ((J t).card=3 ∨ (J t).card=4) := by
    rcases bounds with h|h|h
    · exact ⟨q,p,pq.symm,pair_comm ..,fun e => gap e.symm,h.2,Or.inl h.1⟩
    · exact ⟨p,q,pq,rfl,gap,h.1,Or.inl h.2⟩
    · exact ⟨p,q,pq,rfl,gap,h.1,Or.inr h.2⟩
  have ordered : F\I={s,t} := pair.trans orient.symm
  have nested : J t⊆J s := by
    intro y ym
    by_contra miss
    have yt : G.Adj t y := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    have yi := (mem_inter.mp ym).2
    have ys : ¬G.Adj s y := fun e => miss (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,yi⟩)
    have low : 2≤(J t).card := by omega
    obtain ⟨c,cut⟩ := adjacent_sevens_incomparable_hub_cut_86 G sat order mass cap uv du dv I fi ic free s t st ordered off
      four low ⟨y,yi,yt,ys⟩
    exact bad ⟨c,cut.trans (by split <;> decide)⟩
  refine ⟨s,t,orient,four,nested,other,?_,?_⟩
  · rw [card_sdiff_of_subset (show J s⊆I from inter_subset_right),four,ic]
  · intro z zm
    obtain ⟨zi,zs⟩ := mem_sdiff.mp zm
    apply eq_empty_iff_forall_notMem.mpr
    intro w wm
    obtain ⟨zw,wf⟩ := mem_inter.mp wm
    have edge := (G.mem_neighborFinset _ _).mp zw
    have wi : w∉I := fun wi => free z zi w wi edge
    have h : w∈({s,t}:Finset V) := ordered ▸ mem_sdiff.mpr ⟨wf,wi⟩
    rcases mem_insert.mp h with rfl|hw
    · exact zs (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,zi⟩)
    · rw [mem_singleton.mp hw] at edge
      exact zs (nested (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,zi⟩))

#print axioms adjacent_sevens_two_six_nested_86

/-- In either remaining shape, a vertex seeing five vertices on one root
side and at least two on the other cannot share a neighbour on the latter
side with the centre of residual degree four. -/
theorem adjacent_sevens_five_opposite_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    ∀ I⊆F,I.card=6 → ∀ p b : V,F\I={p,b} →
    (G.neighborFinset p∩I).card=4 → 3≤(G.neighborFinset b∩I).card →
    ∀ r : V,5≤(G.neighborFinset r∩D).card → 2≤(G.neighborFinset r∩U).card →
      ¬∃ x∈U,G.Adj p x ∧ G.Adj r x := by
  classical
  intro F U D I fi ic p b pair four three r five two ⟨x,xu,px,rx⟩
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let J := mask G F
  let d (z : V) := 8-G.degree z
  obtain ⟨join,apart,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at apart
  change U.card=6 at uc
  change D.card=6 at dc
  obtain ⟨rowU,rowD⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have row (L R : Finset V) (rc : R.card=6)
      (calcRow : ∀ z∈L,(R\G.neighborFinset z).card+1=(J z).card+d z) (z) (zm : z∈L) :
      (mask G R z).card+(J z).card+d z=7 := by
    have count := calcRow z zm
    have split : (R\G.neighborFinset z).card+(mask G R z).card=6 := by
      rw [←rc]; simp [mask,card_sdiff_add_card_inter,inter_comm]
    omega
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have avoiding {a z : V} (az : G.Adj a z) : Disjoint (J z) (mask G I a) :=
    (mask_disjoint G sat.prop F az.symm).mono_right (inter_subset_inter_left fi)
  have fit {a z : V} (az : G.Adj a z) : (J z).card+(mask G I a).card≤8 := by
    rw [←card_union_of_disjoint (avoiding az),←fc]
    exact card_le_card (union_subset inter_subset_right (inter_subset_right.trans fi))
  let E := D\G.neighborFinset r
  have ec : E.card≤1 := by
    change (D\G.neighborFinset r).card≤1
    rw [card_sdiff,dc]; omega
  have into {z : V} (rz : G.Adj r z) : mask G D z⊆E := by
    intro j jm
    exact mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun rj => neighbor_independent G sat.prop r z j
      ((G.mem_neighborFinset _ _).mpr rz) rj ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
  have wx := fit px
  change (J x).card+(G.neighborFinset p∩I).card≤8 at wx
  have cx := (card_le_card (into rx)).trans ec
  have vx := row U D dc rowU x xu
  have xc : x∈C := join ▸ mem_union_left _ xu
  have budget : ∀ B⊆C,(∑ z∈B,d z)≤2 := by
    intro B sub
    exact FullCycle.nonroot_budget G order mass cap uv du dv B
      (disjoint_left.mpr (fun z zr zb => (mem_sdiff.mp (sub zb)).2 zr))
  have dx : d x≤2 := by simpa using budget {x} (singleton_subset_iff.mpr xc)
  have xwidth : (J x).card=4 := by omega
  have xcross : (mask G D x).card=1 := by omega
  have full (z : V) (zc : z∈C) (ne : x≠z) : d z=0 := by
    have q := budget {x,z} (insert_subset xc (singleton_subset_iff.mpr zc))
    rw [sum_pair ne] at q
    omega
  have leftPair : ({p,b}:Finset V)⊆J x := by
    have inside : J x∪mask G I p⊆F := union_subset inter_subset_right (inter_subset_right.trans fi)
    have cover : J x∪mask G I p=F := eq_of_subset_of_card_le inside (by
      rw [card_union_of_disjoint (avoiding px),fc,xwidth,show (mask G I p).card=4 from four])
    intro z zm
    have off : z∈F\I := pair.symm ▸ zm
    exact (mem_union.mp (cover.symm ▸ (mem_sdiff.mp off).1)).resolve_right (fun h => (mem_sdiff.mp off).2 (mem_inter.mp h).2)
  obtain ⟨h,hm,hx⟩ := exists_mem_ne (s:=G.neighborFinset r∩U) (by omega) x
  obtain ⟨rh,hu⟩ := mem_inter.mp hm
  have rh' := (G.mem_neighborFinset _ _).mp rh
  have hc : h∈C := join ▸ mem_union_left _ hu
  have dh := full h hc hx.symm
  have vh := row U D dc rowU h hu
  have ch := (card_le_card (into rh')).trans ec
  have wh : 6≤(J h).card := by omega
  have subI : J h⊆I := by
    intro z zm
    by_contra no
    have off : z∈F\I := mem_sdiff.mpr ⟨(mem_inter.mp zm).2,no⟩
    rw [pair,mem_insert,mem_singleton] at off
    have ad := ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1).symm
    rcases off with rfl|rfl
    · have w := fit ad; change (J h).card+(G.neighborFinset z∩I).card≤8 at w; omega
    · have w := fit ad; change (J h).card+(G.neighborFinset z∩I).card≤8 at w; omega
  have hi : J h=I := eq_of_subset_of_card_le subI (ic ▸ wh)
  have crossH : (mask G D h).card=1 := by rw [hi,ic,dh] at vh; omega
  have only (z : V) (rz : G.Adj r z) (one : (mask G D z).card=1) : mask G D z=E :=
    eq_of_subset_of_card_le (into rz) (by omega)
  have same := (only x rx xcross).trans (only h rh' crossH).symm
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<(mask G D x).card by omega)
  have hy := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show y∈mask G D h from same ▸ ym)).1
  have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
  have yd : y∈D := (mem_inter.mp ym).2
  have dy := full y (join ▸ mem_union_right _ yd) xy.ne
  have no : J y=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z zm
    by_cases zi : z∈I
    · exact disjoint_left.mp (mask_disjoint G sat.prop F hy) (show z∈J h from hi.symm ▸ zi) zm
    · have off : z∈({p,b}:Finset V) := pair ▸ mem_sdiff.mpr ⟨(mem_inter.mp zm).2,zi⟩
      exact disjoint_left.mp (mask_disjoint G sat.prop F xy) (leftPair off) zm
  have vy := row D U uc rowD y yd
  rw [no,card_empty,dy] at vy
  have bound := (card_le_card (show mask G U y⊆U from inter_subset_right)).trans_eq uc
  omega

#print axioms adjacent_sevens_five_opposite_86

/-- Every proper two-by-six partition of the residual gives a
seventeen-deletion cut on the original twenty-two vertices. -/
theorem adjacent_sevens_two_six_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ I⊆F,I.card=6 → (∀ i∈I,∀ j∈I,¬G.Adj i j) →
    (∀ a∈F\I,∀ b∈F\I,¬G.Adj a b) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F I fi ic free ind
  by_contra bad
  let P := F\I
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have pc : P.card=2 := by rw [show P=F\I from rfl,card_sdiff_of_subset fi,fc,ic]
  obtain ⟨i,j,ij,members⟩ := card_eq_two.mp pc
  have im : i∈P := members ▸ mem_insert_self _ _
  have jm : j∈P := members ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨p,b,pair,four,_,other,holes,isolated⟩ :=
    adjacent_sevens_two_six_nested_86 G sat order mass cap uv du dv bad I fi ic free i j ij members (ind i im j jm)
  have ordered : P={p,b} := members.trans pair.symm
  have pm : p∈P := ordered ▸ mem_insert_self _ _
  have bm : b∈P := ordered ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨pf,pi⟩ := mem_sdiff.mp pm
  have join : P∪I=F := sdiff_union_of_subset fi
  have sep : Disjoint P I := disjoint_sdiff.symm
  let N := G.neighborFinset p
  let H := I\N
  have same : H=I\(N∩I) := by ext z; simp only [H,mem_sdiff,mem_inter]; tauto
  change (I\(N∩I)).card=2 at holes
  rw [←same] at holes
  change (G.neighborFinset p∩I).card=4 at four
  change (G.neighborFinset b∩I).card=3 ∨ (G.neighborFinset b∩I).card=4 at other
  have three : 3≤(G.neighborFinset b∩I).card := by rcases other with h|h <;> omega
  have deq : mask G F p=N∩I := by
    apply Subset.antisymm _ (inter_subset_inter_left fi)
    intro z zm
    obtain ⟨pz,zf⟩ := mem_inter.mp zm
    exact mem_inter.mpr ⟨pz,(mem_union.mp (join.symm ▸ zf)).resolve_left (fun zp => ind p pm z zp ((G.mem_neighborFinset _ _).mp pz))⟩
  have fdeg : (mask G F p).card=4 := by rw [deq]; exact four
  have fit {x a : V} (xa : G.Adj x a) : (mask G F x).card+(G.neighborFinset a∩I).card≤8 := by
    have di := (mask_disjoint G sat.prop F xa).mono_right (show mask G I a⊆mask G F a from inter_subset_inter_left fi)
    change (mask G F x).card+(mask G I a).card≤8
    rw [←card_union_of_disjoint di,←fc]
    exact card_le_card (union_subset inter_subset_right (inter_subset_right.trans fi))
  have wp (x) (xp : G.Adj x p) : (mask G F x).card≤4 := by have h := fit xp; omega
  have width (x : V) : (mask G F x).card≤6 := by
    by_cases xp : G.Adj x p
    · exact (wp x xp).trans (by decide)
    by_cases xb : G.Adj x b
    · have h := fit xb; omega
    have inc : mask G F x⊆I := by
      intro z zm
      have ad := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
      apply (mem_union.mp (join.symm ▸ (mem_inter.mp zm).2)).resolve_left
      intro zp
      rw [ordered,mem_insert,mem_singleton] at zp
      exact zp.elim (fun e => xp (e ▸ ad)) (fun e => xb (e ▸ ad))
    exact (card_le_card inc).trans_eq ic
  have banU (r : V) : 5≤(mask G D r).card → 2≤(mask G U r).card →
      ¬∃ x∈U,G.Adj p x ∧ G.Adj r x :=
    adjacent_sevens_five_opposite_86 G sat order mass cap uv du dv I fi ic p b ordered four three r
  have banD (r : V) : 5≤(mask G U r).card → 2≤(mask G D r).card →
      ¬∃ x∈D,G.Adj p x ∧ G.Adj r x := by
    have h := adjacent_sevens_five_opposite_86 G sat order mass cap uv.symm dv du
    dsimp only at h
    rw [union_comm (G.neighborFinset v) (G.neighborFinset u)] at h
    exact h I fi ic p b ordered four three r
  let d (x : V) := 8-G.degree x
  let good (r : V) := 7≤G.degree p ∧ (G.neighborFinset r∩N).card+d p≤3
  have audit (r s : V) (rh : r∈H) (sh : s∈H) (rs : r≠s) :
      (d r=0 → d s=0) ∧ ((d s=0 → d r=0) → good r) := by
    have ri := (mem_sdiff.mp rh).1
    have si := (mem_sdiff.mp sh).1
    have po : p≠s := fun e => pi (e ▸ si)
    have pr : ¬G.Adj p r := fun e => (mem_sdiff.mp rh).2 ((G.mem_neighborFinset _ _).mpr e)
    have zero : (mask G F r).card+8=8 := by
      change (G.neighborFinset r∩F).card+8=8
      rw [isolated r (same ▸ rh),card_empty]
    obtain ⟨dp,dq,a,c,k,l,ok,hp,hr,common,left,right,lk,rk⟩ :=
      profile G sat order mass cap uv du dv F rfl P I join sep ind free pm ri pr fdeg 8 4 zero wp
        (fun x _ => width x) {s} (singleton_subset_iff.mpr (fi si)) (by simp [po.symm,rs.symm])
    change (mask G U r).card=c.val at left
    change (mask G D r).card=8-dq.val-c.val at right
    change (mask G U p∩mask G U r).card=k.val at lk
    change (mask G D p∩mask G D r).card=l.val at rk
    simp only [sum_singleton] at ok
    have extra : d s≤2 := by
      have w := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
      dsimp only [d]; omega
    obtain ⟨forcing,cond⟩ := isolate_overlap dp dq ⟨d s,by omega⟩ a c k l ok
    change (dq.val=0 → d s=0) at forcing
    change dq.val=d r at hr
    refine ⟨fun dr => forcing (hr.trans dr),?_⟩
    intro back
    obtain ⟨dp1,bound⟩ := cond (fun ds => hr.trans (back ds))
    have shared (L : Finset V) (pos : 0<(mask G L p∩mask G L r).card) :
        ∃ x∈L,G.Adj p x ∧ G.Adj r x := by
      obtain ⟨x,xm⟩ := card_pos.mp pos
      obtain ⟨px,rx⟩ := mem_inter.mp xm
      exact ⟨x,(mem_inter.mp px).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp px).1,(G.mem_neighborFinset _ _).mp (mem_inter.mp rx).1⟩
    rcases bound with h|h|h
    · change 7≤G.degree p ∧ (G.neighborFinset r∩G.neighborFinset p).card+(8-G.degree p)≤3
      omega
    · exact False.elim (banU r (by omega) (by omega) (shared U (by omega)))
    · exact False.elim (banD r (by omega) (by omega) (shared D (by omega)))
  obtain ⟨r,s,rs,eq⟩ := card_eq_two.mp holes
  have rh : r∈H := eq ▸ mem_insert_self _ _
  have sh : s∈H := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have ra := audit r s rh sh rs
  have sa := audit s r sh rh rs.symm
  have paid (z) (zh : z∈H) : good z := by
    rw [eq,mem_insert,mem_singleton] at zh
    exact zh.elim (fun e => e ▸ ra.2 sa.1) (fun e => e ▸ sa.2 ra.1)
  obtain ⟨c,le⟩ := four_cut G sat order mass cap uv F rfl I fi free pf pi fdeg holes paid
  exact bad ⟨c,le.trans (by split <;> decide)⟩

#print axioms adjacent_sevens_two_six_cut_86

/-- If six residual vertices are independent and the target fails, the
residual is a double star. Its six leaves split as two and four or as
three and three between the endpoints of the central edge. -/
theorem adjacent_sevens_six_set_double_star_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ I⊆F,6≤I.card → (∀ i∈I,∀ j∈I,¬G.Adj i j) →
    (G.induce (F:Set V)).edgeFinset.card=7 ∧
    ∃ p q : V,G.Adj p q ∧ F\I={p,q} ∧
      let A := G.neighborFinset p∩I
      let B := G.neighborFinset q∩I
      Disjoint A B ∧ A∪B=I ∧ ((A.card=2 ∧ B.card=4) ∨ (A.card=3 ∧ B.card=3)) := by
  classical
  intro bad F I sub six free
  let P := F\I
  have join : P∪I=F := sdiff_union_of_subset sub
  have sep : Disjoint P I := disjoint_sdiff.symm
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have lower : 7≤(G.induce (F:Set V)).edgeFinset.card :=
    (NineRim.adjacent_sevens_counterexample_bipartite_86 G sat order mass cap uv du dv bad).1
  have limit (x) (xf : x∈F) : (mask G F x).card≤5 := by
    by_contra! high
    exact bad ⟨_,(AttachmentCut.residual_sixteen_cut_86 G sat order mass cap uv x xf high).trans (by decide)⟩
  have cover := (AttachmentCut.cover_count G F I sub free).2
  change (G.induce (F:Set V)).edgeFinset.card≤∑ x∈P,(mask G F x).card at cover
  have upper := sum_le_sum (s:=P) (fun x xm => limit x (mem_sdiff.mp xm).1)
  rw [sum_const,Nat.nsmul_eq_mul] at upper
  have size : P.card=8-I.card := (card_sdiff_of_subset sub).trans (by rw [fc])
  have pc : P.card=2 := by omega
  have ic : I.card=6 := by omega
  obtain ⟨p,q,pq,pair⟩ := card_eq_two.mp pc
  have pm : p∈P := pair ▸ mem_insert_self _ _
  have qm : q∈P := pair ▸ mem_insert_of_mem (mem_singleton_self _)
  have edge : G.Adj p q := by
    by_contra gap
    apply bad
    apply adjacent_sevens_two_six_cut_86 G sat order mass cap uv du dv I sub ic free
    intro a ha b hb
    change a∈P at ha
    change b∈P at hb
    simp only [pair,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact gap | exact fun e => gap e.symm
  let A := mask G I p
  let B := mask G I q
  have dis : Disjoint A B := mask_disjoint G sat.prop I edge
  have bounded {a b : V} (am : a∈P) (bm : b∈P) (ab : G.Adj a b) : (mask G I a).card≤4 := by
    have bf := mem_sdiff.mp bm
    have fresh : b∉mask G I a := fun h => bf.2 (mem_inter.mp h).2
    have inc : insert b (mask G I a)⊆mask G F a := insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,bf.1⟩) (inter_subset_inter_left sub)
    have w := (card_le_card inc).trans (limit a (mem_sdiff.mp am).1)
    rw [card_insert_of_notMem fresh] at w
    omega
  have ha : A.card≤4 := bounded pm qm edge
  have hb : B.card≤4 := bounded qm pm edge.symm
  have tally := volume_union G P I sep
  have vol (S : Finset V) : (∑ z∈S,(mask G S z).card)=2*(G.induce (S:Set V)).edgeFinset.card := FiveHighParts.induced_volume G S
  rw [join,vol,vol,independent_zero G I free,←internal_sum G P I,pair,AttachmentCut.pair_edges G edge,sum_pair pq] at tally
  change 2*(G.induce (F:Set V)).edgeFinset.card=2*1+0+2*(A.card+B.card) at tally
  have inside : A∪B⊆I := union_subset inter_subset_right inter_subset_right
  have sum := card_le_card inside
  rw [card_union_of_disjoint dis,ic] at sum
  have allI : A∪B=I := eq_of_subset_of_card_le inside (by rw [card_union_of_disjoint dis,ic]; omega)
  refine ⟨by omega,?_⟩
  by_cases le : A.card≤B.card
  · exact ⟨p,q,edge,pair,dis,allI,by change (A.card=2 ∧ B.card=4) ∨ (A.card=3 ∧ B.card=3); omega⟩
  · exact ⟨q,p,edge.symm,pair.trans (pair_comm ..),dis.symm,(union_comm B A).trans allI,
      by change (B.card=2 ∧ A.card=4) ∨ (B.card=3 ∧ A.card=3); omega⟩

#print axioms adjacent_sevens_six_set_double_star_86
end Erdos23AdjacentNine.CoverTwins
