import StarHole

/-! The thirteen-edge endpoint of the adjacent degree-seven case. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ThirteenCut

-- a,c count the neighbors on one side of two residual vertices p,q,
-- and k counts their common neighbors. The other side has counts b,e,l.
private def price (m n a c k b e l : ℕ) :=
  (a-k)*(b+1-m)+(c-k)*(e+1-n)+k*(b+e-l-2)

private def possible (m n dp dq a c k l : ℕ) : Bool :=
  let b := m+2-dp-a
  let e := n+1-dq-c
  decide (0<a ∧ 0<b ∧ 0<c ∧ 0<e ∧ b≤6 ∧ e≤6 ∧
    k≤a ∧ k≤c ∧ l≤b ∧ l≤e ∧ a+c≤6+k ∧ b+e≤6+l ∧ 0<k+l ∧
    (0<k → b+e≤3+l) ∧ (0<l → a+c≤3+k) ∧
    price m n a c k b e l+price m n b e l a c k+dp+dq≤2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ (w dp dq : Fin 3) (a c k l : Fin 7),
    possible (3+w.val) (5-w.val) dp.val dq.val a.val c.val k.val l.val=false := by
  intro w dp dq
  fin_cases w <;> fin_cases dp <;> fin_cases dq <;> decide +kernel

open scoped Classical
open private mask mask_add mask_disjoint neighbor_independent Independent residual_edge_frame from AdjacentNine
open private root_sides from BicliqueRoot
open private FullCycle.nonroot_budget from FullCycle
open private IsolatedHole.blocked IsolatedHole.Row from IsolatedHole
open private ResidualSupports.common_neighbor from Support13
open private StarHole.deficit from StarHole
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem charge (ht : G.CliqueFree 3) (L R F : Finset V) (p q : V) (m n : ℕ)
    (row : IsolatedHole.Row G L R F)
    (wp : ∀ z,G.Adj z p → (mask G F z).card≤m)
    (wq : ∀ z,G.Adj z q → (mask G F z).card≤n)
    (wBoth : ∀ z,G.Adj z p → G.Adj z q → (mask G F z).card≤3) :
    let A := mask G L p
    let C := mask G L q
    let B := mask G R p
    let E := mask G R q
    price m n A.card C.card (A∩C).card B.card E.card (B∩E).card ≤ ∑ z∈L,StarHole.deficit G z := by
  classical
  intro A C B E
  have joint := card_union_add_card_inter B E
  have mono (X : Finset V) (x : V) (hX : X=mask G L x) (z) (zm : z∈X) : G.Adj z x := by
    exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (hX ▸ zm)).1).symm
  let I := A∩C
  let X := A\C
  let Y := C\A
  have common (z) (zm : z∈I) : B.card+E.card-(B∩E).card-2≤StarHole.deficit G z := by
    obtain ⟨za,zc⟩ := mem_inter.mp zm
    have zp := mono A p rfl z za
    have zq := mono C q rfl z zc
    have bound := card_le_card (union_subset (IsolatedHole.blocked G ht R zp) (IsolatedHole.blocked G ht R zq))
    change (B∪E).card≤_ at bound
    have h := row z (mem_inter.mp za).2
    have w := wBoth z zp zq
    unfold StarHole.deficit
    omega
  have first (z) (zm : z∈X) : B.card+1-m≤StarHole.deficit G z := by
    have za := (mem_sdiff.mp zm).1
    have zp := mono A p rfl z za
    have h := row z (mem_inter.mp za).2
    have v := card_le_card (IsolatedHole.blocked G ht R zp)
    change B.card≤_ at v
    have w := wp z zp
    unfold StarHole.deficit
    omega
  have second (z) (zm : z∈Y) : E.card+1-n≤StarHole.deficit G z := by
    have zc := (mem_sdiff.mp zm).1
    have zq := mono C q rfl z zc
    have h := row z (mem_inter.mp zc).2
    have v := card_le_card (IsolatedHole.blocked G ht R zq)
    change E.card≤_ at v
    have w := wq z zq
    unfold StarHole.deficit
    omega
  have dx : Disjoint X Y := Finset.disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  have di : Disjoint (X∪Y) I := Finset.disjoint_left.mpr (by
    intro z zm im
    exact (mem_union.mp zm).elim (fun x => (mem_sdiff.mp x).2 (mem_inter.mp im).2)
      (fun y => (mem_sdiff.mp y).2 (mem_inter.mp im).1))
  have sub : (X∪Y)∪I⊆L := union_subset (union_subset (sdiff_subset.trans inter_subset_right)
    (sdiff_subset.trans inter_subset_right)) (inter_subset_left.trans inter_subset_right)
  have bound := sum_le_sum_of_subset (f:=StarHole.deficit G) sub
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

private theorem exclude (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (F : Finset V) (defF : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ) (size : (G.induce (F:Set V)).edgeFinset.card=13)
    (P Q : Finset V) (cover : P∪Q=F) (dis : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q)
    {p q : V} (pm : p∈P) (qm : q∈Q) (gap : ¬G.Adj p q)
    (m n : ℕ) (lo : 3≤m) (hi : m≤5) (mn : m+n=8)
    (degP : (mask G F p).card+2=n) (degQ : (mask G F q).card+1=m)
    (wp : ∀ z,G.Adj z p → (mask G F z).card≤m)
    (wq : ∀ z,G.Adj z q → (mask G F z).card≤n)
    (wm : ∀ z,G.Adj z p → G.Adj z q → (mask G F z).card≤3) : False := by
  classical
  subst F
  let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K : Finset V := ({u,v}:Finset V)ᶜ
  let d := StarHole.deficit G
  change P∪Q=F at cover
  have pf : p∈F := cover ▸ mem_union_left Q pm
  have qf : q∈F := cover ▸ mem_union_right P qm
  have ne : p≠q := fun eq => Finset.disjoint_left.mp dis pm (eq ▸ qm)
  obtain ⟨split,apart,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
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
  have triangle {z x y : V} (zx : G.Adj z x) (zy : G.Adj z y) : ¬G.Adj x y :=
    neighbor_independent G sat.prop z x y ((G.mem_neighborFinset _ _).mpr zx) ((G.mem_neighborFinset _ _).mpr zy)
  have side (z) (zp : G.Adj z p) (zq : G.Adj z q) : z∈C := by
    have outside : z∉F := fun h => noCommon z h zp zq
    have pn : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [F] using pf
    refine mem_sdiff.mpr ⟨by by_contra h; exact outside (mem_compl.mpr h),?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact pn.1 zp
    · exact pn.2 zp
  have mixed_budget (z) (zp : G.Adj z p) (zq : G.Adj z q) : d z≤1 := by
    by_contra! large
    have cz := info z (side z zp zq)
    have full (x) (xf : x∈F) : G.degree x=8 := by
      have price := sum_le_sum_of_subset (f:=d) (s:=({z,x}:Finset V))
        (insert_subset cz.1 (singleton_subset_iff.mpr (fb x xf)))
      rw [sum_pair (show z≠x from fun eq => cz.2 (eq ▸ xf))] at price
      change (∑ z∈K,d z)≤2 at budget
      have zero : d x=0 := by omega
      have h := cap x
      dsimp [d,StarHole.deficit] at zero
      omega
    obtain ⟨r,rf,s,sf,rs,both⟩ := ResidualSupports.adjacent_sevens_thirteen_dominating_edge_86 G sat order mass cap uv du dv size
    change (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F at both
    have dom : F⊆G.neighborFinset r∪G.neighborFinset s := by
      intro i im
      exact (mem_union.mp (both.symm ▸ im)).elim (fun h => mem_union_left _ (mem_inter.mp h).1)
        (fun h => mem_union_right _ (mem_inter.mp h).1)
    have miss (x y : V) (yf : y∈F) (all : F⊆G.neighborFinset x∪G.neighborFinset y) : z∉G.neighborFinset x := by
      intro xz
      have zx := ((G.mem_neighborFinset _ _).mp xz).symm
      have py := (mem_union.mp (all pf)).resolve_left (fun h => triangle zx zp ((G.mem_neighborFinset _ _).mp h))
      have qy := (mem_union.mp (all qf)).resolve_left (fun h => triangle zx zq ((G.mem_neighborFinset _ _).mp h))
      exact noCommon y yf ((G.mem_neighborFinset _ _).mp py) ((G.mem_neighborFinset _ _).mp qy)
    have frame := adjacent_sevens_second_edge G sat.prop order cap uv du dv rs (full r rf) (full s sf) bad rf sf dom
    have dz := frame.2.1 z (mem_sdiff.mpr ⟨mem_compl.mpr (fun h => (mem_union.mp h).elim (miss r s sf dom)
      (miss s r rf (by rw [union_comm]; exact dom))),mem_compl.mp cz.1⟩)
    simp [d,StarHole.deficit,dz] at large
  obtain ⟨_,rowU,rowD,_⟩ := adjacent_sevens_thirteen_central_pairs_86 G sat order mass cap uv du dv size
  let A := mask G U p
  let B := mask G D p
  let X := mask G U q
  let Y := mask G D q
  let k := (A∩X).card
  let l := (B∩Y).card
  have tallyL := charge G sat.prop U D F p q m n rowU wp wq wm
  have tallyR := charge G sat.prop D U F p q m n rowD wp wq wm
  change price m n A.card X.card k B.card Y.card l≤∑ z∈U,d z at tallyL
  change price m n B.card Y.card l A.card X.card k≤∑ z∈D,d z at tallyR
  have volume (x) (xf : x∈F) : (mask G U x).card+(mask G D x).card+d x+(mask G F x).card=8 := by
    have h := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1 x xf
    change (mask G C x).card+((mask G F x).card+d x)=8 at h
    rw [←split,mask_add G x U D apart] at h
    omega
  have vp := volume p pf
  have vq := volume q qf
  change A.card+B.card+d p+(mask G F p).card=8 at vp
  change X.card+Y.card+d q+(mask G F q).card=8 at vq
  change (mask G F p).card+2=n at degP
  change (mask G F q).card+1=m at degQ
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
  have near (L R : Finset V) (row : IsolatedHole.Row G L R F)
      (h : 0<((mask G L p)∩(mask G L q)).card) : ((mask G R p)∪(mask G R q)).card≤3 := by
    obtain ⟨z,zm⟩ := card_pos.mp h
    obtain ⟨ap,aq⟩ := mem_inter.mp zm
    have zp := ((G.mem_neighborFinset _ _).mp (mem_inter.mp ap).1).symm
    have zq := ((G.mem_neighborFinset _ _).mp (mem_inter.mp aq).1).symm
    have h := row z (mem_inter.mp ap).2
    have w := wm z zp zq
    have dz := mixed_budget z zp zq
    change 8-G.degree z≤1 at dz
    have bound := card_le_card (union_subset (IsolatedHole.blocked G sat.prop R zp) (IsolatedHole.blocked G sat.prop R zq))
    change (mask G F z).card≤3 at w
    omega
  have kn (h : 0<k) : B.card+Y.card≤3+l := by have t : (B∪Y).card≤3 := near U D rowU h; omega
  have ln (h : 0<l) : A.card+X.card≤3+k := by have t : (A∪X).card≤3 := near D U rowD h; omega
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
  have finite := table ⟨m-3,by omega⟩ ⟨d p,by omega⟩ ⟨d q,by omega⟩ ⟨A.card,by omega⟩
    ⟨X.card,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩
  have mb : m+2-d p-A.card=B.card := by omega
  have ny : n+1-d q-X.card=Y.card := by omega
  change possible (3+(m-3)) (5-(m-3)) (d p) (d q) A.card X.card k l=false at finite
  rw [show 3+(m-3)=m by omega,show 5-(m-3)=n by omega] at finite
  simp only [possible,mb,ny,decide_eq_false_iff_not] at finite
  exact finite ⟨pa,pb,px,py,b6,y6,ka,kx,lb,ly,by omega,by omega,zk,kn,ln,by omega⟩

-- The two unbalanced stars and the balanced path all have these two
-- distinguished holes (p,q),(p,t). The only possible extra hole is (r,t).
private theorem three_corners (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (F : Finset V) (defF : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ) (size : (G.induce (F:Set V)).edgeFinset.card=13)
    (P Q : Finset V) (cover : P∪Q=F) (dis : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q)
    (smallP : 3≤P.card) (smallQ : 3≤Q.card) (sum : P.card+Q.card=8)
    {p q t : V} (r : V) (pm : p∈P) (qm : q∈Q) (tm : t∈Q) (qt : q≠t)
    (gap : ¬G.Adj p q) (gap' : ¬G.Adj p t)
    (holes : ∀ i∈P,∀ j∈Q,¬G.Adj i j → (i=p ∧ (j=q ∨ j=t)) ∨ (i=r ∧ j=t)) : False := by
  classical
  have undo (i) (im : i∈P) (j) (jm : j∈Q) (z) (zi : G.Adj z i) (zj : G.Adj z j) :=
    holes i im j jm (neighbor_independent G sat.prop z i j ((G.mem_neighborFinset _ _).mpr zi) ((G.mem_neighborFinset _ _).mpr zj))
  have localP : mask G F p=(Q.erase q).erase t := by
    ext j
    constructor
    · intro h
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
      have jQ := (mem_union.mp (cover.symm ▸ (mem_inter.mp h).2)).resolve_left (fun jP => ip p pm j jP edge)
      exact mem_erase.mpr ⟨fun eq => gap' (eq ▸ edge),mem_erase.mpr ⟨fun eq => gap (eq ▸ edge),jQ⟩⟩
    · intro h
      obtain ⟨jt,h'⟩ := mem_erase.mp h
      obtain ⟨jq,jQ⟩ := mem_erase.mp h'
      refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,cover ▸ mem_union_right P jQ⟩
      by_contra no
      exact (holes p pm j jQ no).elim (fun a => a.2.elim jq jt) (fun a => jt a.2)
  have localQ : mask G F q=P.erase p := by
    ext i
    constructor
    · intro h
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
      have iP := (mem_union.mp (cover.symm ▸ (mem_inter.mp h).2)).resolve_right (fun iQ => iq q qm i iQ edge)
      exact mem_erase.mpr ⟨fun eq => gap (eq ▸ edge.symm),iP⟩
    · intro h
      obtain ⟨ci,iP⟩ := mem_erase.mp h
      refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,cover ▸ mem_union_left Q iP⟩
      by_contra no
      exact (holes i iP q qm (fun e => no e.symm)).elim (fun a => ci a.1) (fun a => qt a.2)
  have degP : (mask G F p).card+2=Q.card := by
    rw [localP,card_erase_of_mem (mem_erase.mpr ⟨qt.symm,tm⟩),card_erase_of_mem qm]; omega
  have degQ : (mask G F q).card+1=P.card := by rw [localQ,card_erase_of_mem pm]; omega
  have trip (a b c : V) : ({a,b,c}:Finset V).card≤3 := by
    have h := card_insert_le a ({b,c}:Finset V)
    have h' := card_insert_le b ({c}:Finset V)
    rw [card_singleton] at h'
    omega
  have mixed (z : V) (hp : ∃ i∈P,G.Adj z i) (hq : ∃ j∈Q,G.Adj z j) : (mask G F z).card≤3 := by
    obtain ⟨i,iP,zi⟩ := hp
    obtain ⟨j,jQ,zj⟩ := hq
    by_cases other : ∃ b∈Q,b≠t ∧ G.Adj z b
    · obtain ⟨b,bQ,bt,zb⟩ := other
      apply (card_le_card (t:={p,q,t}) ?_).trans (trip p q t)
      intro x xm
      have zx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      rcases mem_union.mp (cover.symm ▸ (mem_inter.mp xm).2) with xP|xQ
      · have xp := ((undo x xP b bQ z zx zb).resolve_right (fun h => bt h.2)).1
        simp [xp]
      · have e := undo i iP x xQ z zi zx
        rcases e with ⟨_,eq|eq⟩|⟨_,eq⟩ <;> simp [eq]
    · apply (card_le_card (t:={p,r,t}) ?_).trans (trip p r t)
      intro x xm
      have zx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      rcases mem_union.mp (cover.symm ▸ (mem_inter.mp xm).2) with xP|xQ
      · rcases undo x xP j jQ z zx zj with ⟨eq,_⟩|⟨eq,_⟩ <;> simp [eq]
      · have xt : x=t := by by_contra ne; exact other ⟨x,xQ,ne,zx⟩
        simp [xt]
  apply exclude G sat order mass cap uv du dv bad F defF size P Q cover dis ip iq pm qm gap P.card Q.card smallP
    (by omega) sum degP degQ
  · intro z zp
    by_cases h : ∃ j∈Q,G.Adj z j
    · exact (mixed z ⟨p,pm,zp⟩ h).trans smallP
    · exact card_le_card (fun x xm => (mem_union.mp (cover.symm ▸ (mem_inter.mp xm).2)).resolve_right
        (fun xQ => h ⟨x,xQ,(G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1⟩))
  · intro z zq
    by_cases h : ∃ i∈P,G.Adj z i
    · exact (mixed z h ⟨q,qm,zq⟩).trans smallQ
    · exact card_le_card (fun x xm => (mem_union.mp (cover.symm ▸ (mem_inter.mp xm).2)).resolve_left
        (fun xP => h ⟨x,xP,(G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1⟩))
  · exact fun z zp zq => mixed z ⟨p,pm,zp⟩ ⟨q,qm,zq⟩

open private volume_union independent_zero internal_sum FiveHighParts.induced_volume from AdjacentNine
open private DenseThirteen.count_holes from Thirteen

/-- The entire thirteen-edge endpoint admits the required global cut.
The three possible connected diagrams of missing pairs all violate the
two-sided central incidence budget. -/
theorem adjacent_sevens_thirteen_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size
  by_contra bad
  obtain ⟨P,Q,cover,dis,ip,iq,shapes⟩ := StarHole.adjacent_sevens_thirteen_path_or_unbalanced_86 G sat order mass cap uv du dv bad size
  change P∪Q=F at cover
  let H := (P ×ˢ Q).filter (fun e => ¬G.Adj e.1 e.2)
  have hole (i j : V) (im : i∈P) (jm : j∈Q) (gap : ¬G.Adj i j) : (i,j)∈H :=
    mem_filter.mpr ⟨mem_product.mpr ⟨im,jm⟩,gap⟩
  rcases shapes with ⟨pc,qc⟩|⟨pc,qc,p,pm,r,rm,t,tm,q,qm,pr,tq,pat⟩
  · have vol := FiveHighParts.induced_volume G F
    change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
    have split := volume_union G P Q dis
    rw [cover,vol,size,independent_zero G P ip,independent_zero G Q iq,internal_sum G Q P] at split
    have tally := DenseThirteen.count_holes G P Q
    change (∑ i∈P,(mask G Q i).card)+H.card=P.card*Q.card at tally
    rw [pc,qc] at tally
    obtain ⟨a,b,ab,pat⟩ := card_eq_two.mp (show H.card=2 by omega)
    have am : a∈H := pat.symm ▸ mem_insert_self _ _
    have bm : b∈H := pat.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨pa,ga⟩ := mem_filter.mp am
    obtain ⟨pb,gb⟩ := mem_filter.mp bm
    obtain ⟨ap,aq⟩ := mem_product.mp pa
    obtain ⟨bp,bq⟩ := mem_product.mp pb
    have cases' (i j : V) (im : i∈P) (jm : j∈Q) (gap : ¬G.Adj i j) :
        (i=a.1 ∧ j=a.2) ∨ (i=b.1 ∧ j=b.2) := by
      have m := hole i j im jm gap
      rw [pat] at m
      rcases mem_insert.mp m with eq|m
      · exact Or.inl ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
      · exact Or.inr ⟨congrArg Prod.fst (mem_singleton.mp m),congrArg Prod.snd (mem_singleton.mp m)⟩
    by_cases same : a.1=b.1
    · have diff : a.2≠b.2 := fun e => ab (Prod.ext same e)
      apply three_corners G sat order mass cap uv du dv bad F rfl size P Q cover dis ip iq (by omega) (by omega)
        (by omega) (p:=a.1) (q:=a.2) (t:=b.2) a.1 ap aq bq diff ga (same.symm ▸ gb)
      intro i im j jm gap
      exact (cases' i j im jm gap).elim (fun h => Or.inl ⟨h.1,Or.inl h.2⟩) (fun h => Or.inr ⟨h.1.trans same.symm,h.2⟩)
    by_cases sameQ : a.2=b.2
    · apply three_corners G sat order mass cap uv du dv bad F rfl size Q P ((union_comm ..).trans cover)
        dis.symm iq ip (by omega) (by omega) (by omega) (p:=a.2) (q:=a.1) (t:=b.1) a.2 aq ap bp same
        (fun h => ga h.symm) (fun h => gb (sameQ ▸ h.symm))
      intro j jm i im gap
      exact (cases' i j im jm (fun e => gap e.symm)).elim (fun h => Or.inl ⟨h.2,Or.inl h.1⟩)
        (fun h => Or.inr ⟨h.2.trans sameQ.symm,h.1⟩)
    apply bad (IsolatedHole.adjacent_sevens_thirteen_isolated_hole_cut_86 G sat order mass cap uv du dv size
      P Q cover dis ip iq a.1 ap a.2 aq ga ?_ ?_)
    · intro i im ne
      by_contra gap
      exact (cases' i a.2 im aq (fun e => gap e.symm)).elim (fun h => ne h.1) (fun h => sameQ h.2)
    · intro j jm ne
      by_contra gap
      exact (cases' a.1 j ap jm gap).elim (fun h => ne h.2) (fun h => same h.1)
  · change H={(p,t),(r,t),(p,q)} at pat
    have pt : (p,t)∈H := pat.symm ▸ mem_insert_self _ _
    have pq : (p,q)∈H := pat.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    apply three_corners G sat order mass cap uv du dv bad F rfl size P Q cover dis ip iq (by omega) (by omega)
      (by omega) r pm qm tm tq.symm (mem_filter.mp pq).2 (mem_filter.mp pt).2
    intro i im j jm gap
    have h := hole i j im jm gap
    rw [pat] at h
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
    exact h.elim (fun x => Or.inl ⟨x.1,Or.inr x.2⟩)
      (fun y => y.elim Or.inr (fun x => Or.inl ⟨x.1,Or.inl x.2⟩))

#print axioms adjacent_sevens_thirteen_cut_86

/-- At a pair of adjacent sevens, any remaining obstruction at 86 edges
has between seven and twelve edges on their eight common nonneighbors. -/
theorem adjacent_sevens_seven_to_twelve_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F:Set V)).edgeFinset.card
    7≤e ∧ e≤12 := by
  intro F e
  obtain ⟨lo,hi⟩ := adjacent_sevens_seven_to_thirteen_86 G sat order mass cap uv du dv bad
  have no : e≠13 := fun eq => bad (adjacent_sevens_thirteen_cut_86 G sat order mass cap uv du dv eq)
  change 7≤e at lo
  change e≤13 at hi
  exact ⟨lo,by omega⟩

#print axioms adjacent_sevens_seven_to_twelve_86

end ThirteenCut
end Erdos23AdjacentNine
