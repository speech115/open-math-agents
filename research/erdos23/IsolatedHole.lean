import Support13

/-! An isolated missing cross edge in a thirteen-edge bipartite residual. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint neighbor_independent residual_edge_frame Independent from AdjacentNine
open private root_sides from BicliqueRoot
open private FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor from Support13

namespace IsolatedHole
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- A central vertex misses every opposite-side neighbor of any vertex in
-- its support. This is where triangle-freeness enters the row count.
private theorem blocked (ht : G.CliqueFree 3) (R : Finset V) {z q : V} (zq : G.Adj z q) :
    mask G R q ⊆ R\G.neighborFinset z := by
  intro y ym
  exact mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun zy =>
    neighbor_independent G ht z q y ((G.mem_neighborFinset _ _).mpr zq) zy
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)⟩

omit [Fintype V] in
private theorem one_shared (X Y : Finset V) (hx : X.Nonempty) (hy : Y.Nonempty)
    (small : (X∪Y).card≤1) : ∃ y,y∈X ∧ y∈Y ∧ Y.card=1 := by
  have pos := card_pos.mpr hx
  have le := card_le_card (show X⊆X∪Y from subset_union_left)
  obtain ⟨w,same⟩ := card_eq_one.mp (show (X∪Y).card=1 by omega)
  obtain ⟨x,xm⟩ := hx
  obtain ⟨y,ym⟩ := hy
  have xw : x=w := mem_singleton.mp (same ▸ mem_union_left Y xm)
  have yw : y=w := mem_singleton.mp (same ▸ mem_union_right X ym)
  have h := card_le_card (show Y⊆X∪Y from subset_union_right)
  have hp := card_pos.mpr (show Y.Nonempty from ⟨y,ym⟩)
  exact ⟨w,xw ▸ xm,yw ▸ ym,by omega⟩

private def Row (L R F : Finset V) := ∀ z∈L,
  (R\G.neighborFinset z).card+1=(mask G F z).card+(8-G.degree z)

-- At a full common witness the opposite side contains precisely one
-- neighbor of each endpoint, the same vertex. Its support is again the
-- missing pair. The degree budget then leaves too few neighbors for q.
private theorem witness_low (ht : G.CliqueFree 3) (L R F : Finset V) (p q : V) (n : ℕ)
    (ne : p≠q) (wide : 4≤n)
    (pair : ∀ z,G.Adj z p → G.Adj z q → mask G F z={p,q})
    (left : Row G L R F) (right : Row G R L F)
    (hp : (mask G R p).Nonempty) (hq : (mask G R q).Nonempty)
    (volume : (mask G L q).card+(mask G R q).card+(8-G.degree q)=n+1)
    (budget : ∀ y∈R,(8-G.degree y)+(8-G.degree q)≤2)
    (z : V) (zm : z∈L) (zp : G.Adj z p) (zq : G.Adj z q) :
    G.degree z≠8 := by
  intro full
  have holes := left z zm
  rw [pair z zp zq,card_pair ne,full] at holes
  have union := card_le_card (union_subset (blocked G ht R zp) (blocked G ht R zq))
  obtain ⟨y,yp,yq,one⟩ := one_shared _ _ hp hq (by omega)
  have ym := (mem_inter.mp yq).2
  have y_p := ((G.mem_neighborFinset _ _).mp (mem_inter.mp yp).1).symm
  have y_q := ((G.mem_neighborFinset _ _).mp (mem_inter.mp yq).1).symm
  have back := right y ym
  rw [pair y y_p y_q,card_pair ne] at back
  have bound := card_le_card (blocked G ht L y_q)
  have costs := budget y ym
  omega

-- Once the two nonroot degree deficits are accounted for, a witness of
-- degree seven misses just two opposite rows. They must be distinct:
-- an opposite common witness would be full. Each endpoint then has one
-- opposite neighbor. The full neighbor of q cannot avoid enough rows.
private theorem witness_contradiction (ht : G.CliqueFree 3) (L R F : Finset V) (p q : V) (n : ℕ)
    (ne : p≠q) (pair : ∀ z,G.Adj z p → G.Adj z q → mask G F z={p,q})
    (width : ∀ y,G.Adj y q → (mask G F y).card≤n)
    (left : Row G L R F) (right : Row G R L F)
    (hp : (mask G R p).Nonempty) (hq : (mask G R q).Nonempty)
    (volume : (mask G L q).card+(mask G R q).card+(8-G.degree q)=n+1)
    (qfull : G.degree q=8) (allFull : ∀ y∈R,G.degree y=8)
    (low : ∀ y∈R,G.Adj y p → G.Adj y q → G.degree y≠8)
    (z : V) (zm : z∈L) (zp : G.Adj z p) (zq : G.Adj z q) (dz : G.degree z=7) : False := by
  have holes := left z zm
  rw [pair z zp zq,card_pair ne,dz] at holes
  have union := card_le_card (union_subset (blocked G ht R zp) (blocked G ht R zq))
  have dis : Disjoint (mask G R p) (mask G R q) := Finset.disjoint_left.mpr (by
    intro y yp yq
    have ym := (mem_inter.mp yq).2
    exact low y ym ((G.mem_neighborFinset _ _).mp (mem_inter.mp yp).1).symm
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp yq).1).symm (allFull y ym))
  rw [card_union_of_disjoint dis] at union
  have pos := card_pos.mpr hp
  obtain ⟨y,yq⟩ := hq
  have ym := (mem_inter.mp yq).2
  have y_q := ((G.mem_neighborFinset _ _).mp (mem_inter.mp yq).1).symm
  have back := right y ym
  rw [allFull y ym] at back
  rw [qfull] at volume
  have bound := card_le_card (blocked G ht L y_q)
  have wy := width y y_q
  omega

private theorem pair_budget (G : SimpleGraph V) {B : Finset V}
    (budget : (∑ i∈B,(8-G.degree i))≤2) {x y : V} (xm : x∈B) (ym : y∈B) (xy : x≠y) :
    (8-G.degree x)+(8-G.degree y)≤2 := by
  have h := sum_le_sum_of_subset (f:=fun i => 8-G.degree i) (s:=({x,y}:Finset V))
    (insert_subset xm (singleton_subset_iff.mpr ym))
  rw [sum_pair xy] at h
  omega

private theorem pin (G : SimpleGraph V) (cap : ∀ x,G.degree x≤8) {B : Finset V}
    (budget : (∑ i∈B,(8-G.degree i))≤2) {z t : V}
    (zm : z∈B) (tm : t∈B) (zt : z≠t) (zl : G.degree z≠8) (tl : G.degree t≠8) :
    G.degree z=7 ∧ ∀ y∈B,y≠z → y≠t → G.degree y=8 := by
  have two := pair_budget G budget zm tm zt
  have zcap := cap z
  have tcap := cap t
  refine ⟨by omega,?_⟩
  intro y ym yz yt
  have h := sum_le_sum_of_subset (f:=fun i => 8-G.degree i) (s:=insert y ({z,t}:Finset V))
    (insert_subset ym (insert_subset zm (singleton_subset_iff.mpr tm)))
  rw [sum_insert (by simp [yz,yt]),sum_pair zt] at h
  have := cap y
  omega

private theorem ordered_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (P Q : Finset V) (pq : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q)
    (small : P.card≤Q.card) {p q : V} (pm : p∈P) (qm : q∈Q) (gap : ¬G.Adj p q)
    (nearP : ∀ i∈P,i≠p → G.Adj q i) (nearQ : ∀ j∈Q,j≠q → G.Adj p j) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    P∪Q=F → (G.induce (F:Set V)).edgeFinset.card=13 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F cover size
  by_contra bad
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let B : Finset V := ({u,v}:Finset V)ᶜ
  have pf : p∈F := cover ▸ mem_union_left Q pm
  have qf : q∈F := cover ▸ mem_union_right P qm
  have ne : p≠q := fun h => Finset.disjoint_left.mp pq pm (h ▸ qm)
  obtain ⟨split,apart,_,_,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at split
  change Disjoint U D at apart
  obtain ⟨fc,_,_,balance,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  have count := congrArg card cover
  rw [card_union_of_disjoint pq,fc] at count
  have wide : 4≤Q.card := by omega
  have noCommon (z) (zm : z∈F) (zp : G.Adj z p) (zq : G.Adj z q) : False := by
    rcases mem_union.mp (cover.symm ▸ zm) with m|m
    · exact ip z m p pm zp
    · exact iq z m q qm zq
  have conflict {z t x : V} (zt : G.Adj z t) (zx : G.Adj z x) : ¬G.Adj t x :=
    neighbor_independent G sat.prop z t x ((G.mem_neighborFinset _ _).mpr zt) ((G.mem_neighborFinset _ _).mpr zx)
  have pair (z) (zp : G.Adj z p) (zq : G.Adj z q) : mask G F z={p,q} := by
    ext i
    constructor
    · intro m
      obtain ⟨im,if'⟩ := mem_inter.mp m
      have zi := (G.mem_neighborFinset _ _).mp im
      rcases mem_union.mp (cover.symm ▸ if') with a|b
      · exact mem_insert.mpr (Or.inl (by by_contra h; exact conflict zq zi (nearP i a h)))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by by_contra h; exact conflict zp zi (nearQ i b h))))
    · intro m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zp,pf⟩
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zq,qf⟩
  have width (z) (zq : G.Adj z q) : (mask G F z).card≤Q.card := by
    by_cases zp : G.Adj z p
    · rw [pair z zp zq,card_pair ne]; omega
    apply card_le_card
    intro i m
    have zi := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
    rcases mem_union.mp (cover.symm ▸ (mem_inter.mp m).2) with a|b
    · exact False.elim (conflict zq zi (nearP i a (fun h => zp (h ▸ zi))))
    · exact b
  have localQ : mask G F q=P.erase p := by
    ext x
    constructor
    · intro m
      have qx := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
      rcases mem_union.mp (cover.symm ▸ (mem_inter.mp m).2) with a|b
      · exact mem_erase.mpr ⟨fun h => gap (h ▸ qx.symm),a⟩
      · exact False.elim (iq q qm x b qx)
    · intro m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (nearP x (mem_erase.mp m).2 (mem_erase.mp m).1),
        cover ▸ mem_union_left Q (mem_erase.mp m).2⟩
  have vol : (mask G U q).card+(mask G D q).card+(8-G.degree q)=Q.card+1 := by
    have h := balance q qf
    change (mask G C q).card+((mask G F q).card+(8-G.degree q))=8 at h
    rw [←split,mask_add G q U D apart,localQ,card_erase_of_mem pm] at h
    have pos := card_pos.mpr (show P.Nonempty from ⟨p,pm⟩)
    omega
  have vol' : (mask G D q).card+(mask G U q).card+(8-G.degree q)=Q.card+1 := by omega
  have fb (x) (xf : x∈F) : x∈B := by
    have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact n.2 uv.symm
    · exact n.1 uv
  have sideInfo (x) (xm : x∈C) : x∈B ∧ x∉F :=
    ⟨mem_compl.mpr (mem_sdiff.mp xm).2,fun xf => (mem_compl.mp xf) (mem_sdiff.mp xm).1⟩
  have um (x) (xm : x∈U) := sideInfo x (split ▸ mem_union_left D xm)
  have dm (x) (xm : x∈D) := sideInfo x (split ▸ mem_union_right U xm)
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv B disjoint_compl_right
  have touch (k l x : V) (kl : G.Adj k l) (kx : ¬G.Adj k x) (lx : ¬G.Adj l x) :
      (mask G ((G.neighborFinset k).erase l) x).Nonempty := by
    obtain ⟨z,kz,xz⟩ := ResidualSupports.common_neighbor G sat (show k≠x from fun eq => lx (eq ▸ kl.symm)) kx
    exact ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,
      mem_erase.mpr ⟨fun eq => lx (eq ▸ xz.symm),(G.mem_neighborFinset _ _).mpr kz⟩⟩⟩
  have hits (x) (xf : x∈F) : (mask G U x).Nonempty ∧ (mask G D x).Nonempty := by
    have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    exact ⟨touch u v x uv n.1 n.2,touch v u x uv.symm n.2 n.1⟩
  obtain ⟨_,rowU,rowD,_⟩ := adjacent_sevens_thirteen_central_pairs_86 G sat order mass cap uv du dv size
  have lowU := witness_low G sat.prop U D F p q Q.card ne wide pair rowU rowD
    (hits p pf).2 (hits q qf).2 vol (fun y ym => pair_budget G budget (dm y ym).1 (fb q qf)
      (fun eq => (dm y ym).2 (eq ▸ qf)))
  have lowD := witness_low G sat.prop D U F p q Q.card ne wide pair rowD rowU
    (hits p pf).1 (hits q qf).1 vol' (fun y ym => pair_budget G budget (um y ym).1 (fb q qf)
      (fun eq => (um y ym).2 (eq ▸ qf)))
  obtain ⟨z,pz,qz⟩ := ResidualSupports.common_neighbor G sat ne gap
  have zp := pz.symm
  have zq := qz.symm
  have zf : z∉F := fun zm => noCommon z zm zp zq
  have zn : z∈G.neighborFinset u∪G.neighborFinset v := by by_contra h; exact zf (mem_compl.mpr h)
  have zroot : z∉({u,v}:Finset V) := by
    have pn : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [F] using pf
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact pn.1 zp
    · exact pn.2 zp
  have side : z∈U ∨ z∈D := mem_union.mp (split.symm ▸ (mem_sdiff.mpr ⟨zn,zroot⟩ : z∈C))
  have zl : G.degree z≠8 := side.elim (fun m => lowU z m zp zq) (fun m => lowD z m zp zq)
  obtain ⟨r,rf,s,sf,rs,join⟩ := ResidualSupports.adjacent_sevens_thirteen_dominating_edge_86 G sat order mass cap uv du dv size
  change (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F at join
  have dom : F⊆G.neighborFinset r∪G.neighborFinset s := by
    intro i im
    exact (mem_union.mp (join.symm ▸ im)).elim (fun a => mem_union_left _ (mem_inter.mp a).1)
      (fun b => mem_union_right _ (mem_inter.mp b).1)
  have clean (x y : V) (yf : y∈F) (xy : G.Adj x y) (all : F⊆G.neighborFinset x∪G.neighborFinset y) : x≠p ∧ x≠q := by
    constructor
    · rintro rfl
      rcases mem_union.mp (all qf) with m|m
      · exact gap ((G.mem_neighborFinset _ _).mp m)
      · exact noCommon y yf xy.symm ((G.mem_neighborFinset _ _).mp m)
    · rintro rfl
      rcases mem_union.mp (all pf) with m|m
      · exact gap ((G.mem_neighborFinset _ _).mp m).symm
      · exact noCommon y yf ((G.mem_neighborFinset _ _).mp m) xy.symm
  have cr := clean r s sf rs dom
  have cs := clean s r rf rs.symm (by rw [union_comm]; exact dom)
  have miss (x : V) (xf : x∈F) (xp : x≠p) (xq : x≠q) : z∉G.neighborFinset x := by
    intro m
    have zx := ((G.mem_neighborFinset _ _).mp m).symm
    have xm : x∈mask G F z := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zx,xf⟩
    simp [pair z zp zq,xp,xq] at xm
  have second : ∃ t∈F,t≠q ∧ G.degree t≠8 := by
    by_cases dr : G.degree r=8
    · refine ⟨s,sf,cs.2,?_⟩
      intro ds
      have frame := adjacent_sevens_second_edge G sat.prop order cap uv du dv rs dr ds bad rf sf dom
      exact zl (frame.2.1 z (mem_sdiff.mpr ⟨mem_compl.mpr (fun m => (mem_union.mp m).elim
        (miss r rf cr.1 cr.2) (miss s sf cs.1 cs.2)),zroot⟩))
    · exact ⟨r,rf,cr.2,dr⟩
  obtain ⟨t,tf,tq,tl⟩ := second
  obtain ⟨dz,full⟩ := pin G cap budget (mem_compl.mpr zroot) (fb t tf) (fun e => zf (e ▸ tf)) zl tl
  have dq := full q (fb q qf) (fun e => zf (e ▸ qf)) tq.symm
  rcases side with m|m
  · exact witness_contradiction G sat.prop U D F p q Q.card ne pair width rowU rowD (hits p pf).2 (hits q qf).2
      vol dq (fun y ym => full y (dm y ym).1 (fun e => Finset.disjoint_left.mp apart m (e ▸ ym))
        (fun e => (dm y ym).2 (e ▸ tf))) lowD z m zp zq dz
  · exact witness_contradiction G sat.prop D U F p q Q.card ne pair width rowD rowU (hits p pf).1 (hits q qf).1
      vol' dq (fun y ym => full y (um y ym).1 (fun e => Finset.disjoint_left.mp apart (e ▸ ym) m)
        (fun e => (um y ym).2 (e ▸ tf))) lowU z m zp zq dz

/-- If one of the missing cross edges is isolated in the graph of missing
pairs, the entire graph has a cut with at most seventeen monochromatic edges.
The two parts can be presented in either order. -/
theorem adjacent_sevens_thirteen_isolated_hole_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q →
      (∀ i∈P,∀ j∈P,¬G.Adj i j) → (∀ i∈Q,∀ j∈Q,¬G.Adj i j) →
      ∀ p∈P,∀ q∈Q,¬G.Adj p q →
      (∀ i∈P,i≠p → G.Adj q i) → (∀ j∈Q,j≠q → G.Adj p j) →
      ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size P Q cover dis ip iq p pm q qm gap hp hq
  rcases le_total P.card Q.card with small|small
  · exact ordered_cut G sat order mass cap uv du dv P Q dis ip iq small pm qm gap hp hq cover size
  · exact ordered_cut G sat order mass cap uv du dv Q P dis.symm iq ip small qm pm (fun a => gap a.symm)
      hq hp ((union_comm ..).trans cover) size

#print axioms adjacent_sevens_thirteen_isolated_hole_cut_86

-- For three missing pairs with no isolated one, a single pair meets
-- both others. This includes three-edge stars and paths of length three.
private def meet (a b : V×V) := a.1=b.1 ∨ a.2=b.2

omit [Fintype V] in
private theorem center {H : Finset (V×V)} (size : H.card=2 ∨ H.card=3)
    (mate : ∀ a∈H,∃ b∈H,b≠a ∧ meet a b) : ∃ a∈H,∀ b∈H,meet a b := by
  classical
  have refl (a : V×V) : meet a a := Or.inl rfl
  have sym {a b : V×V} (h : meet a b) : meet b a := h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
  rcases size with two|three
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
    obtain ⟨k,km,ka,hit⟩ := mate a (by simp)
    have kb : k=b := (mem_insert.mp km).elim (fun e => False.elim (ka e)) mem_singleton.mp
    subst k
    refine ⟨a,by simp,?_⟩
    intro x xm
    rcases mem_insert.mp xm with rfl|xb
    · exact refl _
    · obtain rfl : x=b := mem_singleton.mp xb
      exact hit
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp three
  have options {x y z : V×V} (m : x∈({a,b,c}:Finset (V×V)))
      (list : ({a,b,c}:Finset (V×V))={x,y,z}) : meet x y ∨ meet x z := by
    obtain ⟨k,km,kx,h⟩ := mate x m
    rw [list] at km
    simp only [mem_insert,mem_singleton] at km
    rcases km with rfl|rfl|rfl
    · exact False.elim (kx rfl)
    · exact Or.inl h
    · exact Or.inr h
  have ha := options (x:=a) (by simp) (y:=b) (z:=c) rfl
  have hb := options (x:=b) (by simp) (y:=a) (z:=c) (by ext; simp; tauto)
  have hc := options (x:=c) (by simp) (y:=a) (z:=b) (by ext; simp; tauto)
  have pick (x : V×V) (xm : x∈({a,b,c}:Finset (V×V))) (xa : meet x a) (xb : meet x b) (xc : meet x c) :
      ∃ k∈({a,b,c}:Finset (V×V)),∀ t∈({a,b,c}:Finset (V×V)),meet k t := by
    refine ⟨x,xm,?_⟩
    intro t tm
    simp only [mem_insert,mem_singleton] at tm
    rcases tm with rfl|rfl|rfl <;> assumption
  by_cases e : meet a b
  · rcases hc with ca|cb
    · exact pick a (by simp) (refl _) e (sym ca)
    · exact pick b (by simp) (sym e) (refl _) (sym cb)
  · exact pick c (by simp) (sym (ha.resolve_left e)) (sym (hb.resolve_left (fun ba => e (sym ba)))) (refl _)

/-- In an obstruction all missing pairs lie in a single row and column,
and their intersection is itself missing. Removing its two endpoints leaves
a complete bipartite graph. -/
theorem adjacent_sevens_thirteen_missing_cross_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
      (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈Q,∀ j∈Q,¬G.Adj i j) ∧
      ((P.card=3 ∧ Q.card=5) ∨ (P.card=4 ∧ Q.card=4)) ∧
      ∃ p∈P,∃ q∈Q,¬G.Adj p q ∧ ∀ i∈P,∀ j∈Q,i≠p → j≠q → G.Adj i j := by
  classical
  intro F size
  obtain ⟨P,Q,cover,dis,ip,iq,shapes⟩ := ResidualSupports.adjacent_sevens_thirteen_bipartition_86 G sat order mass cap uv du dv size
  let H := (P ×ˢ Q).filter (fun ij => ¬G.Adj ij.1 ij.2)
  change (P.card=3 ∧ Q.card=5 ∧ H.card=2) ∨ (P.card=4 ∧ Q.card=4 ∧ H.card=3) at shapes
  have twoThree := shapes.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)
  have sideSizes := shapes.elim (fun h => Or.inl (And.intro h.1 h.2.1)) (fun h => Or.inr (And.intro h.1 h.2.1))
  have mates (a : V×V) (am : a∈H) : ∃ b∈H,b≠a ∧ meet a b := by
    obtain ⟨am',gap⟩ := mem_filter.mp am
    obtain ⟨ap,aq⟩ := mem_product.mp am'
    by_contra! alone
    apply bad (adjacent_sevens_thirteen_isolated_hole_cut_86 G sat order mass cap uv du dv size
      P Q cover dis ip iq a.1 ap a.2 aq gap ?_ ?_)
    · intro i im ne
      by_contra no
      have hit : (i,a.2)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨im,aq⟩,fun edge => no edge.symm⟩
      exact alone _ hit (fun eq => ne (congrArg Prod.fst eq)) (Or.inr rfl)
    · intro j jm ne
      by_contra no
      have hit : (a.1,j)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨ap,jm⟩,no⟩
      exact alone _ hit (fun eq => ne (congrArg Prod.snd eq)) (Or.inl rfl)
  obtain ⟨a,am,all⟩ := center twoThree mates
  obtain ⟨prod,gap⟩ := mem_filter.mp am
  obtain ⟨ap,aq⟩ := mem_product.mp prod
  refine ⟨P,Q,cover,dis,ip,iq,sideSizes,a.1,ap,a.2,aq,gap,?_⟩
  intro i im j jm ina jna
  by_contra no
  have hit : (i,j)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨im,jm⟩,no⟩
  exact (all (i,j) hit).elim (fun e => ina e.symm) (fun e => jna e.symm)

#print axioms adjacent_sevens_thirteen_missing_cross_86

end IsolatedHole
end Erdos23AdjacentNine
