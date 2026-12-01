import BicliqueRoot

/-! Six residual edges and an isolated residual vertex of ambient degree seven. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint neighbor_independent Independent residual_edge_frame residual_clean_twin
  volume_union independent_zero FiveHighParts.induced_volume from AdjacentNine
open private cover_volume from SixStars
open private root_sides from BicliqueRoot
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- At most one of the endpoints of an edge can be adjacent to the sole
-- deficient central vertex. The other endpoint consequently has a twin.
private theorem isolate_forces_twins (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ q∈F,mask G F q=∅ → (∀ i∈F,i≠q → G.degree i=8) →
    ∀ w∈C,(∀ i∈C,i≠w → G.degree i=8) →
    ∀ i∈F,∀ j∈F,G.Adj i j →
      (∃ k∈F,k≠i ∧ G.neighborFinset k=G.neighborFinset i) ∨
      (∃ k∈F,k≠j ∧ G.neighborFinset k=G.neighborFinset j) := by
  classical
  intro F C q _ iso regular w _ high i im j jm ij
  have notQ (a) (b) (bm : b∈F) (ab : G.Adj a b) : a≠q := by
    intro e
    have m : b∈mask G F q := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ ab),bm⟩
    simp [iso] at m
  have go (a) (am : a∈F) (ne : a≠q) (no : ¬G.Adj a w) :=
    residual_clean_twin G ht order mass cap (u:=u) (v:=v) bad a am (regular a am ne) (fun b bm => by
      have eq := (residual_edge_frame G ht order cap uv du dv).2.2.1 a am
      rcases mem_union.mp (eq.symm ▸ bm) with c|f
      · exact high b (mem_inter.mp c).2 (fun e => no (e ▸ (G.mem_neighborFinset _ _).mp bm))
      · exact regular b (mem_inter.mp f).2 (notQ b a am ((G.mem_neighborFinset _ _).mp bm).symm))
  by_cases iw : G.Adj i w
  · exact Or.inr (go j jm (notQ j i im ij.symm) (fun jw => neighbor_independent G ht w i j
      ((G.mem_neighborFinset _ _).mpr iw.symm) ((G.mem_neighborFinset _ _).mpr jw.symm) ij))
  · exact Or.inl (go i im (notQ i j jm ij) iw)

-- A seven-vertex support with six edges cannot have both an edge between
-- two distinct nonleaves and a four-cycle. The tight degree sums make the
-- support connected: each nonempty closed set must contain four vertices.
private theorem support_seven_impossible (ht : G.CliqueFree 3) (H : Finset V)
    (hc : H.card=7) (vol : (∑ i∈H,(mask G H i).card)=12)
    (pos : ∀ i∈H,(mask G H i).Nonempty)
    (upper : ∀ i∈H,(mask G H i).card≤4)
    (edge : ∀ i∈H,∀ j∈H,G.Adj i j → 4≤(mask G H i).card+(mask G H j).card)
    (twins : ∀ i∈H,∀ j∈H,G.Adj i j →
      (∃ k∈H,k≠i ∧ mask G H k=mask G H i) ∨ (∃ k∈H,k≠j ∧ mask G H k=mask G H j)) : False := by
  classical
  let J := mask G H
  have large (S : Finset V) (sub : S⊆H) (non : S.Nonempty)
      (closed : ∀ i∈S,∀ j∈H,G.Adj i j → j∈S) : 4≤S.card := by
    obtain ⟨i,im⟩ := non
    obtain ⟨j,jm⟩ := pos i (sub im)
    have jh := (mem_inter.mp jm).2
    have ij := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    have js := closed i im j jh ij
    have rows (k) (km : k∈S) : J k⊆S := fun l lm => closed k km l (mem_inter.mp lm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp lm).1)
    have k := card_le_card (union_subset (rows i im) (rows j js))
    rw [card_union_of_disjoint (mask_disjoint G ht H ij)] at k
    exact (edge i (sub im) j jh ij).trans k
  have cross (S : Finset V) (sub : S⊆H) (non : S.Nonempty) (small : S.card<7) :
      ∃ i∈S,∃ j∈H\S,G.Adj i j := by
    by_contra! no
    have out := card_sdiff_add_card_eq_card sub
    have non' := card_pos.mp (show 0<(H\S).card by omega)
    have a := large S sub non (fun i im j jm ij => by
      by_contra n; exact no i im j (mem_sdiff.mpr ⟨jm,n⟩) ij)
    have b := large (H\S) sdiff_subset non' (fun i im j jm ij => mem_sdiff.mpr ⟨jm,fun m => no j m i im ij.symm⟩)
    omega
  let d (S : Finset V) := ∑ i∈S,(mask G S i).card
  have grow (S : Finset V) (sub : S⊆H) (non : S.Nonempty) (small : S.card<7) :
      ∃ T⊆H,T.card=S.card+1 ∧ d S+2≤d T := by
    obtain ⟨i,im,j,jm,ij⟩ := cross S sub non small
    have js := (mem_sdiff.mp jm).2
    have k := volume_union G S {j} (disjoint_singleton_right.mpr js)
    change d (S∪{j})=d S+_+2*_ at k
    have n := card_pos.mpr (show (mask G S j).Nonempty from ⟨i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij.symm,im⟩⟩)
    simp only [sum_singleton] at k
    exact ⟨S∪{j},union_subset sub (singleton_subset_iff.mpr (mem_sdiff.mp jm).1),
      by rw [card_union_of_disjoint (disjoint_singleton_right.mpr js),card_singleton],by omega⟩
  have noSquare (S : Finset V) (sub : S⊆H) (size : S.card=4) (square : 8≤d S) : False := by
    obtain ⟨T,tSub,tc,dt⟩ := grow S sub (card_pos.mp (by omega)) (by omega)
    obtain ⟨U,uSub,uc,du⟩ := grow T tSub (card_pos.mp (by omega)) (by omega)
    obtain ⟨W,wSub,wc,dw⟩ := grow U uSub (card_pos.mp (by omega)) (by omega)
    have w := eq_of_subset_of_card_le wSub (by omega)
    rw [w] at dw; change d H=12 at vol; omega
  have noTwin (a) (am : a∈H) (deg : 2≤(J a).card) (b) (bm : b∈H) (ne : b≠a) (eq : J b=J a) : False := by
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<(J a).card by omega)
    obtain ⟨y,ym,yx⟩ := Finset.exists_mem_ne (by omega : 1<(J a).card) x
    let P : Finset V := {a,b}
    let Q : Finset V := {x,y}
    have ax := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
    have ay := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    have bx := (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ xm : x∈J b)).1
    have by' := (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ ym : y∈J b)).1
    have apart : Disjoint P Q := disjoint_left.mpr fun i pi qi => by
      simp only [P,Q,mem_insert,mem_singleton] at pi qi
      grind [ax.ne,ay.ne,bx.ne,by'.ne]
    have hp : P⊆H := insert_subset am (singleton_subset_iff.mpr bm)
    have hq : Q⊆H := insert_subset (mem_inter.mp xm).2 (singleton_subset_iff.mpr (mem_inter.mp ym).2)
    have row (z) (az : G.Adj a z) (bz : G.Adj b z) : P⊆mask G P z := fun i m =>
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (by rcases mem_insert.mp m with e|e; exact e ▸ az.symm; exact mem_singleton.mp e ▸ bz.symm),m⟩
    have xx := card_le_card (row x ax bx)
    have yy := card_le_card (row y ay by')
    have p : P.card=2 := card_pair ne.symm
    have q : Q.card=2 := card_pair yx.symm
    have k := volume_union G P Q apart
    change d (P∪Q)=d P+d Q+2*(∑ i∈({x,y}:Finset V),(mask G P i).card) at k
    rw [sum_pair yx.symm] at k
    exact noSquare (P∪Q) (union_subset hp hq) (by rw [card_union_of_disjoint apart,p,q]) (by omega)
  obtain ⟨s,sm⟩ := card_pos.mp (show 0<H.card by omega)
  obtain ⟨t,tm⟩ := pos s sm
  have th := (mem_inter.mp tm).2
  have st := (G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1
  have lb := edge s sm t th st
  have wide (i) (im : i∈H) (high : 2≤(J i).card) : False := by
    let S := insert i (J i)
    have sub : S⊆H := insert_subset im inter_subset_right
    have bound := (card_insert_le i (J i)).trans (Nat.add_le_add_right (upper i im) 1)
    obtain ⟨x,xm,y,ym,xy⟩ := cross S sub (insert_nonempty ..) (by change (insert i (J i)).card<7; omega)
    have xi : x≠i := fun e => (mem_sdiff.mp ym).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ xy),(mem_sdiff.mp ym).1⟩))
    have ix := (G.mem_neighborFinset _ _).mp (mem_inter.mp ((mem_insert.mp xm).resolve_left xi)).1
    have xh := sub xm
    have degx : 2≤(J x).card := by
      have p : ({i,y}:Finset V)⊆J x := insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ix.symm,im⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,(mem_sdiff.mp ym).1⟩))
      have k := card_le_card p
      have iy : i≠y := fun e => (mem_sdiff.mp ym).2 (show y∈S from e ▸ (show i∈S from mem_insert_self ..))
      rwa [card_pair iy] at k
    rcases twins i im x xh ix with ⟨a,am,ne,eq⟩|⟨a,am,ne,eq⟩
    · exact noTwin i im high a am ne eq
    · exact noTwin x xh degx a am ne eq
  change 4≤(J s).card+(J t).card at lb
  by_cases ds : 2≤(J s).card
  · exact wide s sm ds
  · exact wide t th (by omega)

-- An eight-vertex central neighborhood meets both six-vertex root sides
-- at least twice. Thus neither root is an exchange partner for the sole
-- deficient central vertex when the full vertex is a residual isolate.
/-- If a full residual isolate lacks a twin, the deficient residual vertex
has two distinct residual neighbors with identical full neighborhoods. -/
theorem adjacent_sevens_six_isolate_exchange_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∀ q∈F,G.degree q=7 → ∀ a∈F,G.degree a=8 → G.neighborFinset a∩F=∅ →
    (∃ b∈F,b≠a ∧ G.neighborFinset b=G.neighborFinset a) ∨
    (∃ b∈F,∃ c∈F,b≠c ∧ G.Adj q b ∧ G.Adj q c ∧ G.neighborFinset b=G.neighborFinset c) := by
  classical
  intro F size q qf dq a af da iso
  let N (x : V) := G.neighborFinset x
  let C := (N u∪N v)\{u,v}
  let U := (N u).erase v
  let D := (N v).erase u
  obtain ⟨_,⟨q',_,_,reg⟩,⟨w,wc,dw,cen⟩⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have eq : q=q' := by by_contra ne; have := reg q qf ne; omega
  subst q'
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have whole := frame.2.2.1 a af
  change mask G C a∪(G.neighborFinset a∩F)=N a at whole
  rw [iso,union_empty] at whole
  have ac : N a⊆C := whole ▸ (inter_subset_right : mask G C a⊆C)
  have eight : (N a).card=8 := (G.card_neighborFinset_eq_degree _).trans da
  obtain ⟨split,_,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at split
  have outside (r) (nr : r∈({u,v}:Finset V)) : r∉N a := fun m => (mem_sdiff.mp (ac m)).2 nr
  have locate (i) (ou : u∉N i) (ov : v∉N i) : i∈F := mem_compl.mpr fun m =>
    (mem_union.mp m).elim (fun x => ou ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp x).symm))
      (fun x => ov ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp x).symm))
  by_contra! nope
  have unique (i) (e : N i=N a) : i=a := by
    have im := locate i (e ▸ outside u (mem_insert_self ..)) (e ▸ outside v (mem_insert_of_mem (mem_singleton_self _)))
    by_contra ne
    exact nope.1 i im ne e
  have wa : w∈N a := by
    by_contra n
    obtain ⟨b,bm,ne,e⟩ := residual_clean_twin G sat.prop order mass cap bad a af da
      (fun j jm => cen j (ac jm) (fun eq => n (eq ▸ jm)))
    exact ne (unique b e)
  have clean (j) (jm : j∈(N a).erase w) := cen j (ac (mem_erase.mp jm).2) (mem_erase.mp jm).1
  obtain ⟨z,wz,common,low,many⟩ := exchange_obstruction_86 G sat order mass cap da wa clean unique bad
  change N z∩N a={w} at common
  have off (r : V) (S T : Finset V) (inc : S⊆N r) (sides : S∪T=C) (tc : T.card=6) : z≠r := by
    intro zr
    have sub : (N a).erase w⊆T := by
      intro j jm
      exact (mem_union.mp (sides.symm ▸ ac (mem_erase.mp jm).2)).resolve_left fun js =>
        (mem_erase.mp jm).1 (mem_singleton.mp (common ▸ mem_inter.mpr ⟨zr ▸ inc js,(mem_erase.mp jm).2⟩))
    have k := card_le_card sub
    rw [card_erase_of_mem wa,eight,tc] at k
    omega
  have zu := off u U D (erase_subset ..) split dc
  have zv := off v D U (erase_subset ..) ((union_comm D U).trans split) uc
  have zf : z∈F := by
    by_contra notF
    have rz : z∉({u,v}:Finset V) := fun m => (mem_insert.mp m).elim zu (fun n => zv (mem_singleton.mp n))
    have zc : z∈C := mem_sdiff.mpr ⟨by by_contra nt; exact notF (mem_compl.mpr nt),rz⟩
    have := cen z zc wz.ne.symm
    omega
  have zq : z=q := by by_contra ne; have := reg z zf ne; omega
  subst z
  let W := insert q ((N a).erase w)
  let E := univ.filter fun j => N j=W
  change 2≤E.card at many
  obtain ⟨b,bm⟩ := card_pos.mp (show 0<E.card by omega)
  obtain ⟨c,cm,cb⟩ := Finset.exists_mem_ne (s:=E) (by omega) b
  have en (j) (jm : j∈E) : N j=W := (mem_filter.mp jm).2
  have qroot : q∉({u,v}:Finset V) := by
    intro m
    apply mem_compl.mp qf
    rcases mem_insert.mp m with e|e
    · rw [e]; exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm)
    · rw [mem_singleton.mp e]; exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)
  have away (r) (rm : r∈({u,v}:Finset V)) : r∉W := fun m => (mem_insert.mp m).elim
    (fun eq => qroot (eq ▸ rm)) (fun m => outside r rm (mem_erase.mp m).2)
  have resid (j) (jm : j∈E) := locate j (en j jm ▸ away u (mem_insert_self ..)) (en j jm ▸ away v (mem_insert_of_mem (mem_singleton_self _)))
  have qj (j) (jm : j∈E) : G.Adj q j := by
    have m : q∈N j := en j jm ▸ (show q∈W from mem_insert_self ..)
    exact ((G.mem_neighborFinset _ _).mp m).symm
  exact nope.2 b (resid b bm) c (resid c cm) cb.symm (qj b bm) (qj c cm) ((en b bm).trans (en c cm).symm)

#print axioms adjacent_sevens_six_isolate_exchange_86

private theorem small_support (ht : G.CliqueFree 3) (F H : Finset V) (hs : H⊆F) (hc : H.card=5)
    (size : (G.induce (F:Set V)).edgeFinset.card=6)
    (keep : ∀ i∈F,mask G F i⊆H) (cap : ∀ i∈F,(mask G F i).card≤4) :
    ∃ X⊆H,∃ Y⊆H,Disjoint X Y ∧ X.card=2 ∧ Y.card=3 ∧ X∪Y=H ∧
      ∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈X ∧ j∈Y) ∨ (j∈X ∧ i∈Y) := by
  classical
  let J := mask G F
  have zero (i) (im : i∈F\H) : J i=∅ := eq_empty_iff_forall_notMem.mpr fun j jm =>
    (mem_sdiff.mp im).2 (keep j (mem_inter.mp jm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm,(mem_sdiff.mp im).1⟩))
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(J i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [size] at vol
  have outside := sum_eq_zero (s:=F\H) (f:=fun i => (J i).card) (fun i im => by rw [zero i im,card_empty])
  have split := sum_sdiff hs (f:=fun i => (J i).card)
  obtain ⟨s,sh,high⟩ : ∃ s∈H,3≤(J s).card := by
    by_contra! low
    have lim := sum_le_sum (s:=H) (fun i im => show (J i).card≤2 by have := low i im; omega)
    rw [sum_const,hc,Nat.nsmul_eq_mul] at lim; omega
  let Y := J s
  let X := H\Y
  have yh : Y⊆H := keep s (hs sh)
  have xh : X⊆H := sdiff_subset
  have apart : Disjoint X Y := sdiff_disjoint
  have both : X∪Y=H := sdiff_union_of_subset yh
  have sx : s∈X := mem_sdiff.mpr ⟨sh,fun m => G.loopless.irrefl s ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
  have free : Independent G Y := fun i im j jm => neighbor_independent G ht s i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have cover (i) (im : i∈F) (j) (jm : j∈F) (ij : G.Adj i j) : i∈X ∨ j∈X := by
    have ih := keep j jm (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij.symm,im⟩)
    have jh := keep i im (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,jm⟩)
    by_cases iy : i∈Y
    · exact Or.inr (mem_sdiff.mpr ⟨jh,fun jy => free i iy j jy ij⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨ih,iy⟩)
  have book := cover_volume G F X (xh.trans hs) cover
  rw [size] at book
  have max := sum_le_sum (s:=X) fun i im => cap i (hs (xh im))
  rw [sum_const,Nat.nsmul_eq_mul] at max
  have total := card_sdiff_add_card_eq_card yh
  change X.card+Y.card=H.card at total
  change 3≤Y.card at high
  have xc : X.card=2 := by omega
  have yc : Y.card=3 := by omega
  obtain ⟨t,tm,ts⟩ := Finset.exists_mem_ne (s:=X) (by omega) s
  have eq : ({s,t}:Finset V)=X := eq_of_subset_of_card_le (insert_subset sx (singleton_subset_iff.mpr tm)) (by rw [card_pair ts.symm,xc])
  have no : ¬G.Adj s t := fun m => (mem_sdiff.mp tm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr m,hs (xh tm)⟩)
  have ix : Independent G X := by
    intro i im j jm ij
    rw [←eq] at im jm
    simp only [mem_insert,mem_singleton] at im jm
    rcases im with rfl|rfl <;> rcases jm with rfl|rfl <;> first | exact ij.ne rfl | exact no ij | exact no ij.symm
  have sub (i) (im : i∈X) : J i⊆Y := fun j jm =>
    (mem_union.mp (both.symm ▸ keep i (hs (xh im)) jm)).resolve_left fun x => ix i im j x ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
  have low (i) (im : i∈X) : (J i).card≤3 := (card_le_card (sub i im)).trans_eq yc
  have all (i) (im : i∈X) : J i=Y := by
    have lim := sum_le_sum (s:=X.erase i) fun j jm => low j (mem_erase.mp jm).2
    rw [sum_const,card_erase_of_mem im,xc,Nat.nsmul_eq_mul] at lim
    have part := sum_erase_add (s:=X) (fun i => (J i).card) im
    change 2*6+_ = 2*(∑ i∈X,(J i).card) at book
    exact eq_of_subset_of_card_le (sub i im) (by omega)
  refine ⟨X,xh,Y,yh,apart,xc,yc,both,?_⟩
  intro i im j jm
  constructor
  · intro e
    rcases cover i im j jm e with a|b
    · exact Or.inl ⟨a,all i a ▸ (show j∈J i from mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,jm⟩)⟩
    · exact Or.inr ⟨b,all j b ▸ (show i∈J j from mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,im⟩)⟩
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (all i a ▸ b : j∈J i)).1
    · exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (all j a ▸ b : i∈J j)).1).symm

/-- An isolated seven at six edges leaves exactly a K2,3 and three
residual isolates. The other two isolates share their entire neighborhoods. -/
theorem adjacent_sevens_six_isolated_seven_shape_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → G.neighborFinset q∩F=∅ →
    ∃ a∈F,∃ b∈F,a≠q ∧ b≠q ∧ a≠b ∧ G.degree a=8 ∧ G.neighborFinset a=G.neighborFinset b ∧
    ∃ X⊆F,∃ Y⊆F,Disjoint X Y ∧ X.card=2 ∧ Y.card=3 ∧ F\(X∪Y)={q,a,b} ∧
      ∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈X ∧ j∈Y) ∨ (j∈X ∧ i∈Y) := by
  classical
  intro F size q qf dq iso
  let J := mask G F
  let H := F.erase q
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have fc : F.card=8 := frame.1
  obtain ⟨_,⟨q',_,_,reg⟩,⟨w,wc,_,cen⟩⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have eq : q=q' := by by_contra ne; have := reg q qf ne; omega
  subst q'
  have zeroF (z) (iz : J z=∅) (i) (im : i∈F) : z∉J i := fun m => (notMem_empty i)
    (iz ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm,im⟩ : i∈J z))
  have rows (i) (im : i∈F) : mask G H i=J i := Subset.antisymm (inter_subset_inter_left (erase_subset ..))
    (fun j jm => mem_inter.mpr ⟨(mem_inter.mp jm).1,mem_erase.mpr ⟨fun e => zeroF q iso i im (e ▸ jm),(mem_inter.mp jm).2⟩⟩)
  have upper (i) (im : i∈F) : (J i).card≤4 := by
    by_contra! n
    exact bad (adjacent_sevens_six_five_neighbors_cut_86 G sat order mass cap uv du dv size i im n)
  have other : ∃ a∈H,J a=∅ := by
    by_contra! no
    have hs : H⊆F := erase_subset ..
    have hc : H.card=7 := by change (F.erase q).card=7; rw [card_erase_of_mem qf,fc]
    have vol := FiveHighParts.induced_volume G F
    change (∑ i∈F,(J i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
    have v := sum_erase_add (s:=F) (fun i => (J i).card) qf
    change (∑ i∈H,(J i).card)+(J q).card=_ at v
    rw [size] at vol; change J q=∅ at iso; rw [iso,card_empty] at v
    have pairs := isolate_forces_twins G sat.prop order mass cap uv du dv bad q qf iso reg w wc cen
    apply support_seven_impossible G sat.prop H hc
    · simp only [sum_congr rfl (fun i im => congrArg Finset.card (rows i (hs im)))]; omega
    · intro i im; rw [rows i (hs im)]; exact no i im
    · intro i im; rw [rows i (hs im)]; exact upper i (hs im)
    · intro i im j jm ij
      have k := frame.2.2.2.2 i (hs im) j (hs jm) ij
      change 4≤(J i).card+(8-G.degree i)+((J j).card+(8-G.degree j)) at k
      rw [rows i (hs im),rows j (hs jm)]
      simpa only [reg i (hs im) (mem_erase.mp im).1,reg j (hs jm) (mem_erase.mp jm).1,Nat.sub_self,add_zero] using k
    · have transfer (i) (im : i∈H) (t) (tf : t∈F) (ne : t≠i) (e : G.neighborFinset t=G.neighborFinset i) :
          ∃ k∈H,k≠i ∧ mask G H k=mask G H i := by
        have dt := congrArg Finset.card e
        rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,reg i (hs im) (mem_erase.mp im).1] at dt
        exact ⟨t,mem_erase.mpr ⟨fun eq => by have := eq ▸ dt; omega,tf⟩,ne,congrArg (fun A => A∩H) e⟩
      intro i im j jm ij
      exact (pairs i (hs im) j (hs jm) ij).imp (fun ⟨t,tf,ne,e⟩ => transfer i im t tf ne e)
        (fun ⟨t,tf,ne,e⟩ => transfer j jm t tf ne e)
  obtain ⟨a,ah,ia⟩ := other
  obtain ⟨aq,af⟩ := mem_erase.mp ah
  have da := reg a af aq
  obtain ⟨b,bf,ba,eb⟩|⟨b,bf,_,_,_,qb,_,_⟩ := adjacent_sevens_six_isolate_exchange_86 G sat order mass cap uv du dv bad size q qf dq a af da ia
  case inr => exact False.elim ((notMem_empty b) (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qb,bf⟩ : b∈G.neighborFinset q∩F)))
  have db := congrArg Finset.card eb
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da] at db
  have bq : b≠q := fun eq => by rw [eq,dq] at db; contradiction
  let Z : Finset V := {q,a,b}
  let T := F\Z
  have zs : Z⊆F := insert_subset qf (insert_subset af (singleton_subset_iff.mpr bf))
  have zc : Z.card=3 := by change ({q,a,b}:Finset V).card=3; rw [card_insert_of_notMem (by simp [Ne.symm aq,Ne.symm bq]),card_pair ba.symm]
  have tc : T.card=5 := by change (F\Z).card=5; rw [card_sdiff_of_subset zs,fc,zc]
  have clean (i) (im : i∈F) : J i⊆T := by
    intro j jm
    refine mem_sdiff.mpr ⟨(mem_inter.mp jm).2,?_⟩
    intro m
    rcases mem_insert.mp m with e|m
    · exact zeroF q iso i im (e ▸ jm)
    rcases mem_insert.mp m with e|m
    · exact zeroF a ia i im (e ▸ jm)
    · have ib : J b=∅ := (congrArg (fun A => A∩F) eb).trans ia
      exact zeroF b ib i im (mem_singleton.mp m ▸ jm)
  obtain ⟨X,xt,Y,yt,sep,xc,yc,both,shape⟩ := small_support G sat.prop F T sdiff_subset tc size clean upper
  refine ⟨a,af,b,bf,aq,bq,ba.symm,da,eb.symm,X,xt.trans sdiff_subset,Y,yt.trans sdiff_subset,sep,xc,yc,?_,shape⟩
  rw [both]; exact Finset.sdiff_sdiff_eq_self zs

#print axioms adjacent_sevens_six_isolated_seven_shape_86

open private biclique_twin_classes from SixDoubleStar
open private central_class_bounds exceptional_outside_eight side_volume isolate_profile from BicliqueRoot
open private central_row from FiveCenters
open private biclique_row from BicliqueIsolates

/-- With six residual edges, an isolated residual seven ensures that deleting at
most seventeen undirected edges makes the entire graph bipartite. -/
theorem adjacent_sevens_six_isolated_seven_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → G.neighborFinset q∩F=∅ →
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  intro F size q qf dq isolated
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  obtain ⟨edges,⟨q',_,_,reg⟩,⟨w,_,dw,cen⟩⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  change (G.induce (C:Set V)).edgeFinset.card=16 at edges
  have eq : q=q' := by by_contra ne; have := reg q qf ne; omega
  subst q'
  obtain ⟨a,af,b,_,aq,bq,ab,da,_,X,xf,Y,yf,dis,xc,yc,rest,shape⟩ :=
    adjacent_sevens_six_isolated_seven_shape_86 G sat order mass cap uv du dv bad size q qf dq isolated
  have ai : a∈F\(X∪Y) := by rw [rest]; simp
  have qi : q∈F\(X∪Y) := by rw [rest]; simp
  have ic : (F\(X∪Y)).card=3 := by
    rw [rest,card_insert_of_notMem (by simp [Ne.symm aq,Ne.symm bq]),card_pair ab]
  have high (i) (im : i∈X∪Y) : G.degree i=8 := reg i ((union_subset xf yf) im)
    (fun eq => (mem_sdiff.mp qi).2 (eq ▸ im))
  let A := X.biUnion (fun i => G.neighborFinset i∩C)
  let B := Y.biUnion (fun i => G.neighborFinset i∩C)
  obtain ⟨ac,bc,sep,tx,ty,h,miss,ha,hb⟩ := biclique_twin_classes G sat.prop order cap uv du dv bad
    (show 15≤(G.induce (C:Set V)).edgeFinset.card by omega) X xf Y yf dis xc yc ic shape high ⟨a,ai,da⟩
  change C\(A∪B)={h} at miss
  have hc := (mem_sdiff.mp (show h∈C\(A∪B) from miss.symm ▸ mem_singleton_self h)).1
  let N (i : V) := G.neighborFinset i
  change ∀ j∈X,N j=A∪Y at tx
  change ∀ j∈Y,N j=B∪X at ty
  have asub : A⊆C := fun i im => by obtain ⟨j,_,m⟩ := mem_biUnion.mp im; exact (mem_inter.mp m).2
  have bsub : B⊆C := fun i im => by obtain ⟨j,_,m⟩ := mem_biUnion.mp im; exact (mem_inter.mp m).2
  have free (j) : Independent G (N j) := fun x xm y ym => neighbor_independent G sat.prop j x y xm ym
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<Y.card by omega)
  have ia : Independent G A := fun j jm k km => free x j ((tx x xm).symm ▸ mem_union_left _ jm) k ((tx x xm).symm ▸ mem_union_left _ km)
  have ib : Independent G B := fun j jm k km => free y j ((ty y ym).symm ▸ mem_union_left _ jm) k ((ty y ym).symm ▸ mem_union_left _ km)
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have fc : F.card=8 := frame.1
  have cc : C.card=12 := frame.2.1
  have cf : Disjoint C F := disjoint_compl_right.mono_left sdiff_subset
  obtain ⟨_,degreeA,degreeB⟩ := central_class_bounds G fc cf (central_row G sat.prop uv) xf yf xc yc asub bsub sep tx ty
  have subT : N a⊆C := by
    have all := frame.2.2.1 a af
    rw [(biclique_row G xf yf dis shape).2.2 a ai,union_empty] at all
    change mask G C a=N a at all
    exact all ▸ inter_subset_right
  have eight : (N a).card=8 := (G.card_neighborFinset_eq_degree _).trans da
  have spare (P : Finset V) (sub : P⊆A∪B) : (∑ i∈P,(8-G.degree i))≤1 := by
    have bound (i) (im : i∈P) : 8-G.degree i ≤ if i=w then 1 else 0 := by
      by_cases eq : i=w
      · rw [eq,if_pos rfl,dw]
      · simp [eq,cen i ((union_subset asub bsub) (sub im)) eq]
    apply (sum_le_sum (s:=P) bound).trans
    by_cases wm : w∈P <;> simp [wm]
  let U := (N u).erase v
  let D := (N v).erase u
  obtain ⟨split,apart,uc,dc,iu,id⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at split
  have finish (R S : Finset V) (join : R∪S=C) (ds : Disjoint R S) (rc : R.card=6) (sc : S.card=6)
      (ir : Independent G R) (is' : Independent G S) (hs : h∈S) : False := by
    have n := side_volume G join ds ir is' edges
    have count : 15≤∑ i∈S,(mask G R i).card := by omega
    have off := exceptional_outside_eight G cc sc hs join is' count asub bsub sep miss ia ib ha hb subT eight (free a)
    have fits : N a⊆A∪B := by
      intro j jm
      by_contra outside
      have eq : j=h := mem_singleton.mp (miss ▸ mem_sdiff.mpr ⟨subT jm,outside⟩)
      exact off (eq ▸ jm)
    have bound := (isolate_profile G asub bsub sep miss ac bc ia ib join ds sc rc is' ir hs count ha hb
      degreeA degreeB spare fits eight (free a)).2.2.2
    omega
  rcases mem_union.mp (split.symm ▸ hc) with hm|hm
  · exact finish D U ((union_comm D U).trans split) apart.symm dc uc id iu hm
  · exact finish U D split apart uc dc iu id hm

#print axioms adjacent_sevens_six_isolated_seven_cut_86

/-- The unique residual seven of a surviving six-edge case meets a residual eight. -/
theorem adjacent_sevens_six_marked_edge_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∃ q∈F,G.degree q=7 ∧ (∀ i∈F,i≠q → G.degree i=8) ∧ ∃ j∈F,G.Adj q j ∧ G.degree j=8 := by
  classical
  intro F size
  obtain ⟨_,⟨q,qf,dq,high⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have non : (G.neighborFinset q∩F).Nonempty := by
    by_contra empty
    exact bad (adjacent_sevens_six_isolated_seven_cut_86 G sat order mass cap uv du dv size q qf dq (not_nonempty_iff_eq_empty.mp empty))
  obtain ⟨j,jm⟩ := non
  obtain ⟨m,jf⟩ := mem_inter.mp jm
  have e := (G.mem_neighborFinset _ _).mp m
  exact ⟨q,qf,dq,high,j,jf,e,high j jf e.ne.symm⟩

#print axioms adjacent_sevens_six_marked_edge_86

end Erdos23AdjacentNine
