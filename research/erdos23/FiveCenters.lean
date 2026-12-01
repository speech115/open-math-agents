import DoubleStar

/-! Locate the residual deficit in a five-edge two-vertex cover. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint neighbor_independent residual_edge_frame residual_clean_twin Independent from AdjacentNine
open private one_central_root from FiveHub
open private cover_rows private_leaf swap_ends from Bridge
open private one_hole from DoubleStar
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem central_row {u v : V} (ht : G.CliqueFree 3) (uv : G.Adj u v) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ x∈C,1+(mask G C x).card+(mask G F x).card=G.degree x := by
  classical
  intro F C x xc
  let A := G.neighborFinset u∪G.neighborFinset v
  let R : Finset V := {u,v}
  have sub : R⊆A := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have sep : Disjoint R C := disjoint_left.mpr (fun _ rm cm => (mem_sdiff.mp cm).2 rm)
  have one : (mask G R x).card=1 := one_central_root G ht uv xc
  rw [←one,←mask_add G x R C sep,show R∪C=A from union_sdiff_of_subset sub,
    ←mask_add G x A F (show Disjoint A F from disjoint_compl_right),show A∪F=univ from union_compl _]
  simp [mask]

-- If changing one neighbor of a residual center must produce two twins,
-- a retained noncenter leaf confines both new vertices to the other center.
private theorem exchange_at_leaf (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V} :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ s∈F,∀ t : V,∀ z∈F,∀ q∈F,G.Adj s z → G.Adj s q → q≠z → q≠s → q≠t →
      (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
      (∀ x∈F,mask G F x=mask G F s → x=s) → G.degree s=8 →
      (∀ x∈(G.neighborFinset s).erase z,G.degree x=8) →
      ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F s sf t z zf q qf sz sq qz qs qt cover unique hs clean
  by_contra bad
  let N (x : V) := G.neighborFinset x
  have noRoot (i) (im : i∈F) (r : V) (br : r=u ∨ r=v) : r∉N i := by
    intro m
    have h := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm
    exact mem_compl.mp im (br.elim (fun e => mem_union_left _ (e ▸ h)) (fun e => mem_union_right _ (e ▸ h)))
  have residual (y) (nu : u∉N y) (nv : v∉N y) : y∈F := by
    apply mem_compl.mpr
    intro m
    rcases mem_union.mp m with a|a
    · exact nu ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp a).symm)
    · exact nv ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp a).symm)
  have uniq (y) (eq : N y=N s) : y=s :=
    unique y (residual y (eq.symm ▸ noRoot s sf u (Or.inl rfl)) (eq.symm ▸ noRoot s sf v (Or.inr rfl)))
      (congrArg (fun A : Finset V => A∩F) eq)
  obtain ⟨r,zr,_,_,many⟩ := exchange_obstruction_86 G sat order mass cap hs ((G.mem_neighborFinset _ _).mpr sz) clean uniq bad
  let T := insert r ((N s).erase z)
  let E := univ.filter (fun y => N y=T)
  change 2≤E.card at many
  have out (k : V) (bk : k=u ∨ k=v) : k∉T := by
    intro m
    exact (mem_insert.mp m).elim (fun e => noRoot z zf k bk (e.symm ▸ (show r∈N z from (G.mem_neighborFinset _ _).mpr zr)))
      (fun m => noRoot s sf k bk (mem_erase.mp m).2)
  have notS : N s≠T := by
    intro h
    have zT : z∈T := h ▸ (show z∈N s from (G.mem_neighborFinset _ _).mpr sz)
    exact (mem_insert.mp zT).elim zr.ne (fun m => (mem_erase.mp m).1 rfl)
  have pinned : E⊆{t} := by
    intro y ym
    have eq : N y=T := (mem_filter.mp ym).2
    have yf := residual y (eq.symm ▸ out u (Or.inl rfl)) (eq.symm ▸ out v (Or.inr rfl))
    have qm : q∈N y := eq.symm ▸ (mem_insert_of_mem (b:=r) (mem_erase.mpr ⟨qz,(G.mem_neighborFinset _ _).mpr sq⟩) : q∈T)
    have h := cover y yf q qf ((G.mem_neighborFinset _ _).mp qm)
    rcases h with a|a|a|a
    · exact False.elim (notS (a ▸ eq))
    · exact mem_singleton.mpr a
    · exact False.elim (qs a)
    · exact False.elim (qt a)
  have lim := card_le_card pinned
  rw [card_singleton] at lim; omega

-- The degree-two center t has a full shared neighbor q. The central
-- neighborhoods of t and q partition C, leaving at most two possible
-- common central neighbors of t and a private leaf z of s.
private theorem private_shared_overlap (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ s∈F,∀ t∈F,∀ z∈F,∀ q∈F,¬G.Adj s t → G.Adj s z → ¬G.Adj t z →
      G.Adj s q → G.Adj t q → (mask G F s).card=3 → (mask G F t).card=2 →
      (mask G F z).card=1 → (mask G F q).card=2 → 7≤G.degree s → 7≤G.degree z →
      (G.degree z=7 → G.degree s=8) → G.degree t=8 → G.degree q=8 →
      ∀ c∈C,G.degree c=7 → (∀ x∈C,x≠c → G.degree x=8) →
      G.degree z=7 ∧ ¬G.Adj s c := by
  classical
  intro F C s sf t tf z zf q qf st sz tz sq tq ds dt dz dq hs hz szfull ht hq c cc' dc other
  let N (x : V) := G.neighborFinset x
  let W (x : V) := mask G C x
  let J (x : V) := mask G F x
  let K := W z∩W t
  obtain ⟨fc,cc,parts,row,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc; change C.card=12 at cc
  change ∀ x∈F,W x∪J x=N x at parts
  change ∀ x∈F,(W x).card+((J x).card+(8-G.degree x))=8 at row
  change (J s).card=3 at ds; change (J t).card=2 at dt
  change (J z).card=1 at dz; change (J q).card=2 at dq
  have rt := row t tf; have rs := row s sf; have rz := row z zf; have rq := row q qf
  have wt : (W t).card=6 := by omega
  have wq : (W q).card=6 := by omega
  have whole : W t∪W q=C := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    change C.card≤(W t∪W q).card
    rw [card_union_of_disjoint (show Disjoint (W t) (W q) from mask_disjoint G sat.prop C tq),cc,wt,wq]
  have incl : W s⊆W t := fun x xm => (mem_union.mp (whole.symm ▸ (mem_inter.mp xm).2)).resolve_right
    (fun xq => disjoint_left.mp (mask_disjoint G sat.prop C sq) xm xq)
  have sep : Disjoint K (W s) := (mask_disjoint G sat.prop C sz.symm).mono_left inter_subset_left
  have kbound := card_le_card (show K∪W s⊆W t from union_subset inter_subset_right incl)
  rw [card_union_of_disjoint sep,wt] at kbound
  have jz : J z={s} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sz.symm,sf⟩))
    rw [card_singleton]; exact dz.le
  have zt : z≠t := fun e => st (e ▸ sz)
  obtain ⟨L,iz,it,cz,ct⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat zt (fun e => tz e.symm)
  have one : L.card=1 := by have k := cz.2; rw [card_insert_of_notMem iz] at k; omega
  obtain ⟨m,me⟩ := card_eq_one.mp one
  subst L
  have zm : G.Adj z m := cz.1 (by simp) (by simp) (by simpa using iz)
  have tm : G.Adj t m := ct.1 (by simp) (by simp) (by simpa using it)
  have mc : m∈C := by
    have n : m∈N z := (G.mem_neighborFinset _ _).mpr zm
    rcases mem_union.mp ((parts z zf).symm ▸ n) with a|a
    · exact (mem_inter.mp a).2
    · have e := mem_singleton.mp (jz ▸ a)
      exact False.elim (st (e ▸ tm.symm))
  have mk : m∈K := mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zm,mc⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tm,mc⟩⟩
  have estimate (i) (im : i∈K) : G.degree i+(W z).card≤12+K.card := by
    obtain ⟨zi,ti⟩ := mem_inter.mp im
    have ic := (mem_inter.mp zi).2
    have iz' := ((G.mem_neighborFinset _ _).mp (mem_inter.mp zi).1).symm
    have it' := ((G.mem_neighborFinset _ _).mp (mem_inter.mp ti).1).symm
    have no : s∉J t := fun x => st ((G.mem_neighborFinset _ _).mp (mem_inter.mp x).1).symm
    have boundF : J i⊆F\insert s (J t) := by
      intro j jm
      refine mem_sdiff.mpr ⟨(mem_inter.mp jm).2,?_⟩
      intro included
      rcases mem_insert.mp included with e|e
      · subst j; exact disjoint_left.mp (mask_disjoint G sat.prop C sz.symm) zi (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm,ic⟩)
      · exact disjoint_left.mp (mask_disjoint G sat.prop F it') jm e
    have fbound := card_le_card boundF
    rw [card_sdiff_of_subset (insert_subset sf (show J t⊆F from inter_subset_right)),card_insert_of_notMem no,fc,dt] at fbound
    have boundC : W i⊆C\(W z∪W t) := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun p =>
      (mem_union.mp p).elim (fun e => disjoint_left.mp (mask_disjoint G sat.prop C iz') jm e)
        (fun e => disjoint_left.mp (mask_disjoint G sat.prop C it') jm e)⟩
    have cbound := card_le_card boundC
    have cu : W z∪W t⊆C := union_subset inter_subset_right inter_subset_right
    have small := card_le_card cu
    rw [card_sdiff_of_subset cu,cc] at cbound; rw [cc] at small
    have sum := card_union_add_card_inter (W z) (W t)
    change (W z∪W t).card+K.card=_ at sum
    have deg : 1+(W i).card+(J i).card=G.degree i := central_row G sat.prop uv i ic
    omega
  have mkpos := card_pos.mpr (show K.Nonempty from ⟨m,mk⟩)
  have z7 : G.degree z=7 := by
    by_contra ne
    have cz' := cap z
    have wz : (W z).card=7 := by omega
    have sub : K⊆{c} := by
      intro i im
      by_contra h
      have notc : i≠c := fun e => h (mem_singleton.mpr e)
      have high := other i (mem_inter.mp (mem_inter.mp im).1).2 notc
      have h := estimate i im; omega
    have lim := card_le_card sub; rw [card_singleton] at lim
    have low : 7≤G.degree m := by by_cases e : m=c; exact e ▸ dc.ge; exact (other m mc e).ge.trans' (by decide)
    have x := estimate m mk; omega
  refine ⟨z7,?_⟩
  by_contra edge
  have cs : c∈W s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,cc'⟩
  have ne : m≠c := fun e => disjoint_left.mp sep mk (e.symm ▸ cs)
  have high := other m mc ne
  have e := estimate m mk
  have highS := szfull z7
  omega

/-- When the two covering centers are nonadjacent, full ambient degree at
the center of residual degree two suffices for the seventeen-edge cut. -/
theorem adjacent_sevens_five_two_center_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 →
    ∀ s∈F,∀ t∈F,s≠t → ¬G.Adj s t → (G.neighborFinset s∩F).card=3 → (G.neighborFinset t∩F).card=2 →
      G.degree t=8 → (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
      ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size s sf t tf ne st ds dt ht cover
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let J (i : V) := mask G F i
  change (J s).card=3 at ds; change (J t).card=2 at dt
  obtain ⟨_,_,⟨w,_,w7,_,other⟩,⟨c,cc,c7,full⟩⟩ :=
    adjacent_sevens_five_one_deficit_86 G sat order mass cap uv du dv bad size
  have minimum (x) (xf : x∈F) : 7≤G.degree x := by
    by_cases eq : x=w
    · exact eq ▸ w7.ge
    · rw [other x xf eq]; decide
  have identify (x) (xf : x∈F) (seven : G.degree x=7) : x=w := by
    by_contra e; have := other x xf e; omega
  obtain ⟨sub,leaf,both,uniq⟩ := cover_rows G F sf tf ne cover ds (Or.inr dt)
  obtain ⟨z,zf,sz,zt,tz⟩ := private_leaf G sat.prop F ds (Or.inr dt)
  have dz := leaf z zf sz.ne.symm zt sz tz
  obtain ⟨q,qm,qw⟩ := Finset.exists_mem_ne (s:=J t) (by omega) w
  have qf := (mem_inter.mp qm).2
  have tq := (G.mem_neighborFinset _ _).mp (mem_inter.mp qm).1
  have qs : q≠s := fun e => st (e ▸ tq.symm)
  have qt := tq.ne.symm
  have hq := other q qf qw
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have weight := frame.2.2.2.2 t tf q qf tq
  change 4≤(J t).card+(8-G.degree t)+((J q).card+(8-G.degree q)) at weight
  have pair : J q={s,t} := eq_of_subset_of_card_le (sub q qf qs qt) (by
    rw [card_pair ne]; omega)
  have sq : G.Adj s q := ((G.mem_neighborFinset _ _).mp (mem_inter.mp
    (show s∈J q from pair.symm ▸ mem_insert_self _ _)).1).symm
  have dq := both q qf qs qt sq tq
  have szfull (eq : G.degree z=7) : G.degree s=8 :=
    other s sf (fun e => sz.ne (e.trans (identify z zf eq).symm))
  obtain ⟨z7,sc⟩ := private_shared_overlap G sat order cap uv du dv s sf t tf z zf q qf st sz tz sq tq
    ds dt dz dq (minimum s sf) (minimum z zf) szfull ht hq c cc c7 full
  have zw := identify z zf z7
  have clean (x) (xm : x∈(G.neighborFinset s).erase z) : G.degree x=8 := by
    obtain ⟨xz,xs⟩ := mem_erase.mp xm
    rcases mem_union.mp ((frame.2.2.1 s sf).symm ▸ xs) with a|a
    · exact full x (mem_inter.mp a).2 (fun e => sc (e ▸ (G.mem_neighborFinset _ _).mp xs))
    · exact other x (mem_inter.mp a).2 (fun e => xz (e.trans zw.symm))
  exact bad (exchange_at_leaf G sat order mass cap (u:=u) (v:=v) s sf t z zf q qf sz sq
    (fun e => tz (e ▸ tq)) qs qt cover uniq (szfull z7) clean)

#print axioms adjacent_sevens_five_two_center_cut_86

/-- In any five-edge obstruction the unique residual degree-seven vertex
is a covering center. The unique degree-seven vertex in C is adjacent to
the other center, which has three residual neighbors and ambient degree eight. -/
theorem adjacent_sevens_five_deficient_cover_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ b : V → Bool,lossOn G univ b≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    let d := fun i => (G.neighborFinset i∩F).card
    (G.induce (F : Set V)).edgeFinset.card=5 →
    ∃ s∈F,∃ t∈F,s≠t ∧ G.degree s=8 ∧ G.degree t=7 ∧ (∀ x∈F,x≠t → G.degree x=8) ∧
      (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) ∧
      d s=3 ∧ ((G.Adj s t ∧ d t=3) ∨ (¬G.Adj s t ∧ d t=2)) ∧
      ∃ c∈C,G.degree c=7 ∧ G.Adj s c ∧ ∀ x∈C,x≠c → G.degree x=8 := by
  classical
  intro F C d size
  obtain ⟨_,_,⟨w,wf,w7,_,fullF⟩,⟨c,cc,c7,fullC⟩⟩ :=
    adjacent_sevens_five_one_deficit_86 G sat order mass cap uv du dv bad size
  let covers (s t : V) := ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t
  let shape (s t : V) := (G.Adj s t ∧ d t=3) ∨ (¬G.Adj s t ∧ d t=2)
  have central (s) (sf : s∈F) (ne : s≠w) (cov : covers s w) (ds : d s=3) (alt : shape s w) :
      G.Adj s c := by
    by_contra sc
    have hs := fullF s sf ne
    have clean (x) (xs : x∈G.neighborFinset s) (xw : x≠w) : G.degree x=8 := by
      have row := (residual_edge_frame G sat.prop order cap uv du dv).2.2.1 s sf
      rcases mem_union.mp (row.symm ▸ xs) with a|a
      · exact fullC x (mem_inter.mp a).2 (fun e => sc (e ▸ (G.mem_neighborFinset _ _).mp xs))
      · exact fullF x (mem_inter.mp a).2 xw
    have dist : G.Adj s w ∨ d w=2 := alt.imp And.left And.right
    have unique := (cover_rows G F sf wf ne cov ds dist).2.2.2
    by_cases sw : G.Adj s w
    · obtain ⟨q,qm,qw⟩ := Finset.exists_mem_ne (s:=mask G F s) (by change 1<d s; omega) w
      have sq := (G.mem_neighborFinset _ _).mp (mem_inter.mp qm).1
      exact bad (exchange_at_leaf G sat order mass cap (u:=u) (v:=v) s sf w w wf q (mem_inter.mp qm).2
        sw sq qw sq.ne.symm qw cov unique hs (fun x xm => clean x (mem_erase.mp xm).2 (mem_erase.mp xm).1))
    · obtain ⟨y,yf,ys,eq⟩ := residual_clean_twin G sat.prop order mass cap (u:=u) (v:=v) bad s sf hs
        (fun x xs => clean x xs (fun e => sw (e ▸ (G.mem_neighborFinset _ _).mp xs)))
      exact ys (unique y yf (congrArg (fun A : Finset V => A∩F) eq))
  suffices h : ∃ s∈F,s≠w ∧ covers s w ∧ d s=3 ∧ shape s w by
    obtain ⟨s,sf,sw,cov,ds,alt⟩ := h
    exact ⟨s,sf,w,wf,sw,fullF s sf sw,w7,fullF,cov,ds,alt,c,cc,c7,central s sf sw cov ds alt,fullC⟩
  obtain ⟨_,s,sf,t,tf,ne,cov,types⟩ := adjacent_sevens_five_cover_degrees_86 G sat order mass cap uv du dv bad size
  have rev : covers t s := fun i im j jm e => swap_ends (cov i im j jm e)
  have nonadj (s) (sf : s∈F) (t) (tf : t∈F) (ne : s≠t) (st : ¬G.Adj s t)
      (ds : d s=3) (dt : d t=2) (cov : covers s t) : t=w := by
    by_contra tw
    exact bad (adjacent_sevens_five_two_center_cut_86 G sat order mass cap uv du dv size s sf t tf ne st ds dt
      (fullF t tf tw) cov)
  rcases types with ⟨st,ds,dt⟩|⟨st,⟨ds,dt⟩|⟨ds,dt⟩⟩
  · by_cases sw : s=w
    · subst s; exact ⟨t,tf,ne.symm,rev,dt,Or.inl ⟨st.symm,ds⟩⟩
    · have tw : t=w := by
        by_contra tw
        exact bad (adjacent_sevens_five_full_centers_cut_86 G sat order mass cap uv du dv size s sf t tf
          st ds dt (fullF s sf sw) (fullF t tf tw) cov)
      subst t; exact ⟨s,sf,ne,cov,ds,Or.inl ⟨st,dt⟩⟩
  · have e := nonadj s sf t tf ne st ds dt cov
    subst t; exact ⟨s,sf,ne,cov,ds,Or.inr ⟨st,dt⟩⟩
  · have ts : ¬G.Adj t s := fun e => st e.symm
    have e := nonadj t tf s sf ne.symm ts dt ds rev
    subst s; exact ⟨t,tf,ne.symm,rev,dt,Or.inr ⟨ts,ds⟩⟩

#print axioms adjacent_sevens_five_deficient_cover_86

-- The central neighbors of a private leaf at the full center are exactly
-- the complement of its parent's central neighbors. A leaf at the other
-- center misses just one more vertex. This pins all three central vertices
-- outside both parent neighborhoods to the same central neighbor.
private theorem adjacent_centers_impossible (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ s∈F,∀ t∈F,G.Adj s t → (mask G F s).card=3 → (mask G F t).card=3 →
      G.degree s=8 → G.degree t=7 → (∀ x∈F,x≠t → G.degree x=8) →
      (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
      ∀ c∈C,G.degree c=7 → G.Adj s c → (∀ x∈C,x≠c → G.degree x=8) → False := by
  classical
  intro F C s sf t tf st ds dt hs ht fullF cover c cm c7 sc fullC
  let N (i : V) := G.neighborFinset i
  let W (i : V) := mask G C i
  let J (i : V) := mask G F i
  let A := W s
  let B := W t
  let H := C\(A∪B)
  let D : Finset V := {s,t}
  have dsub : D⊆F := insert_subset sf (singleton_subset_iff.mpr tf)
  have dcard : D.card=2 := card_pair st.ne
  obtain ⟨fc,cc,_,row,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc; change C.card=12 at cc
  change ∀ i∈F,(W i).card+((J i).card+(8-G.degree i))=8 at row
  change (J s).card=3 at ds; change (J t).card=3 at dt
  have ac : A.card=5 := by have z := row s sf; change (W s).card=5; omega
  have bc : B.card=4 := by have z := row t tf; change (W t).card=4; omega
  have asub : A⊆C := inter_subset_right
  have bsub : B⊆C := inter_subset_right
  have ab : Disjoint A B := mask_disjoint G sat.prop C st
  have hc : H.card=3 := by
    change (C\(A∪B)).card=3
    rw [card_sdiff_of_subset (union_subset asub bsub),cc,card_union_of_disjoint ab,ac,bc]
  have ca : c∈A := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sc,cm⟩
  have off (h) (hm : h∈H) : h∉A ∧ h∉B ∧ h∈C :=
    ⟨fun ha => (mem_sdiff.mp hm).2 (mem_union_left _ ha),fun hb => (mem_sdiff.mp hm).2 (mem_union_right _ hb),(mem_sdiff.mp hm).1⟩
  have fullH (h) (hm : h∈H) : G.degree h=8 :=
    fullC h (off h hm).2.2 (fun e => (off h hm).1 (e.symm ▸ ca))
  have symmetric (x y) (xc : x∈C) (ym : y∈W x) : x∈W y :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).symm,xc⟩
  have rowC (i) (ic : i∈C) : 1+(W i).card+(J i).card=G.degree i := central_row G sat.prop uv i ic
  have jbound (h) (hm : h∈H) : J h⊆F\D := by
    intro x xm
    have hx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
    refine mem_sdiff.mpr ⟨(mem_inter.mp xm).2,?_⟩
    intro xd
    rcases mem_insert.mp xd with e|e
    · subst x; exact (off h hm).1 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hx.symm,(off h hm).2.2⟩)
    · have e' := mem_singleton.mp e; subst x
      exact (off h hm).2.1 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hx.symm,(off h hm).2.2⟩)
  have six : (F\D).card=6 := by rw [card_sdiff_of_subset dsub,fc,dcard]
  have touch (h) (hm : h∈H) : (W h).Nonempty := by
    have r := rowC h (off h hm).2.2
    have z := card_le_card (jbound h hm); rw [six] at z
    have f := fullH h hm; exact card_pos.mp (by omega)
  have leaf (a b : V) (af : a∈F) (bf : b∈F) (e : G.Adj a b) (deg : (J a).card=3)
      (cov : ∀ i∈F,∀ j∈F,G.Adj i j → i=a ∨ i=b ∨ j=a ∨ j=b) :
      ∃ z∈F,G.Adj a z ∧ z≠a ∧ z≠b ∧ (J z).card=1 := by
    obtain ⟨z,zf,az,zb,bz⟩ := private_leaf G sat.prop F deg (Or.inl e)
    exact ⟨z,zf,az,az.ne.symm,zb,(cover_rows G F af bf e.ne cov deg (Or.inl e)).2.1 z zf az.ne.symm zb az bz⟩
  obtain ⟨l,lf,sl,_,lt,dl⟩ := leaf s t sf tf st ds cover
  obtain ⟨r,rf,tr,rt,_,dr⟩ := leaf t s tf sf st.symm dt (fun i im j jm e => swap_ends (cover i im j jm e))
  have l7 : (W l).card=7 := by have z := row l lf; have f := fullF l lf lt; omega
  have r7 : (W r).card=7 := by have z := row r rf; have f := fullF r rf rt; omega
  have complement : A∪W l=C := by
    apply eq_of_subset_of_card_le (union_subset asub (show W l⊆C from inter_subset_right))
    rw [card_union_of_disjoint (show Disjoint A (W l) from mask_disjoint G sat.prop C sl),cc,ac,l7]
  obtain ⟨p,hole⟩ := one_hole C B (W r) bc r7 cc bsub inter_subset_right (mask_disjoint G sat.prop C tr)
  have pinned (h) (hm : h∈H) (hp : h≠p) : W h⊆{p} ∧ W h⊆A := by
    obtain ⟨ha,hb,ch⟩ := off h hm
    have lh := (mem_union.mp (complement.symm ▸ ch)).resolve_left ha
    have rh : h∈W r := by
      by_contra n
      have i : h∈insert p B := hole ▸ (mem_sdiff.mpr ⟨ch,n⟩ : h∈C\W r)
      exact hb ((mem_insert.mp i).resolve_left hp)
    have inA : W h⊆A := by
      intro y ym
      exact (mem_union.mp (complement.symm ▸ (mem_inter.mp ym).2)).resolve_right
        (fun yl => disjoint_left.mp (mask_disjoint G sat.prop C ((G.mem_neighborFinset _ _).mp (mem_inter.mp lh).1).symm) ym yl)
    refine ⟨?_,inA⟩
    intro y ym
    have out : y∉W r := fun yr => disjoint_left.mp
      (mask_disjoint G sat.prop C ((G.mem_neighborFinset _ _).mp (mem_inter.mp rh).1).symm) ym yr
    have i : y∈insert p B := hole ▸ (mem_sdiff.mpr ⟨(mem_inter.mp ym).2,out⟩ : y∈C\W r)
    exact mem_singleton.mpr ((mem_insert.mp i).resolve_right (fun yb => disjoint_left.mp ab (inA ym) yb))
  obtain ⟨h,hm,hp⟩ := Finset.exists_mem_ne (s:=H) (by omega) p
  obtain ⟨k,km⟩ := touch h hm
  have kp := mem_singleton.mp ((pinned h hm hp).1 km)
  have pa : p∈A := kp ▸ (pinned h hm hp).2 km
  have pc := asub pa
  have allH (x) (xm : x∈H) : W x={p} :=
    eq_of_subset_of_card_le (pinned x xm (fun e => (off x xm).1 (e.symm ▸ pa))).1
      (by rw [card_singleton]; exact card_pos.mpr (touch x xm))
  have ph : G.Adj p h := ((G.mem_neighborFinset _ _).mp (mem_inter.mp (show p∈W h from (allH h hm).symm ▸ mem_singleton_self _)).1).symm
  have jh : J h=F\D := eq_of_subset_of_card_le (jbound h hm) (by
    have line := rowC h (off h hm).2.2
    rw [allH h hm,card_singleton,fullH h hm] at line
    rw [six]; omega)
  have sp := (G.mem_neighborFinset _ _).mp (mem_inter.mp pa).1
  have jp : J p⊆{s} := by
    intro y ym
    have yf := (mem_inter.mp ym).2
    have yd : y∈D := by
      by_contra yd
      have yh : y∈J h := jh.symm ▸ (mem_sdiff.mpr ⟨yf,yd⟩ : y∈F\D)
      exact disjoint_left.mp (mask_disjoint G sat.prop F ph) ym yh
    rcases mem_insert.mp yd with eq|eq
    · exact mem_singleton.mpr eq
    · have yt := mem_singleton.mp eq; subst y
      exact False.elim (neighbor_independent G sat.prop s p t (mem_inter.mp pa).1 ((G.mem_neighborFinset _ _).mpr st)
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
  have jpc := card_le_card jp; rw [card_singleton] at jpc
  have seven : 7≤G.degree p := by
    by_cases eq : p=c
    · exact eq ▸ c7.ge
    · rw [fullC p pc eq]; decide
  have wp : 5≤(W p).card := by have line := rowC p pc; omega
  let U := (N u).erase v
  let T := (N v).erase u
  have core : U∪T=C := by
    ext i
    by_cases e : i=u
    · subst i; simp [U,T,C,N]
    by_cases f : i=v
    · subst i; simp [U,T,C,N]
    simp [U,T,C,N,e,f]
  have uc : U.card=6 := by change ((N u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have tc : T.card=6 := by change ((N v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  have ind (x y : V) : Independent G ((N x).erase y) := fun i im j jm =>
    neighbor_independent G sat.prop x i j (mem_erase.mp im).2 (mem_erase.mp jm).2
  have sides (P Q : Finset V) (whole : P∪Q=C) (pp : p∈P) (p6 : P.card=6) (q6 : Q.card=6) (ip : Independent G P) : False := by
    have across (x) (xp : x∈P) : W x⊆Q := by
      intro y ym
      exact (mem_union.mp (whole.symm ▸ (mem_inter.mp ym).2)).resolve_left
        (fun yp => ip x xp y yp ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
    have dis : Disjoint (W p) (A∩Q) := (mask_disjoint G sat.prop C sp.symm).mono_right inter_subset_left
    have bnd := card_le_card (show W p∪(A∩Q)⊆Q from union_subset (across p pp) inter_subset_right)
    rw [card_union_of_disjoint dis,q6] at bnd
    have hout (x) (xp : x∈P) : x∉H := by
      intro xm
      have px := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show p∈W x from (allH x xm).symm ▸ mem_singleton_self _)).1
      exact ip x xp p pp px
    obtain ⟨x,xp,xa⟩ : ∃ x∈P,x∉A := by
      by_contra! sub
      have z := card_le_card (show P⊆A from sub); omega
    have xc : x∈C := whole ▸ mem_union_left Q xp
    have xb : x∈B := by
      by_contra n
      exact hout x xp (mem_sdiff.mpr ⟨xc,fun m => (mem_union.mp m).elim xa n⟩)
    have full := fullC x xc (fun e => xa (e.symm ▸ ca))
    have tx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xb).1
    have smallW : W x⊆A∩Q := by
      intro y ym
      refine mem_inter.mpr ⟨?_,across x xp ym⟩
      by_contra ya
      have yb : y∉B := fun m => disjoint_left.mp (mask_disjoint G sat.prop C tx.symm) ym m
      have yh : y∈H := mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun m => (mem_union.mp m).elim ya yb⟩
      have xy := symmetric x y xc ym
      rw [allH y yh] at xy
      exact xa ((mem_singleton.mp xy).symm ▸ pa)
    have smallJ : J x⊆F\J t := fun y ym => mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun yt =>
      disjoint_left.mp (mask_disjoint G sat.prop F tx.symm) ym yt⟩
    have bw := card_le_card smallW
    have bj := card_le_card smallJ
    rw [card_sdiff_of_subset (show J t⊆F from inter_subset_right),fc,dt] at bj
    have line := rowC x xc
    omega
  rcases mem_union.mp (core.symm ▸ pc) with a|b
  · exact sides U T core a uc tc (ind u v)
  · exact sides T U ((union_comm ..).trans core) b tc uc (ind v u)

/-- With five residual edges, failure of the cut forces a nonadjacent
cover of residual degrees three and two. Only the second center has
ambient degree seven in F. -/
theorem adjacent_sevens_five_nonadjacent_cover_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ b : V → Bool,lossOn G univ b≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F : Set V)).edgeFinset.card=5 →
    ∃ s∈F,∃ t∈F,s≠t ∧ ¬G.Adj s t ∧ (G.neighborFinset s∩F).card=3 ∧ (G.neighborFinset t∩F).card=2 ∧
      G.degree s=8 ∧ G.degree t=7 ∧ (∀ x∈F,x≠t → G.degree x=8) ∧
      (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) ∧
      ∃ c∈C,G.degree c=7 ∧ G.Adj s c ∧ ∀ x∈C,x≠c → G.degree x=8 := by
  classical
  intro F C size
  obtain ⟨s,sf,t,tf,ne,hs,ht,full,cov,ds,kind,c,cm,c7,sc,other⟩ :=
    adjacent_sevens_five_deficient_cover_86 G sat order mass cap uv du dv bad size
  rcases kind with ⟨st,dt⟩|⟨st,dt⟩
  · exact False.elim (adjacent_centers_impossible G sat order cap uv du dv s sf t tf st ds dt hs ht full cov c cm c7 sc other)
  · exact ⟨s,sf,t,tf,ne,st,ds,dt,hs,ht,full,cov,c,cm,c7,sc,other⟩

#print axioms adjacent_sevens_five_nonadjacent_cover_86

/-- Two distinct vertices with at least three residual neighbors suffice,
including every five-edge double star. -/
theorem adjacent_sevens_five_two_hubs_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 →
    ∀ a∈F,∀ b∈F,a≠b → 3≤(G.neighborFinset a∩F).card → 3≤(G.neighborFinset b∩F).card →
      ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size a af b bf ne da db
  by_contra bad
  obtain ⟨s,sf,t,tf,st,_,ds,dt,_,_,_,cov,_⟩ :=
    adjacent_sevens_five_nonadjacent_cover_86 G sat order mass cap uv du dv bad size
  have sub := (cover_rows G F sf tf st cov ds (Or.inr dt)).1
  have unique (i) (im : i∈F) (di : 3≤(mask G F i).card) : i=s := by
    by_contra ns
    by_cases nt : i=t
    · subst i; change (mask G F t).card=2 at dt; omega
    · have le := card_le_card (sub i im ns nt); rw [card_pair st] at le; omega
  exact ne ((unique a af da).trans (unique b bf db).symm)

#print axioms adjacent_sevens_five_two_hubs_cut_86
end Erdos23AdjacentNine
