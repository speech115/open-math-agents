import IsolatedSeven

/-! A residual leaf of ambient degree seven in the six-edge case. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint Independent residual_edge_frame neighbor_independent
  volume_peel volume_union independent_zero FiveHighParts.induced_volume from AdjacentNine
open private neighborhood_antichain from BicliqueIsolates
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Count leaves against the incident slots of vertices of degree at least three.
-- The six edges give just four degree units above the no-isolate baseline.
private theorem leaf_slots (F : Finset V) (q s : V) (qf : q∈F) (sf : s∈F)
    (fc : F.card=8) (total : (∑ i∈F,(mask G F i).card)=12)
    (pos : ∀ i∈F,0<(mask G F i).card) (leaf : mask G F q={s})
    (slots : ∀ i∈F,∀ j∈F,G.Adj i j →
      4≤(mask G F i).card+(mask G F j).card+(if i=q ∨ j=q then 1 else 0)) :
    (mask G F s).card=3 ∧ ∃ z∈F,z≠q ∧ mask G F z={s} := by
  classical
  let J := mask G F
  let H := F.filter (fun i => 3≤(J i).card)
  let L := F.filter (fun i => (J i).card=1)
  let M := (F\H)\L
  have hf : H⊆F := filter_subset ..
  have lf : L⊆F := filter_subset ..
  have high (i) (im : i∈H) : 3≤(J i).card := (mem_filter.mp im).2
  have low (i) (im : i∈L) : (J i).card=1 := (mem_filter.mp im).2
  have ql : q∈L := mem_filter.mpr ⟨qf,by change (mask G F q).card=1; rw [leaf,card_singleton]⟩
  have dh : Disjoint L H := disjoint_left.mpr fun i il ih => by have := high i ih; have := low i il; omega
  have ls : L⊆F\H := fun i im => mem_sdiff.mpr ⟨lf im,disjoint_left.mp dh im⟩
  have rest (i) (im : i∈M) : (J i).card=2 := by
    obtain ⟨k,nl⟩ := mem_sdiff.mp im
    obtain ⟨f,nh⟩ := mem_sdiff.mp k
    have d : 0<(J i).card := pos i f
    have a : ¬3≤(J i).card := fun h => nh (mem_filter.mpr ⟨f,h⟩)
    have b : (J i).card≠1 := fun h => nl (mem_filter.mpr ⟨f,h⟩)
    omega
  have parts : M.card+L.card+H.card=8 := by
    have a := card_sdiff_add_card_eq_card ls
    have b := card_sdiff_add_card_eq_card hf
    change M.card+_= _ at a
    omega
  have tot : (∑ i∈H,(J i).card)+2*M.card+L.card=12 := by
    have a := sum_sdiff ls (f:=fun i => (J i).card)
    have b := sum_sdiff hf (f:=fun i => (J i).card)
    change (∑ i∈M,(J i).card)+_= _ at a
    change (∑ i∈F,(J i).card)=12 at total
    rw [sum_congr rfl rest,sum_congr rfl low,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at a
    omega
  have minH := sum_le_sum (s:=H) high
  rw [sum_const,Nat.nsmul_eq_mul] at minH
  have qs := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show s∈mask G F q from leaf.symm ▸ mem_singleton_self _)).1
  have qd := low q ql
  have ds : 2≤(J s).card := by
    have k := slots q qf s sf qs
    change 4≤(J q).card+(J s).card+_ at k
    simp only [true_or,ite_true,eq_self] at k
    omega
  have covered : L.erase q⊆H.biUnion J := by
    intro i im
    obtain ⟨iq,il⟩ := mem_erase.mp im
    obtain ⟨j,jm⟩ := card_pos.mp (show 0<(J i).card by rw [low i il]; decide)
    have jf := (mem_inter.mp jm).2
    have ij := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    have jq : j≠q := by
      intro eq
      have hit : i∈mask G F q := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (eq ▸ ij.symm),lf il⟩
      have ie := mem_singleton.mp (leaf ▸ hit)
      have k := low i il; rw [ie] at k; omega
    have k := slots i (lf il) j jf ij
    change 4≤(J i).card+(J j).card+_ at k
    simp only [iq,jq,false_or,ite_false,add_zero,low i il] at k
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jf,by omega⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij.symm,lf il⟩⟩
  have room := (card_le_card covered).trans (card_biUnion_le ..)
  rw [card_erase_of_mem ql] at room
  have two : H.card=2 := by omega
  have m0 : M.card=0 := by omega
  have three (i) (im : i∈H) : (J i).card=3 := by
    have a := sum_le_sum (s:=H.erase i) (fun j jm => high j (mem_erase.mp jm).2)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem im,two] at a
    have b := sum_erase_add (s:=H) (fun j => (J j).card) im
    have c := high i im
    omega
  have split (i) (im : i∈F) : i∈L ∨ i∈H := by
    by_contra! no
    exact (notMem_empty i) (card_eq_zero.mp m0 ▸ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨im,no.2⟩,no.1⟩ : i∈M))
  have sh := (split s sf).resolve_left fun sl => by have := low s sl; omega
  have deg := three s sh
  refine ⟨deg,?_⟩
  have z : ∃ z∈J s,z≠q ∧ z∈L := by
    by_contra! no
    have sub : J s⊆insert q (H.erase s) := by
      intro i im
      by_cases iq : i=q
      · exact mem_insert.mpr (Or.inl iq)
      have ih := (split i (mem_inter.mp im).2).resolve_left (no i im iq)
      have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
      exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,ih⟩)
    have k := (card_le_card sub).trans (card_insert_le ..)
    rw [card_erase_of_mem sh,two,deg] at k
    omega
  obtain ⟨z,zm,zq,zl⟩ := z
  have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
  exact ⟨z,lf zl,zq,(eq_of_subset_of_card_le (singleton_subset_iff.mpr (show s∈J z from
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,sf⟩)) (by rw [card_singleton,low z zl])).symm⟩

/-- If the marked seven is a leaf in the residual graph, two full residual
isolates have the same entire open neighborhood. -/
theorem adjacent_sevens_six_leaf_twin_isolates_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 →
    ∀ s,G.neighborFinset q∩F={s} →
    ∃ a∈F,∃ b∈F,a≠b ∧ G.degree a=8 ∧ G.degree b=8 ∧
      G.neighborFinset a∩F=∅ ∧ G.neighborFinset b∩F=∅ ∧ G.neighborFinset a=G.neighborFinset b := by
  classical
  intro F size q qf dq s leaf
  let J := mask G F
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let W := mask G C
  obtain ⟨_,⟨q',_,_,high⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have eq : q=q' := by by_contra ne; have := high q qf ne; omega
  subst q'
  have sm : s∈J q := by change s∈G.neighborFinset q∩F; rw [leaf]; exact mem_singleton_self _
  have qs := (G.mem_neighborFinset _ _).mp (mem_inter.mp sm).1
  have sf := (mem_inter.mp sm).2
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(J i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [size] at vol
  have iso : ∃ a∈F,J a=∅ := by
    by_contra! no
    have pos (i) (im : i∈F) : 0<(J i).card := card_pos.mpr (no i im)
    have slots (i) (im : i∈F) (j) (jm : j∈F) (e : G.Adj i j) :
        4≤(J i).card+(J j).card+(if i=q ∨ j=q then 1 else 0) := by
      have k := frame.2.2.2.2 i im j jm e
      change 4≤(J i).card+(8-G.degree i)+((J j).card+(8-G.degree j)) at k
      by_cases iq : i=q
      · have jq : j≠q := fun eq => e.ne (iq.trans eq.symm)
        rw [iq,dq,high j jm jq] at k
        simp only [iq,true_or,ite_true,eq_self]; omega
      by_cases jq : j=q
      · rw [jq,dq,high i im iq] at k
        simp only [jq,or_true,ite_true,eq_self]; omega
      simp only [iq,jq,false_or,ite_false,add_zero]
      rw [high i im iq,high j jm jq] at k; omega
    obtain ⟨ds,z,zf,zq,jz⟩ := leaf_slots G F q s qf sf frame.1 vol pos leaf slots
    have zdeg := high z zf zq
    have sdeg := high s sf qs.ne.symm
    have cc : C.card=12 := frame.2.1
    have sw := frame.2.2.2.1 s sf
    have zw := frame.2.2.2.1 z zf
    change (W s).card+((mask G F s).card+(8-G.degree s))=8 at sw
    change (W z).card+((mask G F z).card+(8-G.degree z))=8 at zw
    rw [ds,sdeg] at sw
    rw [jz,card_singleton,zdeg] at zw
    have zs := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show s∈mask G F z from jz.symm ▸ mem_singleton_self _)).1
    have inside (i) (e : G.Adj s i) : W i⊆C\W s := fun x xm => mem_sdiff.mpr
      ⟨(mem_inter.mp xm).2,fun t => disjoint_left.mp (mask_disjoint G sat.prop C e) t xm⟩
    have full : W z=C\W s := eq_of_subset_of_card_le (inside z zs.symm) (by
      rw [card_sdiff_of_subset (show W s⊆C from inter_subset_right),cc]; omega)
    have wsub : W q⊆W z := full.symm ▸ inside q qs.symm
    have partQ := frame.2.2.1 q qf
    have partZ := frame.2.2.1 z zf
    change W q∪(G.neighborFinset q∩F)=G.neighborFinset q at partQ
    change W z∪mask G F z=G.neighborFinset z at partZ
    rw [leaf] at partQ; rw [jz] at partZ
    have incl : G.neighborFinset q⊆G.neighborFinset z := partQ ▸ partZ ▸ union_subset_union wsub Subset.rfl
    have same := congrArg Finset.card (neighborhood_antichain G sat incl)
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dq,zdeg] at same
    contradiction
  obtain ⟨a,af,ia⟩ := iso
  have aq : a≠q := fun eq => (notMem_empty s) (ia ▸ (eq.symm ▸ sm))
  have da := high a af aq
  obtain ⟨b,bf,ba,twin⟩|⟨i,im,j,jm,ij,qi,qj,_⟩ :=
    adjacent_sevens_six_isolate_exchange_86 G sat order mass cap uv du dv bad size q qf dq a af da ia
  · have db := congrArg Finset.card twin
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da] at db
    exact ⟨a,af,b,bf,ba.symm,da,db,ia,(congrArg (fun S => S∩F) twin).trans ia,twin.symm⟩
  · have unique (i) (im : i∈F) (qi : G.Adj q i) : i=s :=
      mem_singleton.mp (leaf ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qi,im⟩)
    exact False.elim (ij ((unique i im qi).trans (unique j jm qj).symm))

#print axioms adjacent_sevens_six_leaf_twin_isolates_86

open private side_volume from BicliqueRoot

-- On five vertices, a bipartite graph with five edges misses exactly one
-- entry of the two-by-three rectangle. Keep the missing endpoints explicit.
private theorem five_edge_rectangle (F K : Finset V) (kf : K⊆F) (kc : K.card=5)
    (edges : (G.induce (K:Set V)).edgeFinset.card=5) (bip : (G.induce (F:Set V)).IsBipartite) :
    ∃ X Y : Finset V,X∪Y=K ∧ Disjoint X Y ∧ X.card=2 ∧ Y.card=3 ∧
      Independent G X ∧ Independent G Y ∧ ∃ x∈X,∃ y∈Y,∀ i∈X,∀ j∈Y,(¬G.Adj i j ↔ i=x ∧ j=y) := by
  classical
  obtain ⟨color⟩ := bip
  let label (i : V) : Fin 2 := if h : i∈F then color ⟨i,h⟩ else 0
  let A := K.filter (fun i => label i=0)
  let B := K\A
  have ak : A⊆K := filter_subset ..
  have bk : B⊆K := sdiff_subset
  have join : A∪B=K := union_sdiff_of_subset ak
  have sep : Disjoint A B := sdiff_disjoint.symm
  have diff (i) (im : i∈K) (j) (jm : j∈K) (e : G.Adj i j) : label i≠label j := by
    simpa only [label,dif_pos (kf im),dif_pos (kf jm)] using
      color.valid (show (G.induce (F:Set V)).Adj ⟨i,kf im⟩ ⟨j,kf jm⟩ from e)
  have ia : Independent G A := fun i im j jm e => diff i (ak im) j (ak jm) e
    ((mem_filter.mp im).2.trans (mem_filter.mp jm).2.symm)
  have bval (i) (ib : i∈B) : label i=1 := by
    have neq : label i≠0 := fun z => (mem_sdiff.mp ib).2 (mem_filter.mpr ⟨bk ib,z⟩)
    omega
  have ib : Independent G B := fun i im j jm e => diff i (bk im) j (bk jm) e ((bval i im).trans (bval j jm).symm)
  have count (X Y : Finset V) (both : X∪Y=K) (apart : Disjoint X Y) (ix : Independent G X) (iy : Independent G Y) :
      ((X ×ˢ Y).filter fun p => G.Adj p.1 p.2).card=5 := by
    have side := side_volume G ((union_comm Y X).trans both) apart.symm iy ix edges
    have row (i) : (Y.filter (G.Adj i))=mask G Y i := by ext j; simp [mask,and_comm]
    calc
      _ = ∑ p∈X ×ˢ Y,if G.Adj p.1 p.2 then (1:ℕ) else 0 := (sum_boole ..).symm
      _ = ∑ i∈X,∑ j∈Y,if G.Adj i j then (1:ℕ) else 0 := sum_product ..
      _ = ∑ i∈X,(mask G Y i).card := by simp [sum_boole,row]
      _ = 5 := side
  have cards := card_union_of_disjoint sep
  rw [join,kc] at cards
  have cap := card_le_card (filter_subset (fun p : V×V => G.Adj p.1 p.2) (A ×ˢ B))
  rw [count A B join sep ia ib,card_product] at cap
  have small : (A.card=2 ∧ B.card=3) ∨ (A.card=3 ∧ B.card=2) := by
    have table : ∀ a b : Fin 6,a.val+b.val=5 → 5≤a.val*b.val → (a.val=2 ∧ b.val=3) ∨ (a.val=3 ∧ b.val=2) := by decide
    exact table ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ cards.symm cap
  have fill (X Y : Finset V) (both : X∪Y=K) (apart : Disjoint X Y) (ix : Independent G X) (iy : Independent G Y)
      (xc : X.card=2) (yc : Y.card=3) : ∃ x∈X,∃ y∈Y,∀ i∈X,∀ j∈Y,(¬G.Adj i j ↔ i=x ∧ j=y) := by
    let E := (X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)
    have sz : E.card=5 := count X Y both apart ix iy
    have one : ((X ×ˢ Y)\E).card=1 := by rw [card_sdiff_of_subset (filter_subset ..),card_product,xc,yc,sz]
    obtain ⟨⟨x,y⟩,hole⟩ := card_eq_one.mp one
    obtain ⟨prod,_⟩ := mem_sdiff.mp (show (x,y)∈(X ×ˢ Y)\E from hole.symm ▸ mem_singleton_self _)
    obtain ⟨xm,ym⟩ := mem_product.mp prod
    refine ⟨x,xm,y,ym,fun i im j jm => ?_⟩
    have inprod : (i,j)∈X ×ˢ Y := mem_product.mpr ⟨im,jm⟩
    have key : (i,j)∈(X ×ˢ Y)\E ↔ ¬G.Adj i j := by simp [E,inprod]
    rw [←key,hole,mem_singleton,Prod.mk.injEq]
  rcases small with h|h
  · exact ⟨A,B,join,sep,h.1,h.2,ia,ib,fill A B join sep ia ib h.1 h.2⟩
  · have rev := (union_comm B A).trans join
    exact ⟨B,A,rev,sep.symm,h.2,h.1,ib,ia,fill B A rev sep.symm ib ia h.2 h.1⟩

/-- The marked-leaf branch has two residual isolates with equal full
neighborhoods. Removing them and the leaf leaves a two-by-three complete
bipartite graph with exactly one edge missing. -/
theorem adjacent_sevens_six_marked_leaf_shape_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 →
    ∀ s,G.neighborFinset q∩F={s} →
    ∃ a∈F,∃ b∈F,a≠b ∧ a≠q ∧ b≠q ∧ G.degree a=8 ∧ G.degree b=8 ∧
      G.neighborFinset a∩F=∅ ∧ G.neighborFinset b∩F=∅ ∧ G.neighborFinset a=G.neighborFinset b ∧
      ∃ X Y : Finset V,X∪Y=F\{q,a,b} ∧ s∈X∪Y ∧ Disjoint X Y ∧ X.card=2 ∧ Y.card=3 ∧
        (∀ i∈X,∀ j∈X,¬G.Adj i j) ∧ (∀ i∈Y,∀ j∈Y,¬G.Adj i j) ∧
        ∃ x∈X,∃ y∈Y,∀ i∈X,∀ j∈Y,(¬G.Adj i j ↔ i=x ∧ j=y) := by
  classical
  intro F size q qf dq s leaf
  obtain ⟨a,af,b,bf,ab,da,db,ia,ib,twin⟩ := adjacent_sevens_six_leaf_twin_isolates_86 G sat order mass cap uv du dv bad size q qf dq s leaf
  have aq : a≠q := fun e => by rw [e,dq] at da; contradiction
  have bq : b≠q := fun e => by rw [e,dq] at db; contradiction
  let Z : Finset V := {q,a,b}
  let K := F\Z
  have zf : Z⊆F := insert_subset qf (insert_subset af (singleton_subset_iff.mpr bf))
  have zc : Z.card=3 := by change ({q,a,b}:Finset V).card=3; rw [card_insert_of_notMem (by simp [Ne.symm aq,Ne.symm bq]),card_pair ab]
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have kc : K.card=5 := by change (F\Z).card=5; rw [card_sdiff_of_subset zf,fc,zc]
  have sm : s∈G.neighborFinset q∩F := leaf.symm ▸ mem_singleton_self _
  have qs := (G.mem_neighborFinset _ _).mp (mem_inter.mp sm).1
  have away (z) (iz : G.neighborFinset z∩F=∅) (i) (im : i∈F) : ¬G.Adj z i := fun e =>
    (notMem_empty i) (iz ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,im⟩ : i∈G.neighborFinset z∩F))
  have sk : s∈K := mem_sdiff.mpr ⟨(mem_inter.mp sm).2,fun m => (mem_insert.mp m).elim qs.ne.symm
    (fun m => (mem_insert.mp m).elim (fun e => away a ia q qf (e ▸ qs.symm)) (fun e => away b ib q qf (mem_singleton.mp e ▸ qs.symm)))⟩
  have iz : Independent G Z := by
    intro i im j jm e
    rcases mem_insert.mp im with h|h
    · rcases mem_insert.mp jm with g|g
      · exact e.ne (h.trans g.symm)
      · rcases mem_insert.mp g with g|g
        · exact away a ia i (zf im) (g ▸ e.symm)
        · exact away b ib i (zf im) (mem_singleton.mp g ▸ e.symm)
    · rcases mem_insert.mp h with h|h
      · exact away a ia j (zf jm) (h ▸ e)
      · exact away b ib j (zf jm) (mem_singleton.mp h ▸ e)
  have peel := volume_peel G K Z (show Disjoint K Z from sdiff_disjoint)
  have join : K∪Z=F := sdiff_union_of_subset zf
  rw [join,independent_zero G _ iz] at peel
  have total : (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  have sumZ : (∑ i∈Z,(mask G F i).card)=1 := by
    change (∑ i∈({q,a,b}:Finset V),(G.neighborFinset i∩F).card)=1
    rw [sum_insert (by simp [Ne.symm aq,Ne.symm bq]),sum_pair ab,leaf,ia,ib,card_singleton,card_empty]
    decide
  rw [total,size,sumZ] at peel
  have vK : (∑ i∈K,(mask G K i).card)=2*(G.induce (K:Set V)).edgeFinset.card := FiveHighParts.induced_volume G K
  have five : (G.induce (K:Set V)).edgeFinset.card=5 := by omega
  have bip := adjacent_sevens_eight_edges_bipartite_86 G sat.prop order mass cap uv du dv (size.trans_le (by decide))
  obtain ⟨X,Y,both,sep,xc,yc,ix,iy,hole⟩ := five_edge_rectangle G F K sdiff_subset kc five bip
  exact ⟨a,af,b,bf,ab,aq,bq,da,db,ia,ib,twin,X,Y,both,both.symm ▸ sk,sep,xc,yc,ix,iy,hole⟩

#print axioms adjacent_sevens_six_marked_leaf_shape_86

/-- When the residual seven has at most one residual neighbor, a square-free
residual graph or the absence of twin residual isolates suffices for the cut. -/
theorem adjacent_sevens_six_leaf_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → (J q).card≤1 →
    ((∀ i∈F,∀ j∈F,i≠j → (J i∩J j).card≤1) ∨
      (∀ a∈F,∀ b∈F,a≠b → J a=∅ → J b=∅ → G.neighborFinset a≠G.neighborFinset b)) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F J size q qf dq small cond
  by_contra bad
  have pos : 0<(J q).card := by
    by_contra! z
    exact bad (adjacent_sevens_six_isolated_seven_cut_86 G sat order mass cap uv du dv size q qf dq (card_eq_zero.mp (by omega : (J q).card=0)))
  obtain ⟨s,leaf⟩ := card_eq_one.mp (show (J q).card=1 by omega)
  obtain ⟨a,af,b,bf,ab,_,_,_,_,ia,ib,twin,X,Y,both,_,_,xc,yc,_,_,x,xm,y,ym,missing⟩ :=
    adjacent_sevens_six_marked_leaf_shape_86 G sat order mass cap uv du dv bad size q qf dq s leaf
  rcases cond with free|no
  · have xf : X⊆F := fun i im => (mem_sdiff.mp (both ▸ mem_union_left Y im)).1
    have yf : Y⊆F := fun i im => (mem_sdiff.mp (both ▸ mem_union_right X im)).1
    obtain ⟨t,tm,tx⟩ := Finset.exists_mem_ne (s:=X) (by omega) x
    have inside : Y.erase y⊆J x∩J t := by
      intro i im
      obtain ⟨iy,iy'⟩ := mem_erase.mp im
      have meet (w) (wm : w∈X) : i∈J w := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (by
        by_contra no
        exact iy ((missing w wm i iy').mp no).2),yf iy'⟩
      exact mem_inter.mpr ⟨meet x xm,meet t tm⟩
    have bound := (card_le_card inside).trans (free x (xf xm) t (xf tm) tx.symm)
    rw [card_erase_of_mem ym,yc] at bound
    omega
  · exact no a af b bf ab ia ib twin

#print axioms adjacent_sevens_six_leaf_cut_86

end Erdos23AdjacentNine
