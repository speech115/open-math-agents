import MarkedBiclique

/-! Exchanging two degree-seven vertices at a residual isolate and
at the adjacent center of a double star. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask residual_edge_frame residual_clean_twin neighbor_independent from AdjacentNine
open private root_sides from BicliqueRoot
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The eight neighbors of a full residual isolate without a twin force
an exchange between the unique residual and central degree-seven vertices. -/
theorem adjacent_sevens_six_unique_isolate_exchange_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∀ q∈F,G.degree q=7 → ∀ a∈F,G.degree a=8 → G.neighborFinset a∩F=∅ →
    (∀ b∈F,G.neighborFinset b=G.neighborFinset a → b=a) →
    ∃ w∈C,G.degree w=7 ∧ (∀ i∈C,i≠w → G.degree i=8) ∧ G.Adj q w ∧
      G.neighborFinset q∩G.neighborFinset a={w} ∧
      2≤(univ.filter fun i => G.neighborFinset i=insert q ((G.neighborFinset a).erase w)).card := by
  classical
  intro F C size q qf dq a af da iso uniqueF
  let N (x : V) := G.neighborFinset x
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
  have unique (i) (e : N i=N a) : i=a := by
    have im := locate i (e ▸ outside u (mem_insert_self ..)) (e ▸ outside v (mem_insert_of_mem (mem_singleton_self _)))
    exact uniqueF i im e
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
  exact ⟨w,wc,dw,cen,wz.symm,common,many⟩

#print axioms adjacent_sevens_six_unique_isolate_exchange_86

/-- A full isolate without a residual twin, and a neighbor of the
marked seven with a private residual leaf, suffice for the cut. -/
theorem adjacent_sevens_six_private_leaf_exchange_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 →
    ∀ z∈F,G.degree z=8 → J z=∅ → (∀ i∈F,G.neighborFinset i=G.neighborFinset z → i=z) →
    ∀ t∈F,G.Adj q t → ∀ h∈F,h≠q → J h={t} →
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  intro F J size q qf dq z zf dz jz alone t tf qt h hf hq leaf
  by_contra bad
  let N := G.neighborFinset
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  obtain ⟨_,⟨r,_,_,reg⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have eq : q=r := by by_contra ne; have := reg q qf ne; omega
  subst r
  have dt := reg t tf qt.ne.symm
  obtain ⟨w,_,_,cen,qw,_,_⟩ := adjacent_sevens_six_unique_isolate_exchange_86 G sat order mass cap uv du dv bad size q qf dq z zf dz jz alone
  -- No neighbor of t other than q is deficient: the other seven w is
  -- adjacent to q and triangle-freeness keeps it outside N(t).
  have clean (i) (im : i∈(G.neighborFinset t).erase q) : G.degree i=8 := by
    obtain ⟨iq,it⟩ := mem_erase.mp im
    have split := (residual_edge_frame G sat.prop order cap uv du dv).2.2.1 t tf
    change mask G C t∪J t=G.neighborFinset t at split
    rcases mem_union.mp (split.symm ▸ it) with m|m
    · exact cen i (mem_inter.mp m).2 (fun e => neighbor_independent G sat.prop q t w
        ((G.mem_neighborFinset _ _).mpr qt) ((G.mem_neighborFinset _ _).mpr qw) (e ▸ (G.mem_neighborFinset _ _).mp it))
    · exact reg i (mem_inter.mp m).2 iq
  have th : G.Adj t h := ((G.mem_neighborFinset _ _).mp
    (mem_inter.mp (show t∈J h from leaf.symm ▸ mem_singleton_self _)).1).symm
  have pin (i) (im : i∈F) (ih : G.Adj i h) : i=t := mem_singleton.mp
    (leaf ▸ (show i∈J h from mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ih.symm,im⟩))
  have noRoot (x) (xf : x∈F) (r : V) (br : r=u ∨ r=v) : r∉N x := by
    intro m
    have k := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm
    exact mem_compl.mp xf (br.elim (fun e => mem_union_left _ (e ▸ k)) (fun e => mem_union_right _ (e ▸ k)))
  have locate (x) (avoid : ∀ r : V,r=u ∨ r=v → r∉N x) : x∈F := by
    apply mem_compl.mpr
    intro m
    rcases mem_union.mp m with a|a
    · exact avoid u (Or.inl rfl) ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp a).symm)
    · exact avoid v (Or.inr rfl) ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp a).symm)
  have uniq (i) (e : N i=N t) : i=t := pin i (locate i fun r br => e.symm ▸ noRoot t tf r br)
    ((G.mem_neighborFinset _ _).mp (show h∈N i from e.symm ▸ (show h∈N t from (G.mem_neighborFinset _ _).mpr th)))
  obtain ⟨r,qr,_,_,many⟩ := exchange_obstruction_86 G sat order mass cap dt
    ((G.mem_neighborFinset _ _).mpr qt.symm) clean uniq bad
  let T := insert r ((N t).erase q)
  let E := univ.filter fun i => N i=T
  change 2≤E.card at many
  have copies : E⊆{t} := by
    intro i im
    have eq : N i=T := (mem_filter.mp im).2
    have inside := locate i fun root br m => by
      rcases mem_insert.mp (eq ▸ m : root∈T) with a|a
      · exact noRoot q qf root br (a.symm ▸ (show r∈N q from (G.mem_neighborFinset _ _).mpr qr))
      · exact noRoot t tf root br (mem_erase.mp a).2
    have hi : h∈N i := eq.symm ▸ (mem_insert_of_mem (b:=r) (mem_erase.mpr ⟨hq,(G.mem_neighborFinset _ _).mpr th⟩) : h∈T)
    exact mem_singleton.mpr (pin i inside ((G.mem_neighborFinset _ _).mp hi))
  have small := card_le_card copies
  rw [card_singleton] at small
  omega

#print axioms adjacent_sevens_six_private_leaf_exchange_cut_86

/-- Three residual neighbors of the marked seven always suffice for the
seventeen-edge bound, including the adjacent double star. -/
theorem adjacent_sevens_six_three_marked_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → (G.neighborFinset q∩F).card=3 →
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  intro F size q qf dq three
  by_contra bad
  let J := mask G F
  obtain ⟨t,tm,_,cover,qt,four,one,_⟩ := adjacent_sevens_six_three_double_star_86 G sat order mass cap uv du dv bad size q qf dq three
  obtain ⟨_,tf⟩ := mem_erase.mp tm
  change (F\(J q∪J t)).card=1 at one
  change (J t).card=4 at four
  obtain ⟨z,lone⟩ := card_eq_one.mp one
  have zm : z∈F\(J q∪J t) := lone.symm ▸ mem_singleton_self _
  obtain ⟨zf,out⟩ := mem_sdiff.mp zm
  have hit {x y : V} (e : G.Adj x y) (ym : y∈F) : y∈J x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ym⟩
  have edge {x y : V} (m : y∈J x) : G.Adj x y := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  have zq : z≠q := fun e => out (mem_union_right _ (e ▸ hit qt.symm qf))
  have zt : z≠t := fun e => out (mem_union_left _ (e ▸ hit qt tf))
  have jz : J z=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y m
    rcases ((cover z zf y (mem_inter.mp m).2 (edge m)).resolve_left zq).resolve_left zt with e|e
    · exact out (mem_union_left _ (hit (e ▸ (edge m).symm) zf))
    · exact out (mem_union_right _ (hit (e ▸ (edge m).symm) zf))
  have alone (i) (im : i∈F) (eq : G.neighborFinset i=G.neighborFinset z) : i=z := by
    have ji : J i=∅ := (congrArg (fun S : Finset V => S∩F) eq).trans jz
    have avoid (x) (xf : x∈F) (m : i∈J x) := (notMem_empty x) (ji ▸ hit (edge m).symm xf)
    have off : i∈F\(J q∪J t) := mem_sdiff.mpr ⟨im,fun m => (mem_union.mp m).elim (avoid q qf) (avoid t tf)⟩
    exact mem_singleton.mp (lone ▸ off)
  obtain ⟨_,⟨r,_,_,reg⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have eq : q=r := by by_contra ne; have := reg q qf ne; omega
  subst r
  obtain ⟨h,hm,hq⟩ := exists_mem_ne (s:=J t) (by omega) q
  have th := edge hm
  have hf := (mem_inter.mp hm).2
  have leaf : J h={t} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (hit th.symm tf))
    intro i m
    rcases ((cover h hf i (mem_inter.mp m).2 (edge m)).resolve_left hq).resolve_left th.ne.symm with e|e
    · exact False.elim (neighbor_independent G sat.prop t h q ((G.mem_neighborFinset _ _).mpr th)
        ((G.mem_neighborFinset _ _).mpr qt.symm) (e ▸ edge m))
    · exact mem_singleton.mpr e
  exact bad (adjacent_sevens_six_private_leaf_exchange_cut_86 G sat order mass cap uv du dv size q qf dq
    z zf (reg z zf zq) jz alone t tf qt h hf hq leaf)

#print axioms adjacent_sevens_six_three_marked_cut_86

/-- The degree-seven vertex in a remaining six-edge residual obstruction
has two residual neighbors and its removal leaves four edges on seven vertices. -/
theorem adjacent_sevens_six_marked_pair_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∃ q∈F,G.degree q=7 ∧ (∀ i∈F,i≠q → G.degree i=8) ∧
      (G.neighborFinset q∩F).card=2 ∧ (F.erase q).card=7 ∧
      (G.induce (F.erase q:Set V)).edgeFinset.card=4 := by
  classical
  intro F size
  obtain ⟨q,qf,dq,reg,seven,choice⟩ := adjacent_sevens_six_two_or_three_marked_86 G sat order mass cap uv du dv bad size
  rcases choice with pair|three
  · exact ⟨q,qf,dq,reg,pair.1,seven,pair.2⟩
  · exact False.elim (bad (adjacent_sevens_six_three_marked_cut_86 G sat order mass cap uv du dv size q qf dq three.1))

#print axioms adjacent_sevens_six_marked_pair_86
end Erdos23AdjacentNine
