import SixStars
import Mathlib.Data.Multiset.Sort

/-! The three isolated vertices in the residual K₂,₃ case. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask Independent neighbor_independent residual_edge_frame residual_clean_twin mask_disjoint from AdjacentNine
open private central_edge_count from FiveResidual
open private central_row from FiveCenters
open private two_exceptions from SixCover
open private three_same from SixStars
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem neighborhood_antichain (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {x y : V} (incl : G.neighborFinset x⊆G.neighborFinset y) :
    G.neighborFinset x=G.neighborFinset y := by
  classical
  apply Subset.antisymm incl
  intro z zy
  by_contra xz
  have yz := (G.mem_neighborFinset _ _).mp zy
  have ne : x≠z := by
    intro e; subst z
    exact G.loopless.irrefl y ((G.mem_neighborFinset _ _).mp (incl ((G.mem_neighborFinset _ _).mpr yz.symm)))
  have no : ¬G.Adj x z := fun h => xz ((G.mem_neighborFinset _ _).mpr h)
  obtain ⟨K,ix,iz,cx,cz⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
  have one : K.card=1 := by have k := cx.2; rw [card_insert_of_notMem ix] at k; omega
  obtain ⟨w,rfl⟩ := card_eq_one.mp one
  have xw : G.Adj x w := cx.1 (by simp) (by simp) (by simpa using ix)
  have zw : G.Adj z w := cz.1 (by simp) (by simp) (by simpa using iz)
  exact neighbor_independent G sat.prop y z w zy (incl ((G.mem_neighborFinset _ _).mpr xw)) zw

/-- All residual isolates of ambient degree at least seven have precisely
the same neighbors as any full residual isolate, so their degree is eight. -/
theorem adjacent_sevens_six_aligned_isolates_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ a∈F,G.neighborFinset a∩F=∅ → G.degree a=8 →
    ∀ z∈F,G.neighborFinset z∩F=∅ → 7≤G.degree z → G.neighborFinset z=G.neighborFinset a := by
  classical
  intro F size df a af iso da z zf isz dz
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let N (j : V) := G.neighborFinset j
  have sub (q) (qf : q∈F) (iq : N q∩F=∅) : N q⊆C := by
    have eq := (residual_edge_frame G sat.prop order cap uv du dv).2.2.1 q qf
    change mask G C q∪(N q∩F)=N q at eq
    rw [iq,union_empty] at eq
    exact eq ▸ (inter_subset_right : mask G C q⊆C)
  have ac : (N a).card=8 := (G.card_neighborFinset_eq_degree _).trans da
  apply neighborhood_antichain G sat
  intro x xm
  obtain ⟨P,pSub,pc⟩ := exists_subset_card_eq (s:=(N z).erase x) (n:=6) (by
    rw [card_erase_of_mem xm,G.card_neighborFinset_eq_degree]; omega)
  have px : x∉P := fun m => (mem_erase.mp (pSub m)).1 rfl
  have inc : insert x P⊆N z := insert_subset xm (pSub.trans (erase_subset ..))
  have seven : (insert x P).card=7 := by rw [card_insert_of_notMem px,pc]
  have align := adjacent_sevens_six_central_alignment_86 G sat order mass cap uv du dv bad size df
    (N a) (sub a af iso) (insert x P) (inc.trans (sub z zf isz)) ac seven
    (fun i im j jm => neighbor_independent G sat.prop a i j im jm)
    (fun i im j jm => neighbor_independent G sat.prop z i j (inc im) (inc jm))
  exact align (mem_insert_self x P)

#print axioms adjacent_sevens_six_aligned_isolates_86

private theorem biclique_row {F A B : Finset V} (asub : A⊆F) (bsub : B⊆F) (dis : Disjoint A B)
    (shape : ∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈A ∧ j∈B) ∨ (j∈A ∧ i∈B)) :
    (∀ i∈A,mask G F i=B) ∧ (∀ i∈B,mask G F i=A) ∧
    (∀ i∈F\(A∪B),mask G F i=∅) := by
  classical
  have row (i) (im : i∈F) (j) (jm : j∈F) : j∈mask G F i ↔ (i∈A ∧ j∈B) ∨ (j∈A ∧ i∈B) := by
    simp only [mask,mem_inter,G.mem_neighborFinset,jm,and_true,shape i im j jm]
  refine ⟨?_,?_,?_⟩
  · intro i ia; ext j
    by_cases jf : j∈F
    · rw [row i (asub ia) j jf]; simp [ia,Finset.disjoint_left.mp dis ia]
    · exact iff_of_false (fun m => jf (mem_inter.mp m).2) (fun m => jf (bsub m))
  · intro i ib; ext j
    by_cases jf : j∈F
    · rw [row i (bsub ib) j jf]; simp [ib,Finset.disjoint_left.mp dis.symm ib]
    · exact iff_of_false (fun m => jf (mem_inter.mp m).2) (fun m => jf (asub m))
  · intro i im; apply eq_empty_iff_forall_notMem.mpr
    intro j jm
    have no := (mem_sdiff.mp im).2
    exact ((row i (mem_sdiff.mp im).1 j (mem_inter.mp jm).2).mp jm).elim
      (fun m => no (mem_union_left _ m.1)) (fun m => no (mem_union_right _ m.2))

-- An independent central eight-set leaves at least one vertex of each
-- root side outside it. Consequently its members have central degree ≤3.
private theorem eight_row_limit (C U B T : Finset V) (split : U∪B=C) (ts : T⊆C)
    (iu : Independent G U) (ib : Independent G B) (it : Independent G T)
    (cc : C.card=12) (uc : U.card=6) (bc : B.card=6) (tc : T.card=8)
    (pos : ∀ x∈C,0<(mask G C x).card) :
    ∀ x∈T,(mask G C x).card≤3 := by
  classical
  have missing (X Y : Finset V) (join : X∪Y=C) (xc : X.card=6) (iy : Independent G Y) :
      ∃ w∈X,w∉T := by
    by_contra! all
    obtain ⟨y,yt,yx⟩ := not_subset.mp (show ¬T⊆X from fun sub => by have := card_le_card sub; omega)
    have yy := (mem_union.mp (join.symm ▸ ts yt)).resolve_left yx
    obtain ⟨z,zm⟩ := card_pos.mp (pos y (ts yt))
    have yz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
    exact (mem_union.mp (join.symm ▸ (mem_inter.mp zm).2)).elim (fun zx => it y yt z (all z zx) yz) (fun zy => iy y yy z zy yz)
  have bound (X Y : Finset V) (join : X∪Y=C) (xc : X.card=6) (ix : Independent G X) (iy : Independent G Y)
      (x) (xt : x∈T) (xx : x∈X) : (mask G C x).card≤3 := by
    obtain ⟨w,wx,wt⟩ := missing X Y join xc iy
    have wc : w∈C := join ▸ mem_union_left _ wx
    have incl : mask G C x⊆(C\T).erase w := by
      intro y ym
      have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
      exact mem_erase.mpr ⟨fun e => ix x xx w wx (e ▸ xy),mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun yt => it x xt y yt xy⟩⟩
    have h := card_le_card incl
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨wc,wt⟩),card_sdiff_of_subset ts,cc,tc] at h; exact h
  intro x xt
  exact (mem_union.mp (split.symm ▸ ts xt)).elim (bound U B split uc iu ib x xt)
    (bound B U ((union_comm B U).trans split) bc ib iu x xt)

-- The central vertices all see a nonisolated residual vertex, even
-- before a possible degree-six residual isolate has been excluded.
private theorem support_covers (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ A⊆F,∀ B⊆F,Disjoint A B → A.card=2 → B.card=3 → (F\(A∪B)).card=3 →
    (∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈A ∧ j∈B) ∨ (j∈A ∧ i∈B)) →
    ∀ x∈C,∃ q∈A∪B,G.Adj x q := by
  classical
  intro F C size df A asub B bsub dis ac bc ic shape
  let I := F\(A∪B)
  let J := mask G F
  let N (j : V) := G.neighborFinset j
  let W := mask G C
  let L := F.filter fun i => G.degree i<8
  have lim := (two_exceptions G F df).1
  change L.card≤2 at lim
  have ri := (biclique_row G asub bsub dis shape).2.2
  obtain ⟨a,ai,da⟩ : ∃ a∈I,G.degree a=8 := by
    by_contra! no
    have k := card_le_card (show I⊆L from fun i im => mem_filter.mpr ⟨(mem_sdiff.mp im).1,lt_of_le_of_ne (cap _) (no i im)⟩)
    change I.card=3 at ic
    omega
  let T := N a
  have fast (j) (ji : j∈I) (dj : 7≤G.degree j) : N j=T :=
    adjacent_sevens_six_aligned_isolates_86 G sat order mass cap uv du dv bad size df a (mem_sdiff.mp ai).1 (ri a ai) da j (mem_sdiff.mp ji).1 (ri j ji) dj
  have low (j) (ji : j∈I) (notFull : G.degree j≠8) : G.degree j≤6 := by
    by_contra! h
    have e := congrArg Finset.card (fast j ji h)
    change (G.neighborFinset j).card=(G.neighborFinset a).card at e
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da] at e
    exact notFull e
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have tc : T.card=8 := (G.card_neighborFinset_eq_degree a).trans da
  have ts : T⊆C := by
    have z := frame.2.2.1 a (mem_sdiff.mp ai).1
    rw [ri a ai,union_empty] at z
    change mask G C a=T at z
    exact z ▸ (inter_subset_right : mask G C a⊆C)
  have fc : F.card=8 := frame.1
  have cc : C.card=12 := frame.2.1
  have rows : ∀ x∈C,(W x).card+(J x).card=7 := (central_edge_count G sat.prop order mass cap uv du dv bad df).2.2.1
  have pos (x) (xc : x∈C) : 0<(W x).card := by
    have r := rows x xc
    by_cases hit : ∃ b∈B,b∈J x
    · obtain ⟨b,bm,xb⟩ := hit
      have sub : J x⊆F\A := fun z zm => mem_sdiff.mpr ⟨(mem_inter.mp zm).2,fun az =>
        neighbor_independent G sat.prop x z b (mem_inter.mp zm).1 (mem_inter.mp xb).1
          ((shape z (asub az) b (bsub bm)).mpr (Or.inl ⟨az,bm⟩))⟩
      have k := card_le_card sub; rw [card_sdiff_of_subset asub,fc,ac] at k; omega
    · have sub : J x⊆F\B := fun z zm => mem_sdiff.mpr ⟨(mem_inter.mp zm).2,fun bz => hit ⟨z,bz,zm⟩⟩
      have k := card_le_card sub; rw [card_sdiff_of_subset bsub,fc,bc] at k; omega
  let U := (N u).erase v
  let D := (N v).erase u
  have split : U∪D=C := by
    ext x
    by_cases xu : x=u
    · subst x; simp [U,D,C,N]
    by_cases xv : x=v
    · subst x; simp [U,D,C,N]
    simp [U,D,C,N,xu,xv]
  have uc : U.card=6 := by change ((N u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have dc : D.card=6 := by change ((N v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  have ind (z r : V) : Independent G ((N z).erase r) := fun x xm y ym => neighbor_independent G sat.prop z x y (mem_erase.mp xm).2 (mem_erase.mp ym).2
  have atT := eight_row_limit G C U D T split ts (ind u v) (ind v u)
    (fun x xm y ym => neighbor_independent G sat.prop a x y xm ym) cc uc dc tc pos
  intro x xc
  by_contra! no
  have sub : J x⊆I := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun m => no j m ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
  have small := card_le_card sub
  change I.card=3 at ic
  have lo := adjacent_sevens_central_pair_86 G sat order mass cap uv du dv bad df x xc
  change 2≤(J x).card at lo
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<(J x).card by omega)
  obtain ⟨z,zm,zy⟩ := Finset.exists_mem_ne (s:=J x) (by omega) y
  obtain ⟨j,jm,dj⟩ : ∃ j∈J x,G.degree j=8 := by
    by_contra! none
    have l (i) (im : i∈J x) : i∈L := mem_filter.mpr ⟨(mem_inter.mp im).2,lt_of_le_of_ne (cap _) (none i im)⟩
    have k := ((two_exceptions G F df).2 z (l z zm) y (l y ym) zy).1
    have b := low z (sub zm) (none z zm); omega
  have jx := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm
  have xt : x∈T := fast j (sub jm) (by omega) ▸ jx
  have r := rows x xc
  have k : (W x).card≤3 := atT x xt
  omega

omit [Fintype V] in
private theorem uniform_small_class (S : Finset V) (f : V → Finset V) (two : S.card=2 ∨ S.card=3)
    (tw : ∀ x∈S,∃ y∈S,y≠x ∧ f y=f x) :
    ∀ x∈S,∀ y∈S,f x=f y := by
  classical
  rcases two with two|three
  · intro x xm y ym
    by_cases eq : x=y
    · exact eq ▸ rfl
    obtain ⟨z,zm,zx,e⟩ := tw x xm
    have k : ({x,y}:Finset V)=S := eq_of_subset_of_card_le (insert_subset xm (singleton_subset_iff.mpr ym)) (by rw [card_pair eq,two])
    exact (mem_singleton.mp ((mem_insert.mp (k.symm ▸ zm)).resolve_left zx)) ▸ e.symm
  · exact three_same S f three tw

/-- In the residual biclique configuration all three isolates have ambient
degree eight and the same open neighborhood. Their degree deficit is zero. -/
theorem adjacent_sevens_six_full_isolates_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ A⊆F,∀ B⊆F,Disjoint A B → A.card=2 → B.card=3 → (F\(A∪B)).card=3 →
    (∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈A ∧ j∈B) ∨ (j∈A ∧ i∈B)) →
    ∀ a∈F\(A∪B),G.degree a=8 ∧ ∀ b∈F\(A∪B),G.neighborFinset b=G.neighborFinset a := by
  classical
  intro F size df A asub B bsub dis ac bc ic shape
  let I := F\(A∪B)
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let J := mask G F
  let W := mask G C
  let N (j : V) := G.neighborFinset j
  let L := F.filter fun i => G.degree i<8
  have lim := (two_exceptions G F df).1
  change L.card≤2 at lim
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have ⟨rowA,rowB,iso⟩ := biclique_row G asub bsub dis shape
  obtain ⟨q,qi,dq⟩ : ∃ q∈I,G.degree q=8 := by
    by_contra! no
    have k := card_le_card (show I⊆L from fun i im => mem_filter.mpr ⟨(mem_sdiff.mp im).1,lt_of_le_of_ne (cap _) (no i im)⟩)
    change I.card=3 at ic; omega
  have align (a) (ai : a∈I) (da : 7≤G.degree a) : N a=N q :=
    adjacent_sevens_six_aligned_isolates_86 G sat order mass cap uv du dv bad size df q (mem_sdiff.mp qi).1 (iso q qi) dq a (mem_sdiff.mp ai).1 (iso a ai) da
  have full (a) (ai : a∈I) : G.degree a=8 := by
    by_contra na
    have low : G.degree a≤6 := by
      by_contra! high
      have e := congrArg Finset.card (align a ai high)
      change (G.neighborFinset a).card=(G.neighborFinset q).card at e
      rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dq] at e; exact na e
    have al : a∈L := mem_filter.mpr ⟨(mem_sdiff.mp ai).1,by omega⟩
    have all (i) (im : i∈A∪B) : G.degree i=8 := by
      by_contra h
      have il : i∈L := mem_filter.mpr ⟨(union_subset asub bsub) im,lt_of_le_of_ne (cap _) h⟩
      have ne : a≠i := fun eq => (mem_sdiff.mp ai).2 (eq ▸ im)
      have k := ((two_exceptions G F df).2 a al i il ne).1
      omega
    have regular (x) (xc : x∈C) : G.degree x=8 := by
      have r := (central_edge_count G sat.prop order mass cap uv du dv bad df).2.2.1 x xc
      have k := central_row G sat.prop uv x xc
      omega
    have twin (S R : Finset V) (sSub : S⊆F) (rSub : R⊆F) (sFull : ∀ z∈S,G.degree z=8)
        (rFull : ∀ z∈R,G.degree z=8) (pos : 0<R.card) (n : S.card=2 ∨ S.card=3)
        (row : ∀ z∈S,J z=R) (rev : ∀ z∈R,J z=S) : ∀ x∈S,∀ y∈S,N x=N y := by
      apply uniform_small_class S N n
      intro x xm
      have clean (z) (zm : z∈N x) : G.degree z=8 := by
        change z∈G.neighborFinset x at zm
        obtain cm|fm := mem_union.mp (frame.2.2.1 x (sSub xm) ▸ zm)
        · exact regular z (mem_inter.mp cm).2
        · exact rFull z (row x xm ▸ fm)
      obtain ⟨y,yf,yx,e⟩ := residual_clean_twin G sat.prop order mass cap (u:=u) (v:=v) bad x (sSub xm) (sFull x xm) clean
      obtain ⟨b,bm⟩ := card_pos.mp pos
      have j : b∈J x := (row x xm).symm ▸ bm
      change N y=N x at e
      have byn : b∈N y := e.symm ▸ (mem_inter.mp j).1
      have yj : y∈J b := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp byn).symm,yf⟩
      exact ⟨y,rev b bm ▸ yj,yx,e⟩
    have fa := fun x (xm : x∈A) => all x (mem_union_left B xm)
    have fb := fun x (xm : x∈B) => all x (mem_union_right A xm)
    have ta := twin A B asub bsub fa fb (by omega) (Or.inl ac) rowA rowB
    have tb := twin B A bsub asub fb fa (by omega) (Or.inr bc) rowB rowA
    obtain ⟨s,sm⟩ := card_pos.mp (show 0<A.card by omega)
    obtain ⟨t,tm⟩ := card_pos.mp (show 0<B.card by omega)
    have cover := support_covers G sat order mass cap uv du dv bad size df A asub B bsub dis ac bc ic shape
    have sub : C⊆W s∪W t := by
      intro z zc
      obtain ⟨j,jm,zj⟩ := cover z zc
      have zj' : z∈N j := (G.mem_neighborFinset _ _).mpr zj.symm
      exact (mem_union.mp jm).elim (fun m => mem_union_left _ (mem_inter.mpr ⟨(show z∈N s from ta j m s sm ▸ zj'),zc⟩))
        (fun m => mem_union_right _ (mem_inter.mpr ⟨(show z∈N t from tb j m t tm ▸ zj'),zc⟩))
    have ds := frame.2.2.2.1 s (asub sm)
    have dt := frame.2.2.2.1 t (bsub tm)
    change (W s).card+( (J s).card+(8-G.degree s))=8 at ds
    change (W t).card+( (J t).card+(8-G.degree t))=8 at dt
    change ∀ i∈A,J i=B at rowA
    change ∀ i∈B,J i=A at rowB
    rw [rowA s sm,bc,fa s sm] at ds
    rw [rowB t tm,ac,fb t tm] at dt
    have cc : C.card=12 := frame.2.1
    have k := (card_le_card sub).trans (card_union_le ..); omega
  exact fun a ai => ⟨full a ai,fun b bi => (align b bi (by rw [full b bi]; decide)).trans (align a ai (by rw [full a ai]; decide)).symm⟩

#print axioms adjacent_sevens_six_full_isolates_86

-- Labels 0..4 describe a neighbor of the common triple of isolates.
-- In order the signatures are A1, A2, B1, B2, B3. Outside that
-- neighborhood the three possibilities (5..7) are A2, B2, B3.
private def inside (k : ℕ) : ℕ := if k<5 then 1 else 0
private def part (k : ℕ) : ℕ := if k=0 ∨ k=1 ∨ k=5 then 0 else 1
private def width : ℕ → ℕ
  | 0 | 2 => 1
  | 1 | 3 | 5 | 6 => 2
  | _ => 3
private def valence (k : ℕ) := 7-(3*inside k+width k)
private def eligible (k l : ℕ) : Bool :=
  !(inside k==1 && inside l==1) &&
    (part k != part l || width k+width l≤(if part k=0 then 2 else 3))

private def tuples : ℕ → ℕ → List (List ℕ)
  | 0,_ => [[]]
  | n+1,lo => ((List.range 8).filter (lo≤·)).flatMap fun k => (tuples n k).map (k::·)

private theorem tuple_mem (s : List ℕ) (lo : ℕ) (sort : s.Pairwise (·≤·))
    (bounds : ∀ k∈s,lo≤k ∧ k<8) : s∈tuples s.length lo := by
  induction s generalizing lo with
  | nil => simp [tuples]
  | cons a s ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sort
    have ha := bounds a (by simp)
    simp only [List.length_cons,tuples,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨a,⟨ha.2,ha.1⟩,s,ih a tail (fun k km => ⟨head k km,(bounds k (List.mem_cons_of_mem _ km)).2⟩),rfl⟩

private def possibleSides := (tuples 6 0).filter fun s => (s.map valence).sum==17 && s.any (fun k => part k==1)
private def room (a b : List ℕ) := a.all fun k => valence k≤(b.map (fun l => (eligible k l).toNat)).sum

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem no_two_sides (a b : List ℕ) (ha : a∈possibleSides) (hb : b∈possibleSides)
    (n : (a.map inside).sum+(b.map inside).sum=8) (ab : room a b=true) (ba : room b a=true) : False := by
  have check : possibleSides.all (fun s => possibleSides.all fun t =>
    !((s.map inside).sum+(t.map inside).sum==8 && room s t && room t s))=true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp check a ha) b hb
  simp [n,ab,ba] at h

private noncomputable def histogram (S : Finset V) (kind : V → ℕ) :=
  (S.val.map kind).sort (·≤·)

omit [Fintype V] in
private theorem hist_sum (S : Finset V) (kind : V → ℕ) (f : ℕ → ℕ) :
    ((histogram S kind).map f).sum=∑ x∈S,f (kind x) := by
  classical
  change (Multiset.ofList ((histogram S kind).map f)).sum=_
  rw [←Multiset.map_coe]
  simp only [histogram,Multiset.sort_eq,Multiset.map_map]
  rfl

omit [Fintype V] in
private theorem in_hist (S : Finset V) (kind : V → ℕ) (k : ℕ) :
    k∈histogram S kind ↔ ∃ x∈S,kind x=k := by
  simp [histogram]


private theorem profile_contradiction (C U D : Finset V) (kind : V → ℕ)
    (split : U∪D=C) (iu : Independent G U) (id' : Independent G D)
    (uc : U.card=6) (dc : D.card=6)
    (uv : (∑ x∈U,(mask G C x).card)=17) (dv : (∑ x∈D,(mask G C x).card)=17)
    (ub : ∃ x∈U,part (kind x)=1) (db : ∃ x∈D,part (kind x)=1)
    (tc : (∑ x∈U,inside (kind x))+(∑ x∈D,inside (kind x))=8)
    (bound : ∀ x∈C,kind x<8)
    (degree : ∀ x∈C,valence (kind x)=(mask G C x).card)
    (edge : ∀ x∈C,∀ y∈C,G.Adj x y → eligible (kind x) (kind y)=true) : False := by
  classical
  have possible (X : Finset V) (xs : X⊆C) (six : X.card=6) (vol : (∑ x∈X,(mask G C x).card)=17)
      (b : ∃ x∈X,part (kind x)=1) : histogram X kind∈possibleSides := by
    let h := histogram X kind
    have len : h.length=6 := by simp [h,histogram,six]
    have member := tuple_mem h 0 (Multiset.pairwise_sort ..) (fun k km => by
      obtain ⟨x,xm,rfl⟩ := (in_hist X kind k).mp km
      exact ⟨Nat.zero_le _,bound x (xs xm)⟩)
    rw [len] at member
    obtain ⟨x,xm,bx⟩ := b
    apply List.mem_filter.mpr
    refine ⟨member,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · apply beq_iff_eq.mpr
      rw [hist_sum,←vol]
      exact sum_congr rfl (fun x xm => degree x (xs xm))
    · exact List.any_eq_true.mpr ⟨kind x,(in_hist X kind _).mpr ⟨x,xm,rfl⟩,beq_iff_eq.mpr bx⟩
  have enough (X Y : Finset V) (join : X∪Y=C) (ix : Independent G X) : room (histogram X kind) (histogram Y kind)=true := by
    apply List.all_eq_true.mpr
    intro k km
    obtain ⟨x,xm,rfl⟩ := (in_hist X kind k).mp km
    have xc : x∈C := join ▸ mem_union_left Y xm
    apply decide_eq_true_iff.mpr
    rw [degree x xc,hist_sum]
    let R := mask G C x
    have rs : R⊆Y := fun z zm => (mem_union.mp (join.symm ▸ (mem_inter.mp zm).2)).resolve_left
      (fun zx => ix x xm z zx ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1))
    have eq (z) (zm : z∈R) : (eligible (kind x) (kind z)).toNat=1 := by
      rw [edge x xc z (mem_inter.mp zm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1)]; rfl
    have le := sum_le_sum_of_subset (f:=fun z => (eligible (kind x) (kind z)).toNat) rs
    rw [sum_congr rfl eq,sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at le
    exact le
  have us : U⊆C := split ▸ subset_union_left
  have ds : D⊆C := split ▸ subset_union_right
  exact no_two_sides _ _ (possible U us uc uv ub) (possible D ds dc dv db)
    (by rw [hist_sum,hist_sum]; exact tc) (enough U D split iu) (enough D U ((union_comm D U).trans split) id')

-- Membership in T, the nonempty part seen in K₂,₃ and its size determine
-- one of the eight signatures. At least two residual neighbors are needed.
private theorem choose_kind (t b n : ℕ) (ht : t=0 ∨ t=1) (hb : b=0 ∨ b=1)
    (pos : 0<n) (upper : n ≤ (if b=0 then 2 else 3)) (lower : 2≤3*t+n) :
    ∃ k<8,inside k=t ∧ part k=b ∧ width k=n := by
  refine ⟨if t=1 then (if b=0 then n-1 else n+1) else (if b=0 then 5 else n+4),?_⟩
  rcases ht with rfl|rfl <;> rcases hb with rfl|rfl <;> simp at upper
  all_goals interval_cases n <;> first | omega | decide

open private mask_add volume_peel independent_zero from AdjacentNine

set_option maxHeartbeats 1600000 in
/-- The whole six-residual-edge, deficit-two branch admits a bipartition
with at most seventeen monochromatic undirected edges. -/
theorem adjacent_sevens_six_deficit_two_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size df
  by_contra bad
  let N (x : V) := G.neighborFinset x
  let C := (N u∪N v)\{u,v}
  let W := mask G C
  let J := mask G F
  obtain ⟨A,asub,B,bsub,sep,ac,bc,ic,shape⟩ := adjacent_sevens_six_biclique_86 G sat order mass cap uv du dv bad size df
  change A⊆F at asub
  change B⊆F at bsub
  change ∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈A ∧ j∈B) ∨ (j∈A ∧ i∈B) at shape
  let K := A∪B
  let I := F\K
  have ksub : K⊆F := union_subset asub bsub
  change I.card=3 at ic
  obtain ⟨a,am⟩ := card_pos.mp (show 0<I.card by omega)
  let T := N a
  have iso := adjacent_sevens_six_full_isolates_86 G sat order mass cap uv du dv bad size df A asub B bsub sep ac bc ic shape
  have ⟨da,tw⟩ := iso a am
  change ∀ i∈I,N i=T at tw
  have tc : T.card=8 := (G.card_neighborFinset_eq_degree _).trans da
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have ts : T⊆C := by
    have e := frame.2.2.1 a (mem_sdiff.mp am).1
    rw [(biclique_row G asub bsub sep shape).2.2 a am,union_empty] at e
    change mask G C a=T at e
    exact e ▸ (inter_subset_right : mask G C a⊆C)
  let tin (x : V) : ℕ := if x∈T then 1 else 0
  let side (x : V) : ℕ := if (mask G B x).Nonempty then 1 else 0
  let S (x : V) := if side x=0 then A else B
  let widthAt (x : V) := (mask G (S x) x).card
  have sizes (x) : (mask G I x).card=3*tin x := by
    have eq (z) (zi : z∈I) : z∈N x ↔ x∈T := by
      have tr := tw z zi
      change N z=T at tr
      rw [←tr]; exact ⟨fun h => (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm,
        fun h => (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm⟩
    by_cases xt : x∈T
    · have e : mask G I x=I := inter_eq_right.mpr (fun z zm => (eq z zm).mpr xt)
      rw [e,ic]; simp [tin,xt]
    · have e : mask G I x=∅ := eq_empty_iff_forall_notMem.mpr (fun z zm => xt ((eq z (mem_inter.mp zm).2).mp (mem_inter.mp zm).1))
      rw [e]; simp [tin,xt]
  have usePart (x) : mask G K x=mask G (S x) x := by
    by_cases hit : (mask G B x).Nonempty
    · have sx : S x=B := by simp only [S,side,if_pos hit,one_ne_zero,if_false]
      rw [sx]
      apply Subset.antisymm _ (inter_subset_inter_left (subset_union_right : B⊆K))
      intro j jm
      obtain ⟨b,bm⟩ := hit
      refine mem_inter.mpr ⟨(mem_inter.mp jm).1,(mem_union.mp (mem_inter.mp jm).2).resolve_left ?_⟩
      intro ja
      exact neighbor_independent G sat.prop x j b (mem_inter.mp jm).1 (mem_inter.mp bm).1
        ((shape j (asub ja) b (bsub (mem_inter.mp bm).2)).mpr (Or.inl ⟨ja,(mem_inter.mp bm).2⟩))
    · have sx : S x=A := by simp only [S,side,if_neg hit,if_true]
      rw [sx]
      apply Subset.antisymm _ (inter_subset_inter_left (subset_union_left : A⊆K))
      intro j jm
      exact mem_inter.mpr ⟨(mem_inter.mp jm).1,(mem_union.mp (mem_inter.mp jm).2).resolve_right
        (fun jb => hit ⟨j,mem_inter.mpr ⟨(mem_inter.mp jm).1,jb⟩⟩)⟩
  have jsize (x) : (J x).card=3*tin x+widthAt x := by
    have k := mask_add G x I K (show Disjoint I K from sdiff_disjoint)
    rw [show I∪K=F from sdiff_union_of_subset ksub,sizes,usePart] at k
    exact k
  obtain ⟨_,_,rows,vol⟩ := central_edge_count G sat.prop order mass cap uv du dv bad df
  change ∀ x∈C,(W x).card+(J x).card=7 at rows
  change (∑ x∈C,(W x).card)=2*(G.induce (F:Set V)).edgeFinset.card+22 at vol
  rw [size] at vol
  have cover := support_covers G sat order mass cap uv du dv bad size df A asub B bsub sep ac bc ic shape
  have labels (x : V) : ∃ k<8,x∈C → inside k=tin x ∧ part k=side x ∧ width k=widthAt x := by
    by_cases xc : x∈C
    · have td : tin x=0 ∨ tin x=1 := by simp only [tin]; split <;> simp
      have sd : side x=0 ∨ side x=1 := by simp only [side]; split <;> simp
      obtain ⟨z,zm,xz⟩ := cover x xc
      have hit : 0<(mask G K x).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,zm⟩⟩
      rw [usePart] at hit
      have lim := card_le_card (inter_subset_right : mask G (S x) x⊆S x)
      have maxw : (S x).card=(if side x=0 then 2 else 3) := by dsimp only [S]; split <;> assumption
      rw [maxw] at lim
      have lo := adjacent_sevens_central_pair_86 G sat order mass cap uv du dv bad df x xc
      change 2≤(J x).card at lo
      rw [jsize] at lo
      obtain ⟨k,lt,vals⟩ := choose_kind (tin x) (side x) (widthAt x) td sd hit lim lo
      exact ⟨k,lt,fun _ => vals⟩
    · exact ⟨0,by decide,fun h => False.elim (xc h)⟩
  choose kind bound spec using labels
  have degree (x) (xc : x∈C) : valence (kind x)=(W x).card := by
    obtain ⟨i,_,w⟩ := spec x xc
    have k := rows x xc
    rw [jsize] at k
    unfold valence; rw [i,w]; omega
  have edge (x) (xc : x∈C) (y) (yc : y∈C) (xy : G.Adj x y) : eligible (kind x) (kind y)=true := by
    obtain ⟨ix,bx,wx⟩ := spec x xc
    obtain ⟨iy,by',wy⟩ := spec y yc
    have notBoth : ¬(tin x=1 ∧ tin y=1) := by
      intro ⟨hx,hy⟩
      exact neighbor_independent G sat.prop a x y (show x∈T by by_contra hn; simp [tin,hn] at hx) (show y∈T by by_contra hn; simp [tin,hn] at hy) xy
    have room' (same : side x=side y) : widthAt x+widthAt y ≤ (if side x=0 then 2 else 3) := by
      have ss : S x=S y := by simp only [S,same]
      have d := mask_disjoint G sat.prop (S x) xy
      have c := card_le_card (union_subset (inter_subset_right : mask G (S x) x⊆S x)
        (inter_subset_right : mask G (S x) y⊆S x))
      change (mask G (S x) x∪mask G (S x) y).card≤(S x).card at c
      rw [card_union_of_disjoint d] at c
      change (mask G (S x) x).card+(mask G (S y) y).card≤_
      rw [←ss]
      exact c.trans_eq (by change (if side x=0 then A else B).card=_; split <;> assumption)
    have excludes : ((tin x==1) && (tin y==1))=false := by
      by_cases h : tin x=1
      · have h' : tin y≠1 := fun hy => notBoth ⟨h,hy⟩
        simp [h,h']
      · simp [h]
    by_cases same : side x=side y
    · simp only [eligible,ix,iy,bx,by',wx,wy,excludes,Bool.not_false,Bool.true_and]
      simp [same,same ▸ room' same]
    · simp [eligible,ix,iy,bx,by',wx,wy,excludes,same]
  let U := (N u).erase v
  let D := (N v).erase u
  have split : U∪D=C := by
    ext x
    by_cases xu : x=u
    · subst x; simp [U,D,C,N]
    by_cases xv : x=v
    · subst x; simp [U,D,C,N]
    simp [U,D,C,N,xu,xv]
  have ud : Disjoint (N u) (N v) := by simpa [mask,N] using mask_disjoint G sat.prop univ uv
  have apart : Disjoint U D := ud.mono (erase_subset ..) (erase_subset ..)
  have uc : U.card=6 := by change ((N u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have dc : D.card=6 := by change ((N v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  have ind (z r : V) : Independent G ((N z).erase r) := fun x xm y ym =>
    neighbor_independent G sat.prop z x y (mem_erase.mp xm).2 (mem_erase.mp ym).2
  have total (X Y : Finset V) (join : X∪Y=C) (dis : Disjoint X Y) (ix : Independent G X) (iy : Independent G Y) :
      (∑ x∈Y,(W x).card)=17 := by
    have h := volume_peel G X Y dis
    rw [join,independent_zero G X ix,independent_zero G Y iy,vol] at h
    change 2*6+22+0=0+2*(∑ x∈Y,(W x).card) at h
    omega
  have bpart (X : Finset V) (xs : X⊆C) (six : X.card=6) (ix : Independent G X) : ∃ x∈X,part (kind x)=1 := by
    by_contra! none
    have no (x) (xm : x∈X) (b) (bm : b∈B) : ¬G.Adj x b := by
      intro xb
      have hit : (mask G B x).Nonempty := ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xb,bm⟩⟩
      exact none x xm ((spec x (xs xm)).2.1.trans (by simp only [side,if_pos hit]))
    have dis : Disjoint X B := Finset.disjoint_left.mpr (fun x xm bm => mem_compl.mp (bsub bm) (mem_sdiff.mp (xs xm)).1)
    have ib : Independent G B := by
      intro i im j jm ij
      exact ((shape i (bsub im) j (bsub jm)).mp ij).elim (fun h => Finset.disjoint_left.mp sep h.1 im) (fun h => Finset.disjoint_left.mp sep h.1 jm)
    apply bad (independent_nine_cut_86 G sat.prop order mass cap (X∪B) (by rw [card_union_of_disjoint dis,six,bc]) ?_)
    intro x xm y ym
    rcases mem_union.mp xm with xx|xb <;> rcases mem_union.mp ym with yx|yb
    · exact ix x xx y yx
    · exact no x xx y yb
    · exact fun e => no y yx x xb e.symm
    · exact ib x xb y yb
  have tinSum : (∑ x∈U,inside (kind x))+(∑ x∈D,inside (kind x))=8 := by
    rw [←sum_union apart,split,sum_congr rfl (fun x xc => (spec x xc).1)]
    change (∑ x∈C,if x∈T then 1 else 0)=8
    rw [←sum_filter]; simp [filter_mem_eq_inter,inter_eq_right.mpr ts,tc]
  have rev := (union_comm D U).trans split
  exact profile_contradiction G C U D kind split (ind u v) (ind v u) uc dc
    (total D U rev apart.symm (ind v u) (ind u v)) (total U D split apart (ind u v) (ind v u))
    (bpart U (split ▸ subset_union_left) uc (ind u v)) (bpart D (split ▸ subset_union_right) dc (ind v u))
    tinSum (fun x _ => bound x) degree edge

#print axioms adjacent_sevens_six_deficit_two_cut_86

/-- If six residual edges remain in an obstruction, the total residual
degree deficit is at most one. -/
theorem adjacent_sevens_six_deficit_left_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))≤1 := by
  classical
  intro F size
  have lim : (∑ x∈F,(8-G.degree x))≤2 := (adjacent_sevens_window_86 G sat.prop order mass cap uv du dv bad).2.1
  by_contra! h
  exact bad (adjacent_sevens_six_deficit_two_cut_86 G sat order mass cap uv du dv size (by change (∑ x∈F,(8-G.degree x))=2; omega))

#print axioms adjacent_sevens_six_deficit_left_86
end Erdos23AdjacentNine
