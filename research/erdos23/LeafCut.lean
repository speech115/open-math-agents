import MarkedLeaf

/-! Coloring all four ways to attach the marked leaf to the five-edge core. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint Independent residual_edge_frame neighbor_independent independent_zero from AdjacentNine
open private price_isolates six_root_price root_counts from SixDoubleStar
open private side_volume from BicliqueRoot
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- The support consists of two independent parts X and Y, with one extra
-- leaf q at s. Color q opposite s and restore the two isolates independently.
private theorem price_leaf {u v : V} (uv : G.Adj u v) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ A B : Finset V,A∪B=C → Disjoint A B → Independent G A → Independent G B →
    ∀ q s a b : V, q∈F → a∈F → b∈F → a≠b → a≠q → b≠q →
    mask G F q={s} → mask G F a=∅ → mask G F b=∅ →
    ∀ X Y : Finset V,X∪Y=F\{q,a,b} → Disjoint X Y → s∈X∪Y →
    Independent G X → Independent G Y →
    ∃ c : V → Bool,lossOn G univ c =
      2*((∑ i∈Y,(mask G A i).card)+(∑ i∈X,(mask G B i).card)+
        (if s∈X then (mask G A q).card else (mask G B q).card)+
        min (mask G A a).card (mask G B a).card+min (mask G A b).card (mask G B b).card+
        min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)) := by
  classical
  intro F C A B join sep ia ib q s a b qf af bf ab aq bq leaf za zb X Y both apart sm ix iy
  have core (i) (im : i∈X∪Y) := mem_sdiff.mp (both ▸ im)
  have xf : X⊆F := fun _ im => (core _ (mem_union_left Y im)).1
  have yf : Y⊆F := fun _ im => (core _ (mem_union_right X im)).1
  have qx : q∉X := fun h => (core _ (mem_union_left Y h)).2 (mem_insert_self ..)
  have qy : q∉Y := fun h => (core _ (mem_union_right X h)).2 (mem_insert_self ..)
  have rem : F\insert q (X∪Y)={a,b} := by
    ext i
    rw [both]
    simp only [mem_sdiff,mem_insert,mem_singleton]
    by_cases e : i=a
    · subst i; simp [af,aq]
    by_cases e' : i=b
    · subst i; simp [bf,bq]
    grind
  have empty (i) (im : i∈({a,b}:Finset V)) (j) (jm : j∈F) : ¬G.Adj i j := by
    have z : mask G F i=∅ := (mem_insert.mp im).elim (fun e => e ▸ za) (fun m => mem_singleton.mp m ▸ zb)
    exact fun e => (notMem_empty j) (z ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,jm⟩ : j∈mask G F i))
  have grow (S : Finset V) (sub : S⊆F) (ind : Independent G S) (outside : s∉S) : Independent G (insert q S) := by
    have no (i) (im : i∈S) (e : G.Adj q i) : False := by
      have hit : i∈mask G F q := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,sub im⟩
      rw [leaf] at hit
      exact outside (mem_singleton.mp hit ▸ im)
    intro i im j jm ij
    rcases mem_insert.mp im with e|t <;> rcases mem_insert.mp jm with f|r
    · exact ij.ne (e.trans f.symm)
    · exact no j r (e ▸ ij)
    · exact no i t (f ▸ ij.symm)
    · exact ind i t j r ij
  by_cases sx : s∈X
  · have eq : insert q Y∪X=insert q (X∪Y) := by rw [insert_union,union_comm Y X]
    obtain ⟨c,k⟩ := price_isolates G uv A B (insert q Y) X join sep (union_subset (insert_subset qf yf) xf)
      (disjoint_insert_left.mpr ⟨qx,apart.symm⟩) (grow Y yf iy (disjoint_left.mp apart sx)) ix (by rw [eq,rem]; exact empty)
    rw [eq,rem,sum_pair ab,sum_insert qy,independent_zero G _ ia,independent_zero G _ ib] at k
    exact ⟨c,by rw [if_pos sx]; omega⟩
  · have eq : Y∪insert q X=insert q (X∪Y) := by rw [union_comm,insert_union]
    obtain ⟨c,k⟩ := price_isolates G uv A B Y (insert q X) join sep (union_subset yf (insert_subset qf xf))
      (disjoint_insert_right.mpr ⟨qy,apart.symm⟩) iy (grow X xf ix sx) (by rw [eq,rem]; exact empty)
    rw [eq,rem,sum_pair ab,sum_insert qx,independent_zero G _ ia,independent_zero G _ ib] at k
    exact ⟨c,by rw [if_neg sx]; omega⟩

-- Complete the two partially specified sides, naming e so the leaf never
-- attaches there. This leaves the four possible attachment vertices x,p,y,d.
omit [Fintype V] in
private theorem name_parts (X Y : Finset V) {x y s : V} (xm : x∈X) (ym : y∈Y)
    (xc : X.card=2) (yc : Y.card=3) (sm : s∈X∪Y) :
    ∃ p∈X,∃ d∈Y,∃ e∈Y,x≠p ∧ y≠d ∧ y≠e ∧ d≠e ∧ e≠s ∧
      X={x,p} ∧ Y={y,d,e} ∧ (s=x ∨ s=p ∨ s=y ∨ s=d) := by
  classical
  obtain ⟨p,pm,px⟩ := exists_mem_ne (s:=X) (by omega) x
  have c : (Y.erase y).card=2 := by rw [card_erase_of_mem ym,yc]
  obtain ⟨e,em,es⟩ := exists_mem_ne (s:=Y.erase y) (by omega) s
  obtain ⟨d,dm,de⟩ := exists_mem_ne (s:=Y.erase y) (by omega) e
  have dex := mem_erase.mp dm
  have eex := mem_erase.mp em
  have xx : X={x,p} := (eq_of_subset_of_card_le (insert_subset xm (singleton_subset_iff.mpr pm)) (by rw [card_pair px.symm,xc])).symm
  have yy : Y={y,d,e} := (eq_of_subset_of_card_le (insert_subset ym (insert_subset dex.2 (singleton_subset_iff.mpr eex.2)))
    (by rw [card_insert_of_notMem (by simp [dex.1.symm,eex.1.symm]),card_pair de,yc])).symm
  refine ⟨p,pm,d,dex.2,e,eex.2,px.symm,dex.1.symm,eex.1.symm,de,es,xx,yy,?_⟩
  rw [xx,yy] at sm
  simp only [mem_union,mem_insert,mem_singleton] at sm
  grind

/-- With six residual edges, a degree-seven vertex having at most one
residual neighbor guarantees the seventeen-edge cut in the entire graph. -/
theorem adjacent_sevens_six_one_neighbor_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → (G.neighborFinset q∩F).card≤1 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size q qf dq lim
  by_contra bad
  let J := mask G F
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let W := mask G C
  have non : J q≠∅ := fun empty => bad (adjacent_sevens_six_isolated_seven_cut_86 G sat order mass cap uv du dv size q qf dq empty)
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr non)
  change (J q).card≤1 at lim
  obtain ⟨s,leaf⟩ := card_eq_one.mp (show (J q).card=1 by omega)
  obtain ⟨a,af,b,bf,ab,aq,bq,da,_,za,zb,_,X,Y,both,sm,apart,xc,yc,ix,iy,x,xm,y,ym,missing⟩ :=
    adjacent_sevens_six_marked_leaf_shape_86 G sat order mass cap uv du dv bad size q qf dq s leaf
  obtain ⟨p,pm,d,dm,e,em,xp,yd,ye,de,es,xx,yy,cases⟩ := name_parts X Y xm ym xc yc sm
  obtain ⟨edges,⟨q',_,_,reg⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have qq : q=q' := by by_contra ne; have := reg q qf ne; omega
  subst q'
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have cc : C.card=12 := frame.2.1
  change (G.induce (C:Set V)).edgeFinset.card=16 at edges
  have core (i) (im : i∈X∪Y) := mem_sdiff.mp (both ▸ im)
  have xf (i) (im : i∈X) : i∈F := (core i (mem_union_left Y im)).1
  have yf (i) (im : i∈Y) : i∈F := (core i (mem_union_right X im)).1
  have opposite (i) (im : i∈X) (j) (jm : j∈Y) : i≠j := fun eq => disjoint_left.mp apart (eq ▸ im) jm
  have adj (i) (im : i∈X) (j) (jm : j∈Y) (ok : ¬(i=x ∧ j=y)) : G.Adj i j := by
    by_contra no
    exact ok ((missing i im j jm).mp no)
  have py := adj p pm y ym (fun h => xp h.1.symm)
  have pd := adj p pm d dm (fun h => xp h.1.symm)
  have pe := adj p pm e em (fun h => xp h.1.symm)
  have xd := adj x xm d dm (fun h => yd h.2.symm)
  have xe := adj x xm e em (fun h => ye h.2.symm)
  have xy := (missing x xm y ym).mpr ⟨rfl,rfl⟩
  have sq : G.Adj s q := ((G.mem_neighborFinset _ _).mp (mem_inter.mp (show s∈J q from leaf.symm ▸ mem_singleton_self _)).1).symm
  have widths (i) (im : i∈X∪Y) (O : Finset V) (cover : ∀ j∈X∪Y,G.Adj i j → j∈O) :
      8≤(W i).card+O.card+(if i=s then 1 else 0) := by
    have m := core i im
    have h := frame.2.2.2.1 i m.1
    have iq : i≠q := fun eq => m.2 (mem_insert.mpr (Or.inl eq))
    change (W i).card+((J i).card+(8-G.degree i))=8 at h
    rw [reg i m.1 iq] at h
    have classify (j) (jm : j∈J i) : j∈O ∨ (j=q ∧ i=s) := by
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
      by_cases jt : j∈X∪Y
      · exact Or.inl (cover j jt edge)
      have exc : j∈({q,a,b}:Finset V) := by
        by_contra outside
        exact jt (both.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp jm).2,outside⟩)
      have flip : i∈J j := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,m.1⟩
      rcases mem_insert.mp exc with eq|bm
      · exact Or.inr ⟨eq,mem_singleton.mp (leaf ▸ (eq ▸ flip))⟩
      · rcases mem_insert.mp bm with eq|bm
        · exact False.elim ((notMem_empty i) (za ▸ (eq ▸ flip : i∈G.neighborFinset a∩F)))
        · exact False.elim ((notMem_empty i) (zb ▸ (mem_singleton.mp bm ▸ flip : i∈G.neighborFinset b∩F)))
    by_cases is' : i=s
    · have sub : J i⊆insert q O := fun j jm => (classify j jm).elim mem_insert_of_mem (fun t => mem_insert.mpr (Or.inl t.1))
      have bound := (card_le_card sub).trans (card_insert_le ..)
      rw [if_pos is']; omega
    · have sub : J i⊆O := fun j jm => (classify j jm).resolve_right fun t => is' t.2
      have bound := card_le_card sub
      rw [if_neg is']; omega
  have left (i) (im : i∈X) (j) (jm : j∈X∪Y) (ij : G.Adj i j) := (mem_union.mp jm).resolve_left (fun m => ix i im j m ij)
  have right (i) (im : i∈Y) (j) (jm : j∈X∪Y) (ij : G.Adj i j) := (mem_union.mp jm).resolve_right (fun m => iy i im j m ij)
  have wx := widths x (mem_union_left Y xm) (Y.erase y) (fun j jm edge => mem_erase.mpr ⟨fun eq => xy (eq ▸ edge),left x xm j jm edge⟩)
  have wp := widths p (mem_union_left Y pm) Y (left p pm)
  have wy := widths y (mem_union_right X ym) (X.erase x) (fun j jm edge => mem_erase.mpr ⟨fun eq => xy (eq ▸ edge.symm),right y ym j jm edge⟩)
  have wd := widths d (mem_union_right X dm) X (right d dm)
  have we := widths e (mem_union_right X em) X (right e em)
  rw [card_erase_of_mem ym,yc] at wx
  rw [yc] at wp
  rw [card_erase_of_mem xm,xc] at wy
  rw [xc] at wd
  rw [xc,if_neg es] at we
  have wq := frame.2.2.2.1 q qf
  change (W q).card+((J q).card+(8-G.degree q))=8 at wq
  rw [leaf,card_singleton,dq] at wq
  -- Use the tight core edge x-e when the leaf attaches at p or y.
  -- In the other two placements the core edge p-y is tight.
  let bal : Prop := s=p ∨ s=y
  let r := if bal then x else p
  let t := if bal then e else y
  let A := W r
  let B := W t
  have rt : G.Adj r t := by by_cases h : bal <;> simp [r,t,h,xe,py]
  have dis : Disjoint A B := mask_disjoint G sat.prop C rt
  have inc : A∪B⊆C := union_subset inter_subset_right inter_subset_right
  have n := card_le_card inc
  rw [card_union_of_disjoint dis,cc] at n
  have sizes : A.card=(if bal then 6 else 5) ∧ B.card=(if bal then 6 else 7) := by
    by_cases h : bal
    · have xs : x≠s := fun eq => h.elim (fun sp => xp (eq.trans sp)) (fun sy => opposite x xm y ym (eq.trans sy))
      rw [if_neg xs] at wx
      simpa only [A,B,r,t,if_pos h] using (show (W x).card=6 ∧ (W e).card=6 by
        simp only [A,B,r,t,if_pos h] at n; omega)
    · have ps : p≠s := fun eq => h (Or.inl eq.symm)
      have ys : y≠s := fun eq => h (Or.inr eq.symm)
      rw [if_neg ps] at wp
      rw [if_neg ys] at wy
      simpa only [A,B,r,t,if_neg h] using (show (W p).card=5 ∧ (W y).card=7 by
        simp only [A,B,r,t,if_neg h] at n; omega)
  have join : A∪B=C := eq_of_subset_of_card_le inc (by
    rw [cc,card_union_of_disjoint dis,sizes.1,sizes.2]; split <;> decide)
  have iw (i) : Independent G (W i) := fun j jm l lm => neighbor_independent G sat.prop i j l (mem_inter.mp jm).1 (mem_inter.mp lm).1
  let f (i : V) := (mask G A i).card
  let g (i : V) := (mask G B i).card
  have split (i) : f i+g i=(W i).card := by
    have k := mask_add G i A B dis; rw [join] at k; exact k.symm
  have avoid (S : Finset V) {i j : V} (ij : G.Adj i j) :
      (mask G S i).card+(mask G S j).card≤S.card := by
    rw [←card_union_of_disjoint (mask_disjoint G sat.prop S ij)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have endpoints : f r=A.card ∧ g t=B.card := by
    have fix (w) : mask G (W w) w=W w := by ext j; simp [W,mask]
    exact ⟨congrArg Finset.card (fix r),congrArg Finset.card (fix t)⟩
  let fee (i : V) := min (f i) (g i)
  let price := min (f u+g v) (f v+g u)
  have four (i) : fee i≤4 := by
    have k := split i
    have small := (card_le_card (show W i⊆G.neighborFinset i from inter_subset_left)).trans_eq (G.card_neighborFinset_eq_degree i)
    have bound := cap i
    dsimp [fee]; omega
  have roots := root_counts G sat.prop uv du dv A B join dis
  change f u+f v=A.card ∧ f u+g u=6 ∧ f v+g v=6 at roots
  have six : price≤6 := by dsimp [price]; omega
  have balanced (h : bal) : price≤4 := by
    have cross := side_volume G join dis (iw r) (iw t) edges
    have k := frame.2.2.2.1 a af
    change (W a).card+((G.neighborFinset a∩F).card+(8-G.degree a))=8 at k
    rw [za,da,card_empty] at k
    exact six_root_price G sat.prop uv du dv A B join dis (by simpa [h] using sizes.1)
      (by simpa [h] using sizes.2) (by omega) a (by rw [join]; change (W a).card=8; omega)
  obtain ⟨c,k⟩ := price_leaf G uv A B join dis (iw r) (iw t) q s a b qf af bf ab aq bq leaf za zb X Y both apart sm ix iy
  change lossOn G univ c=2*((∑ i∈Y,f i)+(∑ i∈X,g i)+(if s∈X then f q else g q)+fee a+fee b+price) at k
  have sumX : (∑ i∈X,g i)=g x+g p := by rw [xx,sum_pair xp]
  have sumY : (∑ i∈Y,f i)=f y+(f d+f e) := by rw [yy,sum_insert (by simp [yd,ye]),sum_pair de]
  rw [sumX,sumY] at k
  have widthX := split x
  have widthP := split p
  have widthY := split y
  have widthD := split d
  have widthE := split e
  have widthQ := split q
  have room {i j} (ij : G.Adj i j) : f i+f j≤A.card ∧ g i+g j≤B.card := ⟨avoid A ij,avoid B ij⟩
  have kxd := room xd
  have kxe := room xe
  have kpd := room pd
  have kpe := room pe
  have kpy := room py
  have ksq := room sq
  have feeA := four a
  have feeB := four b
  apply bad
  refine ⟨c,?_⟩
  rcases cases with sp|sp|sp|sp
  · have h : ¬bal := fun o => o.elim (fun z => xp (sp.symm.trans z)) (fun z => opposite x xm y ym (sp.symm.trans z))
    have noD : d≠s := fun eq => opposite x xm d dm (sp.symm.trans eq.symm)
    rw [if_pos (show s∈X from sp.symm ▸ xm)] at k
    rw [if_neg noD] at wd
    simp only [r,t,if_neg h] at endpoints
    rw [sp] at ksq
    rw [if_pos sp.symm] at wx
    simp only [if_neg h] at sizes
    omega
  · have h : bal := Or.inl sp
    have cheap := balanced h
    have noY : y≠s := fun eq => opposite p pm y ym (sp.symm.trans eq.symm)
    rw [if_neg noY] at wy
    rw [if_pos sp.symm] at wp
    rw [if_pos (show s∈X from sp.symm ▸ pm)] at k
    simp only [r,t,if_pos h] at endpoints
    rw [sp] at ksq
    simp only [if_pos h] at sizes
    omega
  · have h : bal := Or.inr sp
    have noP : p≠s := fun eq => opposite p pm y ym (eq.trans sp)
    rw [if_neg noP] at wp
    rw [if_pos sp.symm] at wy
    rw [if_neg (show s∉X from sp.symm ▸ (disjoint_right.mp apart ym))] at k
    simp only [r,t,if_pos h] at endpoints
    rw [sp] at ksq
    simp only [if_pos h] at sizes
    omega
  · have h : ¬bal := fun o => o.elim (fun z => opposite p pm d dm (z.symm.trans sp)) (fun z => yd (z.symm.trans sp))
    have noX : x≠s := fun eq => opposite x xm d dm (eq.trans sp)
    rw [if_neg noX] at wx
    rw [if_pos sp.symm] at wd
    rw [if_neg (show s∉X from sp.symm ▸ (disjoint_right.mp apart dm))] at k
    simp only [r,t,if_neg h] at endpoints
    rw [sp] at ksq
    simp only [if_neg h] at sizes
    omega

#print axioms adjacent_sevens_six_one_neighbor_cut_86

open private remove_vertex_volume from SixHub
open private FiveHighParts.induced_volume from AdjacentNine

/-- Deleting the unique residual seven leaves two, three or four edges on
seven vertices. Its residual neighbors all have ambient degree eight. -/
theorem adjacent_sevens_six_delete_marked_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∃ q∈F,G.degree q=7 ∧ (∀ i∈F,i≠q → G.degree i=8) ∧
      let k := (G.neighborFinset q∩F).card
      let e := (G.induce (F.erase q:Set V)).edgeFinset.card
      (F.erase q).card=7 ∧ ((k=2 ∧ e=4) ∨ (k=3 ∧ e=3) ∨ (k=4 ∧ e=2)) := by
  classical
  intro F size
  obtain ⟨_,⟨q,qf,dq,reg⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have lo : 2≤(G.neighborFinset q∩F).card := by
    by_contra! low
    exact bad (adjacent_sevens_six_one_neighbor_cut_86 G sat order mass cap uv du dv size q qf dq (show (G.neighborFinset q∩F).card≤1 by omega))
  have hi : (G.neighborFinset q∩F).card≤4 := by
    by_contra! high
    exact bad (adjacent_sevens_six_five_neighbors_cut_86 G sat order mass cap uv du dv size q qf (show 5≤(G.neighborFinset q∩F).card by omega))
  have peel := remove_vertex_volume G F qf
  have vol (S : Finset V) : (∑ i∈S,(mask G S i).card)=2*(G.induce (S:Set V)).edgeFinset.card :=
    FiveHighParts.induced_volume G S
  rw [vol,vol,size] at peel
  change 2*6=2*(G.induce (F.erase q:Set V)).edgeFinset.card+2*(G.neighborFinset q∩F).card at peel
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  exact ⟨q,qf,dq,reg,by rw [card_erase_of_mem qf,fc],by omega⟩

#print axioms adjacent_sevens_six_delete_marked_86

end Erdos23AdjacentNine
