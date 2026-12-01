import Bridge

/-! The last five-edge double star at residual degree deficit two. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint neighbor_independent residual_edge_frame residual_clean_twin Independent from AdjacentNine
open private central_edge_count from FiveResidual
open private central_neighbors_both one_central_root from FiveHub
open private cover_rows swap_ends from Bridge
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At residual deficit two each central vertex sees at least two residual
vertices. A single residual neighbor would require the entire opposite
root side as central neighbors, contradicting maximality at that neighbor. -/
theorem adjacent_sevens_central_pair_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (∑ i∈F,(8-G.degree i))=2 → ∀ x∈C,2≤(G.neighborFinset x∩F).card := by
  classical
  intro F C df x xc
  let N (x : V) := G.neighborFinset x
  let U := (N u).erase v
  let B := (N v).erase u
  have core : U∪B=C := by
    ext j
    by_cases ju : j=u
    · subst j; simp [C,U,B,N]
    by_cases jv : j=v
    · subst j; simp [C,U,B,N]
    simp [C,U,B,N,ju,jv]
  have uc : U.card=6 := by change ((N u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have bc : B.card=6 := by change ((N v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  have oi (z t : V) : Independent G ((N z).erase t) := fun i im j jm =>
    neighbor_independent G sat.prop z i j (mem_erase.mp im).2 (mem_erase.mp jm).2
  have row := (central_edge_count G sat.prop order mass cap uv du dv bad df).2.2.1 x xc
  change (mask G C x).card+(mask G F x).card=7 at row
  change 2≤(mask G F x).card
  by_contra! few
  have go (P Q : Finset V) (all : P∪Q=C) (ind : Independent G P) (xp : x∈P) (six : Q.card=6)
      (hits : ∀ i∈F,∃ y∈mask G C i,y∈Q) : False := by
    have sub : mask G C x⊆Q := fun j jm => (mem_union.mp (all.symm ▸ (mem_inter.mp jm).2)).resolve_left
      (fun jp => ind x xp j jp ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))
    have bound := card_le_card sub
    have eq : mask G C x=Q := eq_of_subset_of_card_le sub (by omega)
    obtain ⟨i,im⟩ := card_pos.mp (show 0<(mask G F x).card by omega)
    obtain ⟨y,ym,yq⟩ := hits i (mem_inter.mp im).2
    have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show y∈mask G C x from eq.symm ▸ yq)).1
    exact neighbor_independent G sat.prop i x y ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1).symm) (mem_inter.mp ym).1 xy
  rcases mem_union.mp (core.symm ▸ xc) with xu|xb
  · apply go U B core (oi u v) xu bc
    intro i im; obtain ⟨_,_,y,ym,_,_,yb⟩ := central_neighbors_both G sat uv i im
    exact ⟨y,ym,yb⟩
  · apply go B U ((union_comm ..).trans core) (oi v u) xb uc
    intro i im; obtain ⟨y,ym,_,_,_,yu,_⟩ := central_neighbors_both G sat uv i im
    exact ⟨y,ym,yu⟩

-- A leaf misses just one additional central vertex outside the central
-- neighborhood of its parent.
omit [Fintype V] in
private theorem one_hole (C A P : Finset V) (ac : A.card=4) (pc : P.card=7) (cc : C.card=12)
    (asub : A⊆C) (psub : P⊆C) (sep : Disjoint A P) : ∃ a,C\P=insert a A := by
  classical
  let K := C\P
  have sub : A⊆K := fun i im => mem_sdiff.mpr ⟨asub im,fun m => disjoint_left.mp sep im m⟩
  have kc : K.card=5 := by change (C\P).card=5; rw [card_sdiff_of_subset psub,cc,pc]
  obtain ⟨a,eq⟩ := card_eq_one.mp (show (K\A).card=1 by rw [card_sdiff_of_subset sub,kc,ac])
  have whole := sdiff_union_of_subset sub
  rw [eq,singleton_union] at whole
  exact ⟨a,whole.symm⟩

-- Four leaves miss at most four central vertices away from the parents.
-- If they missed all four, their four exceptions would be distinct and
-- central. Two leaves from opposite parents would then isolate a vertex.
private theorem sees_four_leaves (ht : G.CliqueFree 3) (C A B H L M : Finset V) (hc : H.card=4)
    (lc : L.card=2) (mc : M.card=2) (ab : Disjoint A B) (off : ∀ h∈H,h∉A ∧ h∉B ∧ h∈C)
    (touch : ∀ h∈H,(mask G C h).Nonempty)
    (holesL : ∀ l∈L,∃ a,C\mask G C l=insert a A)
    (holesM : ∀ m∈M,∃ b,C\mask G C m=insert b B) :
      ∃ h∈H,L∪M⊆G.neighborFinset h ∧ (mask G C h).card≤2 := by
  classical
  obtain ⟨l0,hl⟩ := card_pos.mp (show 0<L.card by omega)
  obtain ⟨m0,hm⟩ := card_pos.mp (show 0<M.card by omega)
  let excL (l : V) := if q : l∈L then (holesL l q).choose else l
  let excM (m : V) := if q : m∈M then (holesM m q).choose else m
  have left (l) (lm : l∈L) : C\mask G C l=insert (excL l) A := by simpa [excL,lm] using (holesL l lm).choose_spec
  have right (m) (mm : m∈M) : C\mask G C m=insert (excM m) B := by simpa [excM,mm] using (holesM m mm).choose_spec
  let X := L.image excL
  let Y := M.image excM
  have sees (P : Finset V) (f a h : V) (eq : C\mask G C f=insert a P) (ch : h∈C) (np : h∉P) (ne : h≠a) : G.Adj h f := by
    by_contra no
    have miss : h∈C\mask G C f := mem_sdiff.mpr ⟨ch,fun m => no ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm⟩
    exact (mem_insert.mp (eq ▸ miss)).elim ne np
  have excluded (h : V) (l) (lm : l∈L) (m) (mm : m∈M) (hl' : G.Adj h l) (hm' : G.Adj h m) :
      mask G C h⊆insert (excL l) A ∩ insert (excM m) B := by
    rw [←left l lm,←right m mm]
    have run (f) (hf : G.Adj h f) : mask G C h⊆C\mask G C f :=
      fun x xm => mem_sdiff.mpr ⟨(mem_inter.mp xm).2,fun fm => disjoint_left.mp (mask_disjoint G ht C hf) xm fm⟩
    exact subset_inter (run l hl') (run m hm')
  have nx : X.card≤2 := (card_image_le).trans_eq lc
  have ny : Y.card≤2 := (card_image_le).trans_eq mc
  have ax : excL l0∈X := mem_image_of_mem excL hl
  have by' : excM m0∈Y := mem_image_of_mem excM hm
  obtain ⟨h,hh,out⟩ : ∃ h∈H,h∉X∪Y := by
    by_contra! all
    have sub : H⊆X∪Y := all
    have n := card_le_card sub
    have sums := card_union_add_card_inter X Y
    have eq := eq_of_subset_of_card_le sub (by omega)
    have xy : Disjoint X Y := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have ah : excL l0∈H := eq.symm ▸ mem_union_left _ ax
    have bh : excM m0∈H := eq.symm ▸ mem_union_right _ by'
    have ne : excL l0≠excM m0 := fun e => disjoint_left.mp xy (e ▸ ax) by'
    obtain ⟨w,wh,wa,wb⟩ : ∃ w∈H,w≠excL l0 ∧ w≠excM m0 := by
      by_contra! h
      have small : H⊆{excL l0,excM m0} := by
        intro w wm
        by_cases a : w=excL l0
        · exact mem_insert.mpr (Or.inl a)
        · exact mem_insert_of_mem (mem_singleton.mpr (h w wm a))
      have lim := card_le_card small; rw [hc,card_pair ne] at lim; omega
    obtain ⟨x,xm⟩ := touch w wh
    obtain ⟨p,q⟩ := mem_inter.mp (excluded w l0 hl m0 hm
      (sees A l0 _ w (left l0 hl) (off w wh).2.2 (off w wh).1 wa)
      (sees B m0 _ w (right m0 hm) (off w wh).2.2 (off w wh).2.1 wb) xm)
    rcases mem_insert.mp p with e|xa <;> rcases mem_insert.mp q with d|xb
    · exact ne (e.symm.trans d)
    · exact (off _ ah).2.1 (e ▸ xb)
    · exact (off _ bh).1 (d ▸ xa)
    · exact disjoint_left.mp ab xa xb
  have seeL (l) (lm : l∈L) : G.Adj h l := sees A l _ h (left l lm) (off h hh).2.2 (off h hh).1
    (fun e => out (mem_union_left _ (e.symm ▸ mem_image_of_mem excL lm)))
  have seeM (m) (mm : m∈M) : G.Adj h m := sees B m _ h (right m mm) (off h hh).2.2 (off h hh).2.1
    (fun e => out (mem_union_right _ (e.symm ▸ mem_image_of_mem excM mm)))
  have only : mask G C h⊆{excL l0,excM m0} := by
    intro x xm
    obtain ⟨i,j⟩ := mem_inter.mp (excluded h l0 hl m0 hm (seeL l0 hl) (seeM m0 hm) xm)
    rcases mem_insert.mp i with eq|a
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert_of_mem (mem_singleton.mpr ((mem_insert.mp j).resolve_right (fun b => disjoint_left.mp ab a b)))
  have count := card_le_card only
  have lim : ({excL l0,excM m0}:Finset V).card≤2 := by
    by_cases eq : excL l0=excM m0
    · simp [eq]
    · rw [card_pair eq]
  exact ⟨h,hh,union_subset (fun l lm => (G.mem_neighborFinset _ _).mpr (seeL l lm))
    (fun m mm => (G.mem_neighborFinset _ _).mpr (seeM m mm)),count.trans lim⟩

/-- All five-edge residual graphs at total residual deficit two admit the
seventeen-deletion cut. -/
theorem adjacent_sevens_five_deficit_two_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 → (∑ i∈F,(8-G.degree i))=2 →
      ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size df
  by_contra bad
  let N (x : V) := G.neighborFinset x
  let J (x : V) := mask G F x
  let C := (N u∪N v)\{u,v}
  let W (x : V) := mask G C x
  obtain ⟨s,sf,t,tf,st,ds,dt,js,jt,full,cov⟩ :=
    adjacent_sevens_five_deficit_two_double_star_86 G sat order mass cap uv du dv bad size df
  change (J s).card=3 at js; change (J t).card=3 at jt
  let P : Finset V := {s,t}
  let L := (J s).erase t
  let M := (J t).erase s
  let Q := L∪M
  let I := F\(P∪Q)
  have cf := residual_edge_frame G sat.prop order cap uv du dv
  have fc : F.card=8 := cf.1
  have cc : C.card=12 := cf.2.1
  have parts : ∀ x∈F,W x∪J x=N x := cf.2.2.1
  have rw' : ∀ x∈F,(W x).card+((J x).card+(8-G.degree x))=8 := cf.2.2.2.1
  have row : ∀ x∈C,(W x).card+(J x).card=7 := (central_edge_count G sat.prop order mass cap uv du dv bad df).2.2.1
  have lower : ∀ x∈C,2≤(J x).card := adjacent_sevens_central_pair_86 G sat order mass cap uv du dv bad df
  have sm : s∈J t := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st.symm,sf⟩
  have tm : t∈J s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tf⟩
  have lc : L.card=2 := by change ((J s).erase t).card=2; rw [card_erase_of_mem tm,js]
  have mc : M.card=2 := by change ((J t).erase s).card=2; rw [card_erase_of_mem sm,jt]
  have lm : Disjoint L M := (mask_disjoint G sat.prop F st).mono (erase_subset ..) (erase_subset ..)
  have qc : Q.card=4 := by change (L∪M).card=4; rw [card_union_of_disjoint lm,lc,mc]
  have pc : P.card=2 := card_pair st.ne
  have lf : L⊆F := (erase_subset ..).trans inter_subset_right
  have mf : M⊆F := (erase_subset ..).trans inter_subset_right
  have pf : P⊆F := insert_subset sf (singleton_subset_iff.mpr tf)
  have qf : Q⊆F := union_subset lf mf
  have ns (i) (im : i∈L) : i≠s := ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_erase.mp im).2).1).ne.symm
  have nt (i) (im : i∈M) : i≠t := ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_erase.mp im).2).1).ne.symm
  have pq : Disjoint P Q := disjoint_left.mpr fun i pm qm => by
    rcases mem_union.mp qm with il|im
    · exact (mem_insert.mp pm).elim (ns i il) (fun e => (mem_erase.mp il).1 (mem_singleton.mp e))
    · exact (mem_insert.mp pm).elim (mem_erase.mp im).1 (fun e => nt i im (mem_singleton.mp e))
  have ic : I.card=2 := by
    change (F\(P∪Q)).card=2
    rw [card_sdiff_of_subset (union_subset pf qf),fc,card_union_of_disjoint pq,pc,qc]
  have ip (i) (im : i∈I) : i≠s ∧ i≠t := by
    obtain ⟨_,out⟩ := mem_sdiff.mp im
    exact ⟨fun e => out (mem_union_left _ (mem_insert.mpr (Or.inl e))),fun e => out (mem_union_left _ (mem_insert_of_mem (mem_singleton.mpr e)))⟩
  have iso (i) (im : i∈I) : J i=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j jm
    have ij := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    have e := cov i (mem_sdiff.mp im).1 j (mem_inter.mp jm).2 ij
    have out := (mem_sdiff.mp im).2
    rcases (e.resolve_left (ip i im).1).resolve_left (ip i im).2 with a|a
    · subst j; exact out (mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨(ip i im).2,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij.symm,(mem_sdiff.mp im).1⟩⟩)))
    · subst j; exact out (mem_union_right _ (mem_union_right _ (mem_erase.mpr ⟨(ip i im).1,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij.symm,(mem_sdiff.mp im).1⟩⟩)))
  have inI (i) (im : i∈F) (empty : J i=∅) : i∈I := by
    apply mem_sdiff.mpr; refine ⟨im,?_⟩
    intro m
    have no (j) (jm : j∈F) (ji : G.Adj j i) : False := by
      have n : j∈J i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ji.symm,jm⟩
      rw [empty] at n; exact notMem_empty _ n
    rcases mem_union.mp m with p|q
    · rcases mem_insert.mp p with e|e
      · subst i; exact no t tf st.symm
      · have eq := mem_singleton.mp e; subst i; exact no s sf st
    · rcases mem_union.mp q with l|m
      · exact no s sf ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_erase.mp l).2).1)
      · exact no t tf ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_erase.mp m).2).1)
  have hiC (w) (wm : w∈C) : G.degree w=8 := by
    let R : Finset V := {u,v}
    have Rsub : R⊆N u∪N v := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
      (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
    have rC : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
    have rsum := mask_add G w R C rC
    rw [show R∪C=N u∪N v from union_sdiff_of_subset Rsub] at rsum
    have usum := mask_add G w (N u∪N v) F (show Disjoint (N u∪N v) F from disjoint_compl_right)
    rw [show (N u∪N v)∪F=univ from union_compl _,show (mask G univ w).card=G.degree w by simp [mask]] at usum
    have one : (mask G R w).card=1 := one_central_root G sat.prop uv wm
    change (mask G (N u∪N v) w).card=(mask G R w).card+(W w).card at rsum
    change G.degree w=(mask G (N u∪N v) w).card+(J w).card at usum
    have line := row w wm; omega
  have twinI (i) (im : i∈I) : ∃ j∈I,j≠i ∧ N j=N i := by
    have ix := (mem_sdiff.mp im).1
    have ni := parts i ix; rw [iso i im,union_empty] at ni
    obtain ⟨j,jf,ne,eq⟩ := residual_clean_twin G sat.prop order mass cap bad i ix (full i ix (ip i im).1 (ip i im).2)
      (fun w wm => hiC w (mem_inter.mp (show w∈W i from ni.symm ▸ wm)).2)
    have e : J j=J i := congrArg (fun A : Finset V => A∩F) eq
    exact ⟨j,inI j jf (e.trans (iso i im)),ne,eq⟩
  let A := W s
  let B := W t
  let H := C\(A∪B)
  have ac : A.card=4 := by have h := rw' s sf; rw [js,ds] at h; change (W s).card=4; omega
  have bc : B.card=4 := by have h := rw' t tf; rw [jt,dt] at h; change (W t).card=4; omega
  have ab : Disjoint A B := mask_disjoint G sat.prop C st
  have hc : H.card=4 := by
    change (C\(A∪B)).card=4
    rw [card_sdiff_of_subset (union_subset (show A⊆C from inter_subset_right) (show B⊆C from inter_subset_right)),cc,card_union_of_disjoint ab,ac,bc]
  have off (h) (hm : h∈H) : h∉A ∧ h∉B ∧ h∈C := by
    obtain ⟨ch,notin⟩ := mem_sdiff.mp hm
    exact ⟨fun x => notin (mem_union_left _ x),fun x => notin (mem_union_right _ x),ch⟩
  have noCenters (h) (hm : h∈H) : J h⊆F\P := by
    intro j jm
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    have outside := off h hm
    refine mem_sdiff.mpr ⟨(mem_inter.mp jm).2,?_⟩
    intro m
    rcases mem_insert.mp m with p|p
    · subst j; exact outside.1 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,outside.2.2⟩)
    · have p' := mem_singleton.mp p; subst j; exact outside.2.1 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,outside.2.2⟩)
  have touch (h) (hm : h∈H) : (W h).Nonempty := by
    have lim := card_le_card (noCenters h hm); rw [card_sdiff_of_subset pf,fc,pc] at lim
    have rh := row h (off h hm).2.2; exact card_pos.mp (by omega)
  have degLeaf (a b : V) (af : a∈F) (e : G.Adj a b) (covers : ∀ i∈F,∀ j∈F,G.Adj i j → i=a ∨ i=b ∨ j=a ∨ j=b)
      (x) (xm : x∈(J a).erase b) (high : G.degree x=8) : (W x).card=7 := by
    obtain ⟨xb,xa⟩ := mem_erase.mp xm
    have ax := (G.mem_neighborFinset _ _).mp (mem_inter.mp xa).1
    have xf := (mem_inter.mp xa).2
    have no := neighbor_independent G sat.prop a b x ((G.mem_neighborFinset _ _).mpr e) (mem_inter.mp xa).1
    have eq : J x={a} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax.symm,af⟩))
      intro j jm
      have ij := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
      rcases covers x xf j (mem_inter.mp jm).2 ij with q|q|q|q
      · exact False.elim (ax.ne.symm q)
      · exact False.elim (xb q)
      · exact mem_singleton.mpr q
      · exact False.elim (no (q ▸ ij.symm))
    have h := rw' x xf; rw [eq,card_singleton,high] at h; omega
  have swap : ∀ i∈F,∀ j∈F,G.Adj i j → i=t ∨ i=s ∨ j=t ∨ j=s := by
    intro i im j jm ij; exact swap_ends (cov i im j jm ij)
  have lh (l) (il : l∈L) : ∃ a,C\mask G C l=insert a A :=
    one_hole C A (W l) ac (degLeaf s t sf st cov l il (full l (lf il) (ns l il) (mem_erase.mp il).1)) cc
      inter_subset_right inter_subset_right (mask_disjoint G sat.prop C ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_erase.mp il).2).1))
  have mh (m) (im : m∈M) : ∃ a,C\mask G C m=insert a B :=
    one_hole C B (W m) bc (degLeaf t s tf st.symm swap m im (full m (mf im) (mem_erase.mp im).1 (nt m im))) cc
      inter_subset_right inter_subset_right (mask_disjoint G sat.prop C ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_erase.mp im).2).1))
  obtain ⟨h,hm,leaves,low⟩ := sees_four_leaves G sat.prop C A B H L M hc lc mc ab off touch lh mh
  change Q⊆N h at leaves; change (W h).card≤2 at low
  obtain ⟨i,im,ih⟩ : ∃ i∈I,i∈N h := by
    by_contra! miss
    have sub : J h⊆Q := by
      intro i ij
      by_contra n
      have outside := (mem_sdiff.mp (noCenters h hm ij)).2
      have ii : i∈I := mem_sdiff.mpr ⟨(mem_inter.mp ij).2,fun m => (mem_union.mp m).elim outside n⟩
      exact miss i ii (mem_inter.mp ij).1
    have bound := card_le_card sub; have bound' := row h (off h hm).2.2; omega
  obtain ⟨j,jm,ne,twin⟩ := twinI i im
  have allI : I⊆N h := by
    have eq : ({j,i}:Finset V)=I := eq_of_subset_of_card_le (insert_subset jm (singleton_subset_iff.mpr im))
      (by rw [ic,card_pair ne])
    have hn : h∈N i := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ih).symm
    have hj : h∈N j := twin.symm ▸ hn
    rw [←eq]; exact insert_subset ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hj).symm) (singleton_subset_iff.mpr ih)
  obtain ⟨y,yw⟩ := touch h hm
  have hy := (G.mem_neighborFinset _ _).mp (mem_inter.mp yw).1
  have sub : J y⊆P := by
    intro x xm
    by_contra np
    have xf := (mem_inter.mp xm).2
    have xh : x∈N h := by
      by_cases xq : x∈Q
      · exact leaves xq
      · exact allI (mem_sdiff.mpr ⟨xf,fun m => (mem_union.mp m).elim np xq⟩)
    exact disjoint_left.mp (mask_disjoint G sat.prop F hy) (mem_inter.mpr ⟨xh,xf⟩) xm
  have lby := lower y (mem_inter.mp yw).2
  have eq := eq_of_subset_of_card_le sub (by omega)
  have sy : s∈J y := eq.symm ▸ mem_insert_self _ _
  have ty : t∈J y := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  exact neighbor_independent G sat.prop y s t (mem_inter.mp sy).1 (mem_inter.mp ty).1 st

#print axioms adjacent_sevens_central_pair_86
#print axioms adjacent_sevens_five_deficit_two_cut_86

/-- At five residual edges, a counterexample has a unique deficient vertex
in the residual graph. It has ambient degree seven and is incident to a
residual edge. Exactly one of the twelve central vertices also has degree
seven. All other vertices in these two sets have degree eight. -/
theorem adjacent_sevens_five_one_deficit_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F : Set V)).edgeFinset.card=5 →
      (∑ x∈F,(8-G.degree x))=1 ∧ (∑ x∈C,(8-G.degree x))=1 ∧
      (∃ z∈F,G.degree z=7 ∧ (G.neighborFinset z∩F).Nonempty ∧ ∀ x∈F,x≠z → G.degree x=8) ∧
      (∃ w∈C,G.degree w=7 ∧ ∀ x∈C,x≠w → G.degree x=8) := by
  classical
  intro F C size
  let D (i : V) := 8-G.degree i
  let R : Finset V := {u,v}
  let X := G.neighborFinset u∪G.neighborFinset v
  obtain ⟨_,le,_,_⟩ := adjacent_sevens_window_86 G sat.prop order mass cap uv du dv bad
  change (∑ x∈F,D x)≤2 at le
  obtain ⟨z,zf,zm,zlow⟩ : ∃ z∈F,(G.neighborFinset z∩F).Nonempty ∧ G.degree z≠8 := by
    by_contra! no
    exact bad (adjacent_sevens_five_regular_support_86 G sat order mass cap uv du dv size no)
  have dz := single_le_sum (s:=F) (f:=D) (fun _ _ => Nat.zero_le _) zf
  have zp : 0<D z := by have := cap z; dsimp [D]; omega
  have nz : (∑ x∈F,D x)≠2 := fun h => bad (adjacent_sevens_five_deficit_two_cut_86 G sat order mass cap uv du dv size h)
  have df : (∑ x∈F,D x)=1 := by omega
  have wr : R⊆X := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have whole : R∪C=X := union_sdiff_of_subset wr
  have rC : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have total := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  change (∑ x : V,(D x+G.degree x))=_ at total
  rw [sum_add_distrib,sum_const,card_univ,order,G.sum_degrees_eq_twice_card_edges,mass] at total
  norm_num at total
  have split := sum_add_sum_compl X D
  change (∑ x∈X,D x)+(∑ x∈F,D x)=_ at split
  rw [←whole,sum_union rC,df,show (∑ x∈R,D x)=2 by
    change (∑ x∈({u,v}:Finset V),D x)=2; rw [sum_pair uv.ne]; simp [D,du,dv]] at split
  have dc : (∑ x∈C,D x)=1 := by omega
  obtain ⟨w,wc,wp⟩ : ∃ w∈C,0<D w := by
    by_contra! no
    have n := sum_eq_zero (s:=C) (f:=D) (fun i im => Nat.eq_zero_of_le_zero (no i im)); omega
  have one (S : Finset V) (d : (∑ i∈S,D i)=1) (i : V) (im : i∈S) (pos : 0<D i) :
      G.degree i=7 ∧ ∀ j∈S,j≠i → G.degree j=8 := by
    have b := single_le_sum (s:=S) (f:=D) (fun _ _ => Nat.zero_le _) im
    have eq : D i=1 := by omega
    refine ⟨by dsimp [D] at eq; omega,?_⟩
    intro j jm ne
    have h := sum_le_sum_of_subset (f:=D) (insert_subset jm (singleton_subset_iff.mpr im))
    rw [sum_pair ne,eq,d] at h
    have := cap j; dsimp only [D] at h; omega
  exact ⟨df,dc,⟨z,zf,(one F df z zf zp).1,zm,(one F df z zf zp).2⟩,⟨w,wc,one C dc w wc wp⟩⟩

#print axioms adjacent_sevens_five_one_deficit_86

/-- Even in the remaining deficit-one window, an adjacent pair of
degree-three covering vertices cannot both have full ambient degree. -/
theorem adjacent_sevens_five_full_centers_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 →
    ∀ s∈F,∀ t∈F,G.Adj s t → (G.neighborFinset s∩F).card=3 → (G.neighborFinset t∩F).card=3 →
      G.degree s=8 → G.degree t=8 →
      (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size s sf t tf st ds dt hs ht covers
  by_contra bad
  obtain ⟨_,_,⟨w,_,_,_,other⟩,_⟩ := adjacent_sevens_five_one_deficit_86 G sat order mass cap uv du dv bad size
  have leaf (a b : V) (af : a∈F) (bf : b∈F) (edge : G.Adj a b) (deg : (mask G F a).card=3)
      (cov : ∀ i∈F,∀ j∈F,G.Adj i j → i=a ∨ i=b ∨ j=a ∨ j=b) :
      ∃ l∈F,G.Adj a l ∧ (mask G F l).card=1 ∧ G.degree l=8 := by
    let S := (mask G F a).erase b
    have bm : b∈mask G F a := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,bf⟩
    have two : S.card=2 := by change ((mask G F a).erase b).card=2; rw [card_erase_of_mem bm,deg]
    obtain ⟨l,lm,lw⟩ := Finset.exists_mem_ne (s:=S) (by omega) w
    obtain ⟨lb,la⟩ := mem_erase.mp lm
    have al := (G.mem_neighborFinset _ _).mp (mem_inter.mp la).1
    have lf := (mem_inter.mp la).2
    have bl := neighbor_independent G sat.prop a b l ((G.mem_neighborFinset _ _).mpr edge) (mem_inter.mp la).1
    exact ⟨l,lf,al,(cover_rows G F af bf edge.ne cov deg (Or.inl edge)).2.1 l lf al.ne.symm lb al bl,other l lf lw⟩
  obtain ⟨l,lf,sl,dl,hl⟩ := leaf s t sf tf st ds covers
  obtain ⟨r,rf,tr,dr,hr⟩ := leaf t s tf sf st.symm dt (fun i im j jm ij => swap_ends (covers i im j jm ij))
  exact bad (adjacent_sevens_tight_path_86 G sat.prop order mass cap uv du dv s sf l lf t tf r rf sl st tr ds dl
    (Or.inr dt) (by change (mask G F t).card+(mask G F r).card=4; rw [show (mask G F t).card=3 from dt,dr])
    hs hl ht hr (cover_rows G F sf tf st.ne covers ds (Or.inl st)).2.2.2)

#print axioms adjacent_sevens_five_full_centers_cut_86
end Erdos23AdjacentNine
