import PairTraces18

/-! Two single contacts and their disjoint replacement classes close the eighteen-type branch. -/
open Finset
open scoped Classical
namespace Erdos23AdjacentNine.EighteenCut85
open private N S symN from Deficit85
open private mask mask_add Independent neighbor_independent from AdjacentNine
open private ind_union from FiveAvoid85
open private exchange from TriplePairs18
open NineteenPairs85
open private repeated_rows from ContactBudget85
open private complementary from NineteenPairs85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem row_split (L : Finset V) (x : V) : N G x=(N G x\L)∪mask G L x :=
  (sdiff_union_inter ..).symm

/-- A common replacement would make the two original lows independent of
each other and of seven common full neighbours. -/
private theorem disjoint_replacements (tri : G.CliqueFree 3) (alpha : G.indepNum≤8)
    (L X Y : Finset V) (x y i j z w : V) (xy : x≠y)
    (unique : ∀ v,N G v=N G y → v=y) (dx : G.degree x=8)
    (il : i∈L) (jl : j∈L) (iz : G.Adj i z) (jw : G.Adj j w)
    (lx : mask G L x={i}) (ly : mask G L y={j})
    (rx : ∀ v∈X,mask G L v={z} ∧ N G v\L=N G x\L)
    (ry : ∀ v∈Y,mask G L v={w} ∧ N G v\L=N G y\L) : Disjoint X Y := by
  classical
  apply Finset.disjoint_left.mpr
  intro v vx vy
  have rest := (rx v vx).2.symm.trans (ry v vy).2
  have zw := singleton_inj.mp ((rx v vx).1.symm.trans (ry v vy).1)
  subst w
  have ne : i≠j := by
    intro eq
    exact xy (unique x (by rw [row_split G L x,row_split G L y,lx,ly,eq,rest]))
  let C := N G x\L
  let K : Finset V := {i,j}
  have nc : C.card=7 := by
    have sum := card_sdiff_add_card_inter (N G x) L
    change C.card+(mask G L x).card=(N G x).card at sum
    rw [lx,card_singleton,G.card_neighborFinset_eq_degree,dx] at sum; omega
  have kz : K⊆N G z := insert_subset ((G.mem_neighborFinset _ _).mpr iz.symm)
    (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr jw.symm))
  have cn : C⊆N G x := sdiff_subset
  have cy : C⊆N G y := by change N G x\L⊆N G y; rw [rest]; exact sdiff_subset
  have ix : i∈N G x := (mem_inter.mp (lx.symm ▸ mem_singleton_self i : i∈mask G L x)).1
  have jy : j∈N G y := (mem_inter.mp (ly.symm ▸ mem_singleton_self j : j∈mask G L y)).1
  have ind := ind_union G K C (fun a am b bm => neighbor_independent G tri z a b (kz am) (kz bm))
    (fun a am b bm => neighbor_independent G tri x a b (cn am) (cn bm)) (by
      intro a am b bm
      rcases mem_insert.mp am with rfl|h
      · exact neighbor_independent G tri x _ _ ix (cn bm)
      · rw [mem_singleton.mp h]; exact neighbor_independent G tri y _ _ jy (cy bm))
  have ub := (show G.IsIndepSet (↑(K∪C) : Set V) from fun _ a _ b _ => ind _ a _ b).card_le_indepNum.trans alpha
  have kl : K⊆L := insert_subset il (singleton_subset_iff.mpr jl)
  have dis : Disjoint K C := Finset.disjoint_left.mpr fun a ak ac => (mem_sdiff.mp ac).2 (kl ak)
  rw [card_union_of_disjoint dis,show K.card=2 from card_pair ne,nc] at ub; omega

private theorem seven_hit (tri : G.CliqueFree 3) (L O P X Y : Finset V) (x y : V)
    (lc : L.card=4) (oc : O.card=8) (pc : P.card=8) (xy : x≠y)
    (xp : x∉P) (yp : y∉P) (xl : x∉L) (yl : y∉L)
    (ol : ∀ v∈O,v∉L) (full : ∀ v∈O,G.degree v=8)
    (two : ∀ v∈O,(mask G L v).card=2) (unique : ∀ v∈O,∀ u,N G u=N G v → u=v)
    (cover : ∀ v,v∉L → v∉O → v∈P∪{x,y}) (pl : Disjoint P L)
    (even : ∀ v,2 ∣ (mask G P v).card) (xc : 2≤X.card) (yc : 2≤Y.card)
    (xs : X⊆P) (ys : Y⊆P) (separate : Disjoint X Y)
    (rx : ∀ v∈X,N G v\L=N G x\L) (ry : ∀ v∈Y,N G v\L=N G y\L)
    (a b : V) (al : a∈L) (bl : b∈L) (ab : G.Adj a b) :
    7≤(O∩(N G a∪N G b)).card := by
  classical
  let E : Finset V := {a,b}
  let Q := N G a∪N G b
  let M : Finset V := {x,y}
  let F := X∪Y
  let W := O\Q
  have es : E⊆L := insert_subset al (singleton_subset_iff.mpr bl)
  have ec : E.card=2 := card_pair ab.ne
  have mc : M.card=2 := card_pair xy
  have fs : F⊆P := union_subset xs ys
  have fc : 4≤F.card := by rw [show F=X∪Y from rfl,card_union_of_disjoint separate]; omega
  have pm : Disjoint P M := by
    apply Finset.disjoint_left.mpr
    intro v vp vm; rcases mem_insert.mp vm with rfl|h
    · exact xp vp
    · exact yp (mem_singleton.mp h ▸ vp)
  have ml : Disjoint M L := by
    apply Finset.disjoint_left.mpr
    intro v vm vl; rcases mem_insert.mp vm with rfl|h
    · exact xl vl
    · exact yl (mem_singleton.mp h ▸ vl)
  have low (v) (vm : v∈W) : mask G L v=L\E := by
    obtain ⟨vo,vq⟩ := mem_sdiff.mp vm
    apply eq_of_subset_of_card_le _ (by rw [card_sdiff_of_subset es,lc,ec,two v vo])
    intro u um
    refine mem_sdiff.mpr ⟨(mem_inter.mp um).2,?_⟩
    intro ue
    have vu := symN G (mem_inter.mp um).1
    rcases mem_insert.mp ue with rfl|h
    · exact vq (mem_union_left _ vu)
    · exact vq (mem_union_right _ (mem_singleton.mp h ▸ vu))
  have all (v) (vm : v∈W) : N G v\L=M∪F := by
    have vo := (mem_sdiff.mp vm).1
    have outside (t) (tv : t∈N G v) : t∉O := by
      intro to'
      have eq := complementary G tri L lc ((G.mem_neighborFinset _ _).mp tv) (two v vo) (two t to')
      rw [low v vm,Finset.sdiff_sdiff_eq_self es] at eq
      have ta : a∈N G t := (mem_inter.mp (eq.symm ▸ mem_insert_self _ _ : a∈mask G L t)).1
      have tb : b∈N G t := (mem_inter.mp (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _) : b∈mask G L t)).1
      exact neighbor_independent G tri t a b ta tb ab
    let C := N G v\L
    have cc : C.card=6 := by
      have sum := card_sdiff_add_card_inter (N G v) L
      change C.card+(mask G L v).card=(N G v).card at sum
      rw [two v vo,G.card_neighborFinset_eq_degree,full v vo] at sum; omega
    have part : C=mask G P v∪mask G M v := by
      ext t
      constructor
      · intro tm
        obtain ⟨tn,tl⟩ := mem_sdiff.mp tm
        rcases mem_union.mp (cover t tl (outside t tn)) with tp|tm
        · exact mem_union_left _ (mem_inter.mpr ⟨tn,tp⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨tn,tm⟩)
      · intro tm
        rcases mem_union.mp tm with tp|tm
        · exact mem_sdiff.mpr ⟨(mem_inter.mp tp).1,Finset.disjoint_left.mp pl (mem_inter.mp tp).2⟩
        · exact mem_sdiff.mpr ⟨(mem_inter.mp tm).1,Finset.disjoint_left.mp ml (mem_inter.mp tm).2⟩
    have d : Disjoint (mask G P v) (mask G M v) := pm.mono inter_subset_right inter_subset_right
    have count := congrArg Finset.card part
    rw [cc,card_union_of_disjoint d] at count
    have countM := (card_le_card (inter_subset_right : mask G M v⊆M)).trans_eq mc
    obtain ⟨k,hk⟩ := even v
    have agree (u t) (eq : N G u\L=N G t\L) : u∈N G v ↔ t∈N G v := by
      have step (i j) (row : N G i\L=N G j\L) (m : i∈N G v) : j∈N G v := by
        have m' : v∈N G i\L := mem_sdiff.mpr ⟨symN G m,ol v vo⟩
        exact symN G (mem_sdiff.mp (row ▸ m')).1
      exact ⟨step u t eq,step t u eq.symm⟩
    have both : mask G M v=M := by
      apply eq_of_subset_of_card_le inter_subset_right
      by_contra! small
      change (mask G M v).card<M.card at small
      rw [mc] at small
      change 6=(mask G P v).card+(mask G M v).card at count
      change (mask G P v).card=2*k at hk
      have em : mask G M v=∅ := card_eq_zero.mp (by omega)
      have off (u) (um : u∈M) : u∉N G v := fun m => notMem_empty u (em ▸ (mem_inter.mpr ⟨m,um⟩ : u∈mask G M v))
      have avoid : mask G P v⊆P\F := by
        intro t tm
        refine mem_sdiff.mpr ⟨(mem_inter.mp tm).2,?_⟩
        intro h
        rcases mem_union.mp h with tx|ty
        · exact off x (mem_insert_self _ _) ((agree t x (rx t tx)).mp (mem_inter.mp tm).1)
        · exact off y (mem_insert_of_mem (mem_singleton_self _)) ((agree t y (ry t ty)).mp (mem_inter.mp tm).1)
      have ub := card_le_card avoid
      rw [card_sdiff_of_subset fs,pc] at ub
      rw [em,card_empty] at count; omega
    have mx : M⊆N G v := both ▸ (inter_subset_left : mask G M v⊆N G v)
    have inside : M∪F⊆C := by
      intro t tm
      rcases mem_union.mp tm with tm|tf
      · exact mem_sdiff.mpr ⟨mx tm,Finset.disjoint_left.mp ml tm⟩
      · apply mem_sdiff.mpr
        refine ⟨?_,Finset.disjoint_left.mp pl (fs tf)⟩
        rcases mem_union.mp tf with tx|ty
        · exact (agree t x (rx t tx)).mpr (mx (mem_insert_self _ _))
        · exact (agree t y (ry t ty)).mpr (mx (mem_insert_of_mem (mem_singleton_self _)))
    apply (eq_of_subset_of_card_le inside ?_).symm
    rw [card_union_of_disjoint (pm.symm.mono (Subset.rfl) fs),mc,cc]; omega
  have atMost : W.card≤1 := Finset.card_le_one.mpr (fun v vm t tm =>
    unique t (mem_sdiff.mp tm).1 v (by rw [row_split G L v,row_split G L t,all v vm,all t tm,low v vm,low t tm]))
  have eq := card_sdiff_add_card_inter O Q
  change W.card+(O∩Q).card=O.card at eq
  change 7≤(O∩Q).card
  omega

omit [Fintype V] in
private theorem incident (L : Finset V) (a b c d p q : V)
    (al : a∈L) (bl : b∈L) (cl : c∈L) (dl : d∈L) (pl : p∈L) (ql : q∈L)
    (ab : G.Adj a b) (cd : G.Adj c d) (pq : G.Adj p q)
    (ne : ({a,b} : Finset V)≠{c,d}) (ec : (G.induce (L : Set V)).edgeFinset.card≤2) :
    p∈({a,b} : Finset V) ∨ p∈({c,d} : Finset V) := by
  classical
  let H := G.induce (L : Set V)
  let A : (L : Set V) := ⟨a,al⟩
  let B : (L : Set V) := ⟨b,bl⟩
  let C : (L : Set V) := ⟨c,cl⟩
  let D : (L : Set V) := ⟨d,dl⟩
  let P : (L : Set V) := ⟨p,pl⟩
  let T : (L : Set V) := ⟨q,ql⟩
  have lift (i j k l : (L : Set V)) (h : s(i,j)=s(k,l)) :
      ({i.val,j.val} : Finset V)={k.val,l.val} := by
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact pair_comm ..
  have neq : s(A,B)≠s(C,D) := fun h => ne (lift _ _ _ _ h)
  have edges : ({s(A,B),s(C,D)} : Finset _) = H.edgeFinset :=
    eq_of_subset_of_card_le (insert_subset (H.mem_edgeFinset.mpr (show H.Adj A B from ab))
      (singleton_subset_iff.mpr (H.mem_edgeFinset.mpr (show H.Adj C D from cd)))) (by rw [card_pair neq]; exact ec)
  have m : s(P,T)∈H.edgeFinset := H.mem_edgeFinset.mpr (show H.Adj P T from pq)
  rcases mem_insert.mp (edges.symm ▸ m) with h|h
  · exact .inl (lift _ _ _ _ h ▸ mem_insert_self _ _)
  · exact .inr (lift _ _ _ _ (mem_singleton.mp h) ▸ mem_insert_self _ _)

private theorem pressure_clash (tri : G.CliqueFree 3) (L O X Y : Finset V) (a b c d p q : V)
    (lc : L.card=4) (oc : O.card=8) (two : ∀ v∈O,(mask G L v).card=2) (ol : Disjoint O L)
    (xc : 3≤X.card) (yc : 3≤Y.card) (xy : Disjoint X Y)
    (xl : Disjoint X L) (yl : Disjoint Y L) (xo : Disjoint X O) (yo : Disjoint Y O)
    (xs : X⊆N G a∪N G b) (ys : Y⊆N G c∪N G d)
    (al : a∈L) (bl : b∈L) (cl : c∈L) (dl : d∈L) (pl : p∈L) (ql : q∈L)
    (ab : G.Adj a b) (cd : G.Adj c d) (pq : G.Adj p q) (dp : G.degree p=5)
    (cap : ∀ v∈L,G.degree v≤7) (ec : (G.induce (L : Set V)).edgeFinset.card≤2)
    (hit : ∀ i∈L,∀ j∈L,G.Adj i j → 7≤(O∩(N G i∪N G j)).card) : False := by
  classical
  let Q (i j : V) := N G i∪N G j
  have size (i j) (ij : G.Adj i j) : (Q i j).card=G.degree i+G.degree j := by
    have dis : Disjoint (N G i) (N G j) := Finset.disjoint_left.mpr fun t ti tj =>
      neighbor_independent G tri t i j (symN G ti) (symN G tj) ij
    simp [Q,card_union_of_disjoint dis]
  have ends (i j) (ij : G.Adj i j) : ({i,j} : Finset V)⊆Q i j :=
    insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr ij.symm))
      (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr ij)))
  have pack (K F W : Finset V) (kl : K⊆L) (kw : K⊆W) (fw : F⊆W)
      (fl : Disjoint F L) (fo : Disjoint F O) : K.card+(O∩W).card+F.card≤W.card := by
    have m := card_le_card (union_subset (union_subset kw (inter_subset_right : O∩W⊆W)) fw)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨fl.symm.mono_left kl,fo.symm.mono_left inter_subset_left⟩),
      card_union_of_disjoint (ol.symm.mono kl inter_subset_left)] at m
    exact m
  have first : ({a,b} : Finset V)⊆L := insert_subset al (singleton_subset_iff.mpr bl)
  have second : ({c,d} : Finset V)⊆L := insert_subset cl (singleton_subset_iff.mpr dl)
  have distinct : ({a,b} : Finset V)≠{c,d} := by
    intro same
    have repr (i j : V) : ({i,j} : Finset V).biUnion (N G)=Q i j := by simp [Q]
    have equal := (repr a b).symm.trans ((congrArg (fun E : Finset V => E.biUnion (N G)) same).trans (repr c d))
    have m := pack {a,b} (X∪Y) (Q a b) first (ends _ _ ab) (union_subset xs (equal.symm ▸ ys))
      (disjoint_union_left.mpr ⟨xl,yl⟩) (disjoint_union_left.mpr ⟨xo,yo⟩)
    rw [card_pair ab.ne,card_union_of_disjoint xy,size _ _ ab] at m
    have n := hit a al b bl ab
    change 7≤(O∩Q a b).card at n
    have u := cap a al; have v := cap b bl; omega
  have finish (i j k l : V) (F : Finset V) (il : i∈L) (jl : j∈L) (kl : k∈L) (ll : l∈L)
      (ij : G.Adj i j) (kadj : G.Adj k l) (dif : ({i,j} : Finset V)≠{k,l})
      (whereP : p∈({i,j} : Finset V)) (fc : 3≤F.card) (fl : Disjoint F L)
      (fo : Disjoint F O) (fs : F⊆Q i j) : False := by
    let E : Finset V := {i,j}
    let D : Finset V := {k,l}
    have el : E⊆L := insert_subset il (singleton_subset_iff.mpr jl)
    have dsub : D⊆L := insert_subset kl (singleton_subset_iff.mpr ll)
    have ecard : E.card=2 := card_pair ij.ne
    have dcard : D.card=2 := card_pair kadj.ne
    have eqs := ends i j ij
    have upper : (Q i j).card≤12 := by
      rw [size _ _ ij]
      have u := cap i il; have v := cap j jl
      rcases mem_insert.mp whereP with h|h
      · rw [←h]; omega
      · rw [←mem_singleton.mp h]; omega
    have seven := hit i il j jl ij
    change 7≤(O∩Q i j).card at seven
    have closed (v) (vl : v∈L) (vq : v∈Q i j) : v∈E := by
      by_contra off
      have m := pack (insert v E) F (Q i j) (insert_subset vl el) (insert_subset vq eqs) fs fl fo
      rw [card_insert_of_notMem off,ecard] at m; omega
    have near (v t : V) (vt : G.Adj v t) (tm : t∈E) : v∈Q i j := by
      rcases mem_insert.mp tm with h|h
      · exact mem_union_left _ (h ▸ (G.mem_neighborFinset _ _).mpr vt.symm)
      · exact mem_union_right _ (mem_singleton.mp h ▸ (G.mem_neighborFinset _ _).mpr vt.symm)
    have noK : k∉E := by
      intro ke
      have le := closed l ll (near _ _ kadj.symm ke)
      exact dif (eq_of_subset_of_card_le (insert_subset ke (singleton_subset_iff.mpr le) : D⊆E) (show E.card≤D.card by rw [ecard,dcard])).symm
    have noL : l∉E := fun le => noK (closed k kl (near _ _ kadj le))
    have sep : Disjoint D E := disjoint_insert_left.mpr ⟨noK,disjoint_singleton_left.mpr noL⟩
    have all : D∪E=L := eq_of_subset_of_card_le (union_subset dsub el) (by rw [card_union_of_disjoint sep,dcard,ecard,lc])
    have allHit : O⊆Q i j := by
      intro t tm; by_contra off
      have small : mask G L t⊆D := by
        intro v vm
        rcases mem_union.mp (all.symm ▸ (mem_inter.mp vm).2) with h|h
        · exact h
        · exact (off (near _ _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1) h)).elim
      have exactD := eq_of_subset_of_card_le small (by rw [two t tm,dcard])
      have dn : D⊆N G t := exactD ▸ (inter_subset_left : mask G L t⊆N G t)
      exact neighbor_independent G tri t k l (dn (mem_insert_self _ _)) (dn (mem_insert_of_mem (mem_singleton_self _))) kadj
    have m := pack E F (Q i j) el eqs fs fl fo
    rw [ecard,inter_eq_left.mpr allHit,oc] at m; omega
  rcases incident G L a b c d p q al bl cl dl pl ql ab cd pq distinct ec with h|h
  · exact finish a b c d X al bl cl dl ab cd distinct h xc xl xo xs
  · exact finish c d a b Y cl dl al bl cd ab (Ne.symm distinct) h yc yl yo ys

/-- The eighteen-type case of the degree-five branch admits a coloring with at
most seventeen monochromatic edges. -/
theorem eighteen_exact_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=18) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let B := S G
  let L := univ.filter fun v => G.degree v<8
  let P := Bᶜ
  let U := B\L
  let M := U.filter fun v => (mask G L v).card=1
  let O := U\M
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=18 at types; omega
  obtain ⟨pc,_,pairs⟩ := TriplePairs18.eighteen_only_pairs_85 G sat order mass cap types p dp bad
  change P.card=8 at pc
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=10 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  obtain ⟨mc,profiles⟩ := PairTraces18.two_single_contacts_85 G sat order mass cap types p dp bad
  change M.card=2 at mc
  have mu : M⊆U := filter_subset _ _
  have oc : O.card=8 := by rw [show O=U\M from rfl,card_sdiff_of_subset mu,uc,mc]
  have ec : (G.induce (L : Set V)).edgeFinset.card≤2 := by
    rcases profiles with ⟨h,_⟩|⟨h,_⟩ <;> change (G.induce (L : Set V)).edgeFinset.card=_ at h <;> omega
  obtain ⟨x,y,xy,ms⟩ := card_eq_two.mp mc
  have xm : x∈M := ms.symm ▸ mem_insert_self _ _
  have ym : y∈M := ms.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have xu := mu xm; have yu := mu ym
  have ou : O⊆U := sdiff_subset
  have ob : O⊆B := ou.trans sdiff_subset
  have full (v) (vu : v∈U) : G.degree v=8 := by
    have h := cap v
    by_contra off
    exact (mem_sdiff.mp vu).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have only (v) (vb : v∈B) : ∀ u,N G u=N G v → u=v := (mem_filter.mp vb).2
  have lows (v) (vu : v∈U) : 1≤(mask G L v).card ∧ (mask G L v).card≤2 ∧
      ((mask G L v).card=1 → ∃ t,G.Adj p t ∧ G.degree t=7) := by
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp v
      (full v vu) (only v (mem_sdiff.mp vu).1) bad
    simpa only [show (N G v).filter (fun i => G.degree i<8)=mask G L v by ext i; simp [L,mask]] using h
  have two (v) (vo : v∈O) : (mask G L v).card=2 := by
    have h := lows v (ou vo)
    have off : (mask G L v).card≠1 := fun m => (mem_sdiff.mp vo).2 (mem_filter.mpr ⟨ou vo,m⟩)
    omega
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  obtain ⟨a,al,b,bl,ab,lx,X,xc,xs,rx⟩ := exchange G sat order mass cap floor bad L rfl x
    (full x xu) (only x (mem_sdiff.mp xu).1) (mem_filter.mp xm).2
  obtain ⟨c,cl,d,dl,cd,ly,Y,yc,ys,ry⟩ := exchange G sat order mass cap floor bad L rfl y
    (full y yu) (only y (mem_sdiff.mp yu).1) (mem_filter.mp ym).2
  change X⊆P at xs
  change Y⊆P at ys
  have separate := disjoint_replacements G sat.prop (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    L X Y x y a c b d xy (only y (mem_sdiff.mp yu).1) (full x xu) al cl ab cd lx ly rx ry
  have pl : Disjoint P L := Finset.disjoint_left.mpr fun v vp vl => mem_compl.mp vp (sub vl)
  have po : Disjoint P O := Finset.disjoint_left.mpr fun v vp vo => mem_compl.mp vp (ob vo)
  have ol : Disjoint O L := Finset.disjoint_left.mpr fun v vo => (mem_sdiff.mp (ou vo)).2
  have xp : x∉P := fun h => mem_compl.mp h (mem_sdiff.mp xu).1
  have yp : y∉P := fun h => mem_compl.mp h (mem_sdiff.mp yu).1
  have xo : x∉O := fun h => (mem_sdiff.mp h).2 xm
  have yo : y∉O := fun h => (mem_sdiff.mp h).2 ym
  have xnot : x∉X := fun h => xp (xs h)
  have ynot : y∉Y := fun h => yp (ys h)
  have cover (v) (vl : v∉L) (vo : v∉O) : v∈P∪{x,y} := by
    by_cases h : v∈P
    · exact mem_union_left _ h
    · have vb : v∈B := notMem_compl.mp h
      have vu : v∈U := mem_sdiff.mpr ⟨vb,vl⟩
      exact mem_union_right _ (ms ▸ (by by_contra off; exact vo (mem_sdiff.mpr ⟨vu,off⟩) : v∈M))
  obtain ⟨D,_,_,twice⟩ := OneTriple85.pair_representatives G P pairs
  have hit := seven_hit G sat.prop L O P X Y x y lc oc pc xy xp yp (mem_sdiff.mp xu).2 (mem_sdiff.mp yu).2
    (fun _ m => (mem_sdiff.mp (ou m)).2) (fun v m => full v (ou m)) two (fun v m => only v (ob m)) cover pl
    (fun v => ⟨_,twice v⟩) xc yc xs ys separate (fun v m => (rx v m).2) (fun v m => (ry v m).2)
  have reaches (v i : V) (trace : mask G L v={i}) : v∈N G i :=
    symN G (mem_inter.mp (trace.symm ▸ mem_singleton_self i : i∈mask G L v)).1
  have triple (v i j : V) (T : Finset V) (t : mask G L v={i})
      (rep : ∀ u∈T,mask G L u={j}) : insert v T⊆N G i∪N G j :=
    insert_subset (mem_union_left _ (reaches v i t)) (fun u um => mem_union_right _ (reaches u j (rep u um)))
  have grouped : Disjoint (insert x X) (insert y Y) := by
    apply disjoint_insert_left.mpr
    constructor
    · simpa [xy] using (show x∉Y from fun m => xp (ys m))
    · exact disjoint_insert_right.mpr ⟨fun m => yp (xs m),separate⟩
  obtain ⟨q,pq,dq⟩ := (lows x xu).2.2 (mem_filter.mp xm).2
  apply pressure_clash G sat.prop L O (insert x X) (insert y Y) a b c d p q lc oc two ol
    (by rw [card_insert_of_notMem xnot]; omega) (by rw [card_insert_of_notMem ynot]; omega) grouped
    (disjoint_insert_left.mpr ⟨(mem_sdiff.mp xu).2,pl.mono_left xs⟩)
    (disjoint_insert_left.mpr ⟨(mem_sdiff.mp yu).2,pl.mono_left ys⟩)
    (disjoint_insert_left.mpr ⟨xo,po.mono_left xs⟩) (disjoint_insert_left.mpr ⟨yo,po.mono_left ys⟩)
    (triple x a b X lx (fun v m => (rx v m).1)) (triple y c d Y ly (fun v m => (ry v m).1))
    al bl cl dl (mem_filter.mpr ⟨mem_univ _,by omega⟩) (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    ab cd pq dp (fun v m => by have h : G.degree v<8 := (mem_filter.mp m).2; omega) ec (fun i il j jl ij => hit i j il jl ij)

#print axioms eighteen_exact_cut_85

/-- At least eighteen distinct open neighbourhoods suffice throughout the
85-edge, maximum-degree-eight branch with a degree-five vertex. -/
theorem eighteen_types_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 18≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_cases eq : (univ.image (fun i => G.neighborFinset i)).card=18
  · exact eighteen_exact_cut_85 G sat order mass cap eq p dp
  · exact NineteenPairs85.nineteen_types_cut_85 G sat order mass cap (by omega) p dp

#print axioms eighteen_types_cut_85

/-- The remaining seventeen-type case has two to five repeated classes. Their total
size fixes the budget for low edges and single contacts. -/
theorem seventeen_types_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun x => G.degree x<8
    let P := Bᶜ
    let J := P.image (fun v => G.neighborFinset v)
    let M := (B\L).filter fun x => (G.neighborFinset x∩L).card=1
    let e := (G.induce (L : Set V)).edgeFinset.card
    let n := ∑ x∈P,(G.neighborFinset x∩L).card
    (e=0 → M.card=0) ∧
      2*e+M.card+10≤2*P.card ∧ n+2*e+10=2*P.card+M.card ∧
      ((P.card=7 ∧ J.card=2) ∨ (P.card=8 ∧ J.card=3) ∨
       (P.card=9 ∧ J.card=4) ∨ (P.card=10 ∧ J.card=5)) := by
  classical
  intro B L P J M e n
  let U := B\L
  let d := fun x => (mask G L x).card
  let A := P.filter fun x => d x=1
  change (univ.image (N G)).card=17 at types
  have ht : 14≤(univ.image (N G)).card := by omega
  have high : B.card≤15 := by
    by_contra! h
    exact bad (sixteen_singletons_cut_85 G sat order mass cap ht p dp h)
  have num := repeated_rows G P rfl
  change 2*J.card≤P.card at num
  have total : P.card+B.card=22 := by rw [show P=Bᶜ from rfl,card_compl_add_card,order]
  have inj : Set.InjOn (N G) B := fun _ _ _ ym eq => (mem_filter.mp ym).2 _ eq
  have dis : Disjoint (B.image (N G)) J := by
    apply Finset.disjoint_left.mpr
    intro Y yb yp
    obtain ⟨x,xm,rfl⟩ := mem_image.mp yb
    obtain ⟨v,vm,eq⟩ := mem_image.mp yp
    exact mem_compl.mp vm (((mem_filter.mp xm).2 v eq).symm ▸ xm)
  have parts : B.card+J.card=17 := by
    rw [←card_image_of_injOn inj,←card_union_of_disjoint dis,show J=P.image (N G) from rfl,←image_union,show B∪P=univ from union_compl _,types]
  obtain ⟨lc,sub,pack,vol⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  change 2*M.card≤min 3 e*A.card at pack
  change 2*e+2*U.card+n=26+M.card at vol
  have uc : U.card=B.card-4 := by rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]
  have tight := disjoint_replacement_budget_85 G sat order mass cap (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1 bad
  change 2*M.card≤A.card at tight
  have aVol : A.card≤n := by
    have h := sum_le_sum (s:=P) (fun x (_ : x∈P) => show (if d x=1 then 1 else 0)≤d x by split <;> omega)
    have sumD : (∑ x∈P,d x)=n := by dsimp only [n]; exact sum_congr rfl fun _ _ => rfl
    rw [←sumD]; change (P.filter (fun x => d x=1)).card≤_
    simpa only [sum_boole,Nat.cast_id] using h
  constructor
  · intro eq; rw [eq] at pack; simp only [Nat.min_zero,Nat.zero_mul] at pack; omega
  · exact ⟨by omega,by omega,by omega⟩

#print axioms seventeen_types_frontier_85

end Erdos23AdjacentNine.EighteenCut85
