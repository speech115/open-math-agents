import SixTailCut

/-! The parents of two leaves on opposite vertices of a residual square
need more missing cross pairs than the two leaf neighbourhoods allow. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.OppositeLeaves
open private mask mask_add mask_disjoint internal_sum Independent neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine
open private SixCycleCut.n SixCycleCut.score SixCycleCut.symmetry SixCycleCut.cut_bound
  SixCycleCut.nonedge_common from SixCycleCut
open private SixTailCut.attachment_budget from SixTailCut
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
local notation "n" => SixCycleCut.n
local notation "score" => SixCycleCut.score
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- The overlaps of the leaf rectangles are x rows and y columns. Each
-- parent misses its own leaf on both axes, so the two exclusive corner
-- rectangles are the only cells the parents can reuse.
private theorem leaf_arithmetic : ∀ a b x y : Fin 5,
    3≤a.val → 3≤b.val → x.val≤min a.val b.val → y.val≤min (7-a.val) (7-b.val) →
    x.val+y.val≤6 → 4≤x.val*y.val →
    x.val*y.val+(a.val-x.val)*(7-a.val-y.val)+(b.val-x.val)*(7-b.val-y.val)≤9 := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

private theorem parent_arithmetic : ∀ a b : Fin 5,
    1≤a.val → 1≤b.val → 4≤a.val+b.val → a.val+b.val≤6 →
    6+min a.val b.val*min (5-a.val) (5-b.val)≤a.val*(5-a.val)+b.val*(5-b.val) := by decide

open scoped Classical

omit [Fintype V] in
private theorem packing (L D : V → Finset V) (holes : Finset (V×V)) (p q i j : V)
    (inside : ∀ z,L z ×ˢ D z⊆holes) (budget : holes.card≤20)
    (lim : ∀ z∈({p,q,i,j} : Finset V),(L z).card≤4 ∧ (D z).card≤4)
    (lp : (L p).card+(D p).card=7) (lq : (L q).card+(D q).card=7)
    (hi : (L i).card+(D i).card=5) (hj : (L j).card+(D j).card=5)
    (dpi : Disjoint (L p) (L i) ∧ Disjoint (D p) (D i))
    (dqj : Disjoint (L q) (L j) ∧ Disjoint (D q) (D j))
    (diff : (L p∩L q).card+(D p∩D q).card≤6)
    (balance : 4≤(L i).card+(L j).card ∧ (L i).card+(L j).card≤6) : False := by
  classical
  let box (z : V) := L z ×ˢ D z
  let leaves := box p∪box q
  let hubs := box i∪box j
  let x := (L p∩L q).card
  let y := (D p∩D q).card
  have area (z) : (box z).card=(L z).card*(D z).card := card_product ..
  have inter (s t) : (box s∩box t).card=(L s∩L t).card*(D s∩D t).card := by
    dsimp only [box]; rw [product_inter_product,card_product]
  have capInter (F : V → Finset V) (s t : V) : (F s∩F t).card≤min (F s).card (F t).card :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have capacity := (card_le_card (union_subset (union_subset (inside p) (inside q))
    (union_subset (inside i) (inside j)))).trans budget
  change (leaves∪hubs).card≤20 at capacity
  have leafArea (z) (zm : z∈({p,q,i,j} : Finset V)) (hz : (L z).card+(D z).card=7) : (box z).card=12 := by
    have l := (lim z zm).1
    have d := (lim z zm).2
    rw [area]
    interval_cases k : (L z).card <;> omega
  have leafCount := card_union_add_card_inter (box p) (box q)
  rw [leafArea p (by simp) lp,leafArea q (by simp) lq,inter] at leafCount
  change leaves.card+x*y=12+12 at leafCount
  have leafLim : leaves.card≤20 := (card_le_card (subset_union_left ..)).trans capacity
  have xl := capInter L p q
  have yd := capInter D p q
  change x≤_ at xl
  change y≤_ at yd
  have size (F : V → Finset V) (s t : V) : (F s\F t).card=(F s).card-(F s∩F t).card := by
    have := card_sdiff_add_card_inter (F s) (F t); omega
  let corner (s t : V) := (L s\L t) ×ˢ (D s\D t)
  have overlap : leaves∩hubs⊆corner p q∪corner q p := by
    intro z zm
    obtain ⟨a,b⟩ := mem_inter.mp zm
    have exclusive (s t k : V) (ds : Disjoint (L t) (L k) ∧ Disjoint (D t) (D k))
        (h : z∈box s) (m : z∈box k) : z∈corner s t := by
      obtain ⟨lr,dr⟩ := mem_product.mp h
      obtain ⟨lk,dk⟩ := mem_product.mp m
      exact mem_product.mpr ⟨mem_sdiff.mpr ⟨lr,fun e => Finset.disjoint_left.mp ds.1 e lk⟩,
        mem_sdiff.mpr ⟨dr,fun e => Finset.disjoint_left.mp ds.2 e dk⟩⟩
    rcases mem_union.mp a with ap|aq <;> rcases mem_union.mp b with bi|bj
    · exact (Finset.disjoint_left.mp dpi.1 (mem_product.mp ap).1 (mem_product.mp bi).1).elim
    · exact mem_union_left _ (exclusive p q j dqj ap bj)
    · exact mem_union_right _ (exclusive q p i dpi aq bi)
    · exact (Finset.disjoint_left.mp dqj.1 (mem_product.mp aq).1 (mem_product.mp bj).1).elim
  have overlapCap := (card_le_card overlap).trans (card_union_le ..)
  dsimp only [corner] at overlapCap
  simp only [card_product,size,inter_comm (L q) (L p),inter_comm (D q) (D p)] at overlapCap
  change (leaves∩hubs).card≤((L p).card-x)*((D p).card-y)+((L q).card-x)*((D q).card-y) at overlapCap
  have hp := lim p (by simp)
  have hq := lim q (by simp)
  have hx : x≤4 := (le_trans xl (min_le_left ..)).trans hp.1
  have hy : y≤4 := (le_trans yd (min_le_left ..)).trans hp.2
  have dp : (D p).card=7-(L p).card := by omega
  have dq : (D q).card=7-(L q).card := by omega
  rw [dp,dq] at yd overlapCap
  have small := leaf_arithmetic ⟨(L p).card,by omega⟩ ⟨(L q).card,by omega⟩
    ⟨x,by omega⟩ ⟨y,by omega⟩ (by dsimp; omega) (by dsimp; omega) xl yd diff (by dsimp; omega)
  have total := card_union_add_card_inter leaves hubs
  have small' : x*y+((L p).card-x)*(7-(L p).card-y)+((L q).card-x)*(7-(L q).card-y)≤9 := small
  have maximum : hubs.card≤5 := by omega
  have ii := lim i (by simp)
  have jj := lim j (by simp)
  have di : (D i).card=5-(L i).card := by omega
  have dj : (D j).card=5-(L j).card := by omega
  have big := parent_arithmetic ⟨(L i).card,by omega⟩ ⟨(L j).card,by omega⟩
    (by dsimp; omega) (by dsimp; omega) balance.1 balance.2
  have hubCount := card_union_add_card_inter (box i) (box j)
  rw [area,area,inter] at hubCount
  have top := Nat.mul_le_mul (capInter L i j) (capInter D i j)
  change hubs.card+_= _ at hubCount
  rw [di,dj] at hubCount top
  dsimp only at big
  omega

-- Four triangle-free vertices spanning four edges are all of degree two.
private theorem square_regular (ht : G.CliqueFree 3) (S : Finset V) (size : S.card=4)
    (edges : (G.induce (S:Set V)).edgeFinset.card=4) : ∀ z∈S,n G S z=2 := by
  classical
  have volume : (∑ z∈S,n G S z)=8 := (FiveHighParts.induced_volume G S).trans (by rw [edges])
  have upper (z) (zs : z∈S) : n G S z≤2 := by
    by_contra! large
    let T := S.erase z
    have tc : T.card=3 := by rw [card_erase_of_mem zs,size]
    have sub : mask G S z⊆T := fun y ym => mem_erase.mpr ⟨fun h => by
      subst y; exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1), (mem_inter.mp ym).2⟩
    have eq : mask G S z=T := eq_of_subset_of_card_le sub (by change T.card≤n G S z; omega)
    have cnt : n G S z=3 := (congrArg card eq).trans tc
    have small (y) (ym : y∈T) : n G S y≤1 := by
      have inc : mask G S y⊆{z} := by
        intro t tm
        by_contra notin
        have tt : t∈T := mem_erase.mpr ⟨fun hz => notin (mem_singleton.mpr hz),(mem_inter.mp tm).2⟩
        rw [←eq] at ym tt
        exact neighbor_independent G ht z y t (mem_inter.mp ym).1 (mem_inter.mp tt).1
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1)
      change (mask G S y).card≤1
      simpa only [card_singleton] using card_le_card inc
    have lim := sum_le_sum (s:=T) small
    rw [sum_const,tc,Nat.nsmul_eq_mul] at lim
    have er := sum_erase_add (s:=S) (n G S) zs
    change (∑ y∈T,n G S y)+n G S z=_ at er
    omega
  intro z zm
  by_contra ne
  have strict := sum_lt_sum (s:=S) upper ⟨z,zm,lt_of_le_of_ne (upper z zm) ne⟩
  rw [volume,sum_const,size,Nat.nsmul_eq_mul] at strict
  omega

private theorem root_side (X Y R : Finset V) (yr : Disjoint Y R) (yc : Y.card=8)
    (cap : ∀ x,G.degree x≤8) (budget : (DenseThirteen.holes G X Y).card≤20) :
    score G X R≤20 := by
  rw [SixIsolateCut.holes_sum] at budget
  apply le_trans _ budget
  apply sum_le_sum
  intro x _
  have sum := mask_add G x Y R yr
  have lim := card_le_card (inter_subset_left : mask G (Y∪R) x⊆G.neighborFinset x)
  rw [G.card_neighborFinset_eq_degree] at lim
  change (mask G (Y∪R) x).card≤G.degree x at lim
  have split := card_sdiff_add_card_inter Y (G.neighborFinset x)
  rw [yc,inter_comm Y] at split
  change (Y\G.neighborFinset x).card+(mask G Y x).card=8 at split
  change (mask G R x).card≤_
  have := cap x
  omega

/-- A square with a leaf at each of two opposite vertices in the six-vertex,
six-edge residual forces a cut of the full graph with at most 17 deletions. -/
theorem opposite_parents_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    ∀ S⊆R,S.card=4 → (G.induce (S:Set V)).edgeFinset.card=4 →
    ∀ p q : V,p≠q → R\S={p,q} →
    ∀ i∈S,∀ j∈S,i≠j → ¬G.Adj i j →
    G.neighborFinset p∩R={i} → G.neighborFinset q∩R={j} →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six e S sub sc edges p q ne rest i im j jm ij no pi qj
  by_contra bad
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let H : Finset V := {i,j}
  let T := R\H
  let L := mask G A
  let D := mask G B
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have cardR := six
  change (A∪B)ᶜ.card=6 at cardR
  rw [card_compl,order,card_union_of_disjoint ab] at cardR
  have acap : A.card≤8 := by simpa [A] using cap u
  have bcap : B.card≤8 := by simpa [B] using cap v
  have ac : A.card=8 := by omega
  have bc : B.card=8 := by omega
  obtain ⟨budget,ctl⟩ := SixTailCut.attachment_budget G sat order mass cap uv six e bad
  change (DenseThirteen.holes G A B).card≤20 at budget
  have rev : (B∪A)ᶜ=R := by rw [union_comm]
  have other := (SixTailCut.attachment_budget G sat order mass cap uv.symm
    (by change (B∪A)ᶜ.card=6; rwa [rev]) (by
      change (G.induce (↑((B∪A)ᶜ : Finset V) : Set V)).edgeFinset.card=6
      rwa [rev]) bad).1
  have pp : p∈R\S := rest ▸ (by simp)
  have qq : q∈R\S := rest ▸ (by simp)
  have pm := (mem_sdiff.mp pp).1
  have qm := (mem_sdiff.mp qq).1
  have separate : Disjoint S ({p,q} : Finset V) := rest ▸ disjoint_sdiff
  have joined : S∪{p,q}=R := by rw [←rest,union_sdiff_of_subset sub]
  have ps : G.Adj p i := (G.mem_neighborFinset _ _).mp (mem_inter.mp
    (show i∈G.neighborFinset p∩R by rw [pi]; simp)).1
  have qs : G.Adj q j := (G.mem_neighborFinset _ _).mp (mem_inter.mp
    (show j∈G.neighborFinset q∩R by rw [qj]; simp)).1
  have sq := square_regular G sat.prop S sc edges
  have trim (a b x y : V) (my : G.neighborFinset b∩R={y}) (xr : x∈R)
      (xa : G.Adj a x) (xy : x≠y) : mask G {a,b} x={a} := by
    have xb : ¬G.Adj x b := fun h => xy (mem_singleton.mp (my ▸
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,xr⟩ : x∈G.neighborFinset b∩R)))
    ext z
    simp only [mask,mem_inter,G.mem_neighborFinset,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,rfl|rfl⟩
      · rfl
      · exact (xb h).elim
    · rintro rfl; exact ⟨xa.symm,Or.inl rfl⟩
  have degI := mask_add G i S {p,q} separate
  rw [joined,trim p q i j qj (sub im) ps ij,card_singleton] at degI
  have degJ := mask_add G j S {p,q} separate
  rw [joined,pair_comm p q,trim q p j i pi (sub jm) qs ij.symm,card_singleton] at degJ
  have twoI : (mask G S i).card=2 := sq i im
  have twoJ : (mask G S j).card=2 := sq j jm
  rw [twoI] at degI
  rw [twoJ] at degJ
  have extDeg (x) (xr : x∈R) : (L x).card+(D x).card+(G.neighborFinset x∩R).card=8 := (ctl x xr).2.2.2
  have ni := extDeg i (sub im)
  have nj := extDeg j (sub jm)
  have np := extDeg p pm
  have nq := extDeg q qm
  change (G.neighborFinset i∩R).card=2+1 at degI
  change (G.neighborFinset j∩R).card=2+1 at degJ
  rw [pi,card_singleton] at np
  rw [qj,card_singleton] at nq
  rw [degI] at ni
  rw [degJ] at nj
  have hsub : H⊆S := insert_subset im (singleton_subset_iff.mpr jm)
  have hR := hsub.trans sub
  have part : H∪T=R := union_sdiff_of_subset hR
  have ht : Disjoint H T := disjoint_sdiff
  have indepH : Independent G H := by
    intro x xm y ym
    simp only [H,mem_insert,mem_singleton] at xm ym
    rcases xm with rfl|rfl <;> rcases ym with rfl|rfl
    · exact G.loopless.irrefl _
    · exact no
    · exact fun h => no h.symm
    · exact G.loopless.irrefl _
  have squareSide : mask G S i=S\H := by
    apply eq_of_subset_of_card_le
    · intro z zm
      exact mem_sdiff.mpr ⟨(mem_inter.mp zm).2,fun zh => indepH i (by simp [H]) z zh
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1)⟩
    · rw [card_sdiff_of_subset hsub,sc,show H.card=2 from card_pair ij,twoI]
  have indepT : Independent G T := by
    have leaf (z y : V) (eq : G.neighborFinset z∩R={y}) (yh : y∈H) (t : V) (tm : t∈T) : ¬G.Adj z t := by
      intro h
      have sing : t∈G.neighborFinset z∩R := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,(mem_sdiff.mp tm).1⟩
      rw [eq,mem_singleton] at sing
      exact (mem_sdiff.mp tm).2 (sing ▸ yh)
    have casesT (x) (xm : x∈T) : x∈mask G S i ∨ x=p ∨ x=q := by
      have ax := (mem_sdiff.mp xm).1
      rw [←joined,mem_union,mem_insert,mem_singleton] at ax
      exact ax.imp (fun m => squareSide ▸ mem_sdiff.mpr ⟨m,(mem_sdiff.mp xm).2⟩) id
    intro x xm y ym h
    rcases casesT x xm with a|xp|xq
    · rcases casesT y ym with b|yp|yq
      · exact neighbor_independent G sat.prop i x y (mem_inter.mp a).1 (mem_inter.mp b).1 h
      · exact leaf p i pi (by simp [H]) x xm (yp ▸ h.symm)
      · exact leaf q j qj (by simp [H]) x xm (yq ▸ h.symm)
    · exact leaf p i pi (by simp [H]) y ym (xp ▸ h)
    · exact leaf q j qj (by simp [H]) y ym (xq ▸ h)
  have countH (X : Finset V) : score G X H=n G X i+n G X j := by
    rw [SixCycleCut.symmetry]
    simp only [SixCycleCut.score,H,sum_insert (show i∉({j}:Finset V) by simpa using ij),sum_singleton]
  have side (X Y : Finset V) (xy : Disjoint X Y) (partition : (X∪Y)ᶜ=R)
      (xc : Independent G X) (yc : Independent G Y) (total : score G X R≤20) :
      18+score G X H≤20+score G Y H := by
    have dis : Disjoint (X∪Y) (T∪H) := by rw [union_comm T H,part,←partition]; exact disjoint_compl_right
    have all : (X∪Y)∪(T∪H)=univ := by rw [union_comm T H,part,←partition,union_compl]
    have cut := SixCycleCut.cut_bound G X Y T H xy ht.symm dis all xc yc indepT indepH bad
    have split := sum_congr (s₁:=X) rfl fun x _ => mask_add G x H T ht
    rw [part,sum_add_distrib] at split
    change score G X R=score G X H+score G X T at split
    omega
  have free (k : V) : Independent G (G.neighborFinset k) := fun x xm y ym => neighbor_independent G sat.prop k x y xm ym
  have aSide := side A B ab rfl (free u) (free v) (root_side G A B R
    (disjoint_compl_right.mono_left (show B⊆A∪B from Finset.subset_union_right)) bc cap budget)
  have bSide := side B A ab.symm rev (free v) (free u) (root_side G B A R
    (disjoint_compl_right.mono_left (show A⊆A∪B from Finset.subset_union_left)) ac cap other)
  rw [countH,countH] at aSide bSide
  change 18+((L i).card+(L j).card)≤20+((D i).card+(D j).card) at aSide
  change 18+((D i).card+(D j).card)≤20+((L i).card+(L j).card) at bSide
  -- Saturation separates the two seven-element external neighbourhoods.
  have qi : q≠i := fun h => (mem_sdiff.mp qq).2 (h ▸ im)
  have qiNo : ¬G.Adj q i := fun h => ij (mem_singleton.mp (qj ▸
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,sub im⟩ : i∈G.neighborFinset q∩R)))
  obtain ⟨t,qt,it⟩ := SixCycleCut.nonedge_common G sat qi qiNo
  have tw : t∈A∪B := by
    by_contra missed
    have sing : t∈G.neighborFinset q∩R := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qt,mem_compl.mpr missed⟩
    rw [qj,mem_singleton] at sing
    exact no (sing ▸ it)
  have tp : ¬G.Adj p t := neighbor_independent G sat.prop i p t
    ((G.mem_neighborFinset _ _).mpr ps.symm) ((G.mem_neighborFinset _ _).mpr it)
  have overlapSub : (L p∩L q)∪(D p∩D q)⊆(mask G (A∪B) q).erase t := by
    intro z zm
    have lift (X : Finset V) (xs : X⊆A∪B) (m : z∈mask G X p∩mask G X q) :
        z∈(mask G (A∪B) q).erase t := by
      obtain ⟨pz,qz⟩ := mem_inter.mp m
      exact mem_erase.mpr ⟨fun h => tp (h ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp pz).1),
        mem_inter.mpr ⟨(mem_inter.mp qz).1,xs (mem_inter.mp qz).2⟩⟩
    exact (mem_union.mp zm).elim (lift A (subset_union_left ..)) (lift B (subset_union_right ..))
  have over := card_le_card overlapSub
  have lrd : Disjoint (L p∩L q) (D p∩D q) := ab.mono (inter_subset_left.trans inter_subset_right)
    (inter_subset_left.trans inter_subset_right)
  have witness : t∈mask G (A∪B) q := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qt,tw⟩
  rw [card_union_of_disjoint lrd,card_erase_of_mem witness,
    mask_add G q A B ab] at over
  change (L p∩L q).card+(D p∩D q).card≤(L q).card+(D q).card-1 at over
  apply packing L D (DenseThirteen.holes G A B) p q i j (SixIsolateCut.rect G sat.prop A B) budget
  · intro z zm
    have zr : z∈R := (insert_subset pm (insert_subset qm (insert_subset (sub im) (singleton_subset_iff.mpr (sub jm))))) zm
    exact ⟨(ctl z zr).2.1,(ctl z zr).2.2.1⟩
  · omega
  · omega
  · omega
  · omega
  · exact ⟨mask_disjoint G sat.prop A ps,mask_disjoint G sat.prop B ps⟩
  · exact ⟨mask_disjoint G sat.prop A qs,mask_disjoint G sat.prop B qs⟩
  · omega
  · constructor <;> omega

#print axioms opposite_parents_cut

/-- The only six-edge residual still compatible with failure of the cut
is a square with both leaves on one and the same vertex. -/
theorem common_parent_necessary (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ S⊆R,S.card=4 ∧ (G.induce (S:Set V)).edgeFinset.card=4 ∧
    ∃ p q : V,p≠q ∧ R\S={p,q} ∧
    ∃ i∈S,G.neighborFinset p∩R={i} ∧ G.neighborFinset q∩R={i} := by
  classical
  intro R six edges bad
  obtain ⟨S,sub,sc,es,p,q,pq,rest,_,i,im,j,jm,pi,qj,no⟩ :=
    SixTailCut.two_leaves_nonadjacent_support G sat order mass cap uv six edges bad
  have same : i=j := by
    by_contra ne
    exact bad (opposite_parents_cut G sat order mass cap uv six edges S sub sc es p q pq rest i im j jm ne no pi qj)
  exact ⟨S,sub,sc,es,p,q,pq,rest,i,im,pi,same ▸ qj⟩

#print axioms common_parent_necessary
end Erdos23AdjacentNine.OppositeLeaves
