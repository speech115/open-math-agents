import SixIsolateCut

/-! Two disjoint rectangles forced by adjacent residual vertices cannot
exhaust the missing pairs between the root neighbourhoods. This excludes
the square with a path of length two attached. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixTailCut
open private mask mask_disjoint mask_add from AdjacentNine
open private SixCycleCut.nonedge_common from SixCycleCut
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- A nonempty rectangle contained in two blocks separated on both
-- coordinates lies entirely in one of them.
omit [Fintype V] in
private theorem one_block {L D U U' T T' : Finset V} (ln : L.Nonempty) (dn : D.Nonempty)
    (rows : Disjoint U U') (cols : Disjoint T T')
    (sub : L ×ˢ D⊆(U ×ˢ T)∪(U' ×ˢ T')) : (L⊆U ∧ D⊆T) ∨ (L⊆U' ∧ D⊆T') := by
  obtain ⟨x,xm⟩ := ln
  obtain ⟨y,ym⟩ := dn
  have cover (a) (am : a∈L) (b) (bm : b∈D) : (a∈U ∧ b∈T) ∨ (a∈U' ∧ b∈T') :=
    (mem_union.mp (sub (mem_product.mpr ⟨am,bm⟩ : (a,b)∈L ×ˢ D))).imp mem_product.mp mem_product.mp
  rcases cover x xm y ym with h|h
  · exact Or.inl ⟨fun a am => ((cover a am y ym).resolve_right (fun p => Finset.disjoint_left.mp cols h.2 p.2)).1,
      fun b bm => ((cover x xm b bm).resolve_right (fun p => Finset.disjoint_left.mp rows h.1 p.1)).2⟩
  · exact Or.inr ⟨fun a am => ((cover a am y ym).resolve_left (fun p => Finset.disjoint_left.mp cols p.2 h.2)).1,
      fun b bm => ((cover x xm b bm).resolve_left (fun p => Finset.disjoint_left.mp rows p.1 h.1)).2⟩

-- Neighbours inside R use disjoint external sets of total size at
-- least ten. Both cannot fit into the neighbourhood of a single vertex.
private theorem different_blocks (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    (W R : Finset V) (sep : Disjoint W R) (whole : W∪R=univ) (six : R.card=6)
    (full : ∀ x∈R,G.degree x=8) {x y : V} (xm : x∈R) (ym : y∈R) (xy : G.Adj x y)
    (t : V) (left : mask G W x⊆mask G W t) (right : mask G W y⊆mask G W t) : False := by
  have extCount (i) (im : i∈R) : (mask G W i).card+(mask G R i).card=8 := by
    rw [←mask_add G i W R sep,whole]
    simpa [mask] using full i im
  have i := extCount x xm
  have j := extCount y ym
  have r := card_le_card (union_subset inter_subset_right inter_subset_right : mask G R x∪mask G R y⊆R)
  rw [card_union_of_disjoint (mask_disjoint G ht R xy),six] at r
  have w := card_le_card (union_subset left right)
  rw [card_union_of_disjoint (mask_disjoint G ht W xy)] at w
  have small := card_le_card (inter_subset_left : mask G W t⊆G.neighborFinset t)
  rw [G.card_neighborFinset_eq_degree] at small
  change (mask G W t).card≤G.degree t at small
  have := cap t
  omega

private theorem holes_not_covered (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (cap : ∀ x,G.degree x≤8) {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    let box (x : V) := mask G A x ×ˢ mask G B x
    R.card=6 → (∀ x∈R,G.degree x=8) →
    ∀ p∈R,∀ q∈R,G.Adj p q → (mask G R p).card+(mask G R q).card<6 →
      ¬DenseThirteen.holes G A B ⊆ box p∪box q := by
  classical
  intro A B W R box six full p pm q qm pq small covered
  have hits (x) (xm : x∈R) : (mask G A x).Nonempty ∧ (mask G B x).Nonempty := by
    have no : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [R,W,A,B] using xm
    have xu : u≠x := fun eq => no.2 (eq ▸ uv.symm)
    have xv : v≠x := fun eq => no.1 (eq ▸ uv)
    have one (r : V) (ne : r≠x) (abs : ¬G.Adj r x) : (mask G (G.neighborFinset r) x).Nonempty := by
      obtain ⟨a,ra,xa⟩ := SixCycleCut.nonedge_common G sat ne abs
      exact ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xa,(G.mem_neighborFinset _ _).mpr ra⟩⟩
    exact ⟨one u xu no.1,one v xv no.2⟩
  have classify (x) (xm : x∈R) : mask G W x⊆mask G W p ∨ mask G W x⊆mask G W q := by
    obtain ⟨a,b⟩ := hits x xm
    have h := one_block a b (mask_disjoint G sat.prop A pq) (mask_disjoint G sat.prop B pq)
      ((SixIsolateCut.rect G sat.prop A B x).trans covered)
    have combine (t) (h : mask G A x⊆mask G A t ∧ mask G B x⊆mask G B t) : mask G W x⊆mask G W t := by
      simpa only [W,mask,inter_union_distrib_left] using union_subset_union h.1 h.2
    exact h.imp (combine p) (combine q)
  have diff {a b : V} := different_blocks G sat.prop cap W R disjoint_compl_right (union_compl _) six full (x:=a) (y:=b)
  have missed : ∃ x∈R,¬G.Adj p x ∧ ¬G.Adj q x := by
    by_contra! all
    have sub : R⊆mask G R p∪mask G R q := by
      intro x xm
      by_cases e : G.Adj p x
      · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xm⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (all x xm e),xm⟩)
    have cnt := card_le_card sub
    rw [six,card_union_of_disjoint (mask_disjoint G sat.prop R pq)] at cnt
    omega
  obtain ⟨x,xm,px,qx⟩ := missed
  have conflict (a b : V) (bm : b∈R) (ab : G.Adj a b) (nx : ¬G.Adj b x)
      (inc : mask G W x⊆mask G W a) (types : ∀ t∈R,mask G W t⊆mask G W a ∨ mask G W t⊆mask G W b) :
      False := by
    have ne : b≠x := by
      rintro rfl
      obtain ⟨y,hy⟩ := (hits b xm).1
      have yb : y∈mask G W b := mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_union_left B (mem_inter.mp hy).2⟩
      exact Finset.disjoint_left.mp (mask_disjoint G sat.prop W ab) (inc yb) yb
    obtain ⟨t,bt,xt⟩ := SixCycleCut.nonedge_common G sat ne nx
    by_cases tw : t∈W
    · exact Finset.disjoint_left.mp (mask_disjoint G sat.prop W ab)
        (inc (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xt,tw⟩))
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr bt,tw⟩)
    · have tr : t∈R := mem_compl.mpr tw
      rcases types t tr with ta|tb
      · exact diff xm tr xt a inc ta
      · exact diff bm tr bt b (Subset.rfl) tb
  rcases classify x xm with a|b
  · exact conflict p q qm pq qx a classify
  · exact conflict q p pm pq.symm px b (fun t tr => (classify t tr).symm)

private theorem attachment_budget (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
      (DenseThirteen.holes G A B).card≤20 ∧ ∀ x∈R,G.degree x=8 ∧
      (mask G A x).card≤4 ∧ (mask G B x).card≤4 ∧
      (mask G A x).card+(mask G B x).card+(mask G R x).card=8 := by
  classical
  intro A B R six e bad
  have prop : ∃ c : V → Bool,∀ x∈R,∀ y∈R,G.Adj x y → c x≠c y := by
    by_contra h
    exact bad (SixFringe.six_edge_nonbipartite_cut G sat order mass cap uv six e h)
  have controls := SixSeven.bipartite_six_edge_obstruction G sat.prop cap uv six e prop bad
  constructor
  · have total := SixFringe.root_pair_accounting G sat.prop cap uv
    change (∑ x∈A,(B\G.neighborFinset x).card)+(∑ i∈R,(8-G.degree i))+G.edgeFinset.card+
      (G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at total
    have area : A.card*B.card≤8*8 := Nat.mul_le_mul (by simpa [A] using cap u) (by simpa [B] using cap v)
    rw [e,six] at total
    rw [SixIsolateCut.holes_sum]; omega
  · intro x xm
    obtain ⟨full,ha,hb⟩ := controls x xm
    refine ⟨full,ha,hb,?_⟩
    have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
    rw [←mask_add G x A B ab,←mask_add G x (A∪B) R disjoint_compl_right,
      show (A∪B)∪R=univ from union_compl _]
    simpa [mask] using full

/-- At six residual edges an edge whose endpoint degrees inside R sum
to at most three forces the global seventeen-edge cut. -/
theorem low_pair_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    ∀ p∈R,∀ q∈R,G.Adj p q →
    (G.neighborFinset p∩R).card+(G.neighborFinset q∩R).card≤3 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six e p pm q qm pq small
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let box (x : V) := mask G A x ×ˢ mask G B x
  by_contra bad
  obtain ⟨holes,controls⟩ := attachment_budget G sat order mass cap uv six e bad
  change (DenseThirteen.holes G A B).card≤20 at holes
  have full (x) (xm : x∈R) : G.degree x=8 := (controls x xm).1
  have score (x) (xm : x∈R) : 16≤(box x).card+4*(mask G R x).card := by
    have price (a b k : ℕ) (ea : a≤4) (eb : b≤4) (d : 8=a+b+k) : 16≤a*b+4*k := by
      interval_cases a <;> interval_cases b <;> omega
    rw [show (box x).card=(mask G A x).card*(mask G B x).card from card_product ..]
    exact price _ _ _ (controls x xm).2.1 (controls x xm).2.2.1 (controls x xm).2.2.2.symm
  have a := score p pm
  have b := score q qm
  change (mask G R p).card+(mask G R q).card≤3 at small
  have dis : Disjoint (box p) (box q) := Finset.disjoint_left.mpr fun x xp xq =>
    Finset.disjoint_left.mp (mask_disjoint G sat.prop A pq) (mem_product.mp xp).1 (mem_product.mp xq).1
  have card := card_union_of_disjoint dis
  have sub : box p∪box q⊆DenseThirteen.holes G A B :=
    union_subset (SixIsolateCut.rect G sat.prop A B p) (SixIsolateCut.rect G sat.prop A B q)
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact holes_not_covered G sat cap uv six full p pm q qm pq (by change (mask G R p).card+(mask G R q).card<6; omega) eq.ge

#print axioms low_pair_cut

/-- In any surviving six-edge residual, the two vertices off a square
are nonadjacent leaves attached directly to the square. -/
theorem two_leaves_necessary (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ S⊆R,S.card=4 ∧ (G.induce (S:Set V)).edgeFinset.card=4 ∧
    ∃ p q : V,p≠q ∧ R\S={p,q} ∧ ¬G.Adj p q ∧
      (G.neighborFinset p∩S).card=1 ∧ (G.neighborFinset q∩S).card=1 := by
  classical
  intro R six e bad
  obtain ⟨S,sub,sc,edges,p,q,ne,rest,h⟩ :=
    SixIsolateCut.six_edge_square_attachments G sat order mass cap uv six e bad
  refine ⟨S,sub,sc,edges,p,q,ne,rest,?_⟩
  rcases h with ⟨adj,sum⟩|second
  · have join : S∪{p,q}=R := by rw [←rest,union_sdiff_of_subset sub]
    have sep : Disjoint S {p,q} := by rw [←rest]; exact disjoint_sdiff
    have pm : p∈R := join ▸ mem_union_right S (by simp)
    have qm : q∈R := join ▸ mem_union_right S (by simp)
    have one (x y : V) (xy : G.Adj x y) : (mask G {x,y} x).card=1 := by
      have eq : mask G {x,y} x={y} := by ext a; simp [mask,xy]
      rw [eq,card_singleton]
    have pro := mask_add G p S {p,q} sep
    have qro := mask_add G q S {p,q} sep
    rw [join,one p q adj] at pro
    rw [join,pair_comm p q,one q p adj.symm] at qro
    change (mask G S p).card+(mask G S q).card=1 at sum
    exact (bad (low_pair_cut G sat order mass cap uv six e p pm q qm adj (by
      change (mask G R p).card+(mask G R q).card≤3; omega))).elim
  · exact second

#print axioms two_leaves_necessary

/-- Two residual leaves with adjacent parents force a cut. This rules
out attachment to adjacent square vertices. -/
theorem adjacent_leaf_parents_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    ∀ p∈R,∀ q∈R,∀ i∈R,∀ j∈R,G.Adj p i → G.Adj i j → G.Adj j q →
    (G.neighborFinset p∩R).card=1 → (G.neighborFinset q∩R).card=1 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six e p pm q qm i im j jm pi ij jq pd qd
  by_contra bad
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let W := A∪B
  let C := W\{u,v}
  let N (x : V) := mask G W x
  let L (x : V) := mask G A x
  let D (x : V) := mask G B x
  let box (x : V) := L x ×ˢ D x
  obtain ⟨holes,ctl⟩ := attachment_budget G sat order mass cap uv six e bad
  change (DenseThirteen.holes G A B).card≤20 at holes
  have deg (x) (xm : x∈R) := (ctl x xm).2.2.2
  have split (x) : N x=L x∪D x := inter_union_distrib_left ..
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have counts (x) : (N x).card=(L x).card+(D x).card := mask_add G x A B ab
  have hits (x) (xm : x∈R) : (N x).card+(G.neighborFinset x∩R).card=8 := by
    rw [counts]; exact deg x xm
  have leaf (x) (xm : x∈R) (one : (G.neighborFinset x∩R).card=1) : (box x).card=12 := by
    have h := hits x xm
    rw [counts,one] at h
    have num (a b : ℕ) (ha : a≤4) (hb : b≤4) (t : a+b+1=8) : a*b=12 := by interval_cases a <;> omega
    exact (card_product ..).trans (num _ _ (ctl x xm).2.1 (ctl x xm).2.2.1 h)
  have csize : C.card≤14 := by
    have w : W.card≤16 := by
      have a : A.card≤8 := by simpa [A] using cap u
      have b : B.card≤8 := by simpa [B] using cap v
      change (A∪B).card≤16; rw [card_union_of_disjoint ab]; omega
    have roots : ({u,v} : Finset V)⊆W := insert_subset (mem_union_right A ((G.mem_neighborFinset _ _).mpr uv.symm))
      (singleton_subset_iff.mpr (mem_union_left B ((G.mem_neighborFinset _ _).mpr uv)))
    dsimp only [C]; rw [card_sdiff_of_subset roots,card_pair uv.ne]; omega
  have central (x) (xm : x∈R) : N x⊆C := by
    have ax : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [R] using xm
    intro y ym
    refine mem_sdiff.mpr ⟨(mem_inter.mp ym).2,?_⟩
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact ax.1 adj.symm
    · exact ax.2 adj.symm
  let U := N p∩N q
  have overlaps : Disjoint (N i∪N j) U := disjoint_union_left.mpr
    ⟨(mask_disjoint G sat.prop W pi.symm).mono_right inter_subset_left,
      (mask_disjoint G sat.prop W jq).mono_right inter_subset_right⟩
  have total := (card_le_card (union_subset (union_subset (central i im) (central j jm))
    (inter_subset_left.trans (central p pm)) : (N i∪N j)∪U⊆C)).trans csize
  rw [card_union_of_disjoint overlaps,card_union_of_disjoint (mask_disjoint G sat.prop W ij)] at total
  have di := hits i im
  have dj := hits j jm
  change (N i).card+(N j).card+U.card≤14 at total
  have room := card_le_card (union_subset inter_subset_right inter_subset_right : mask G R i∪mask G R j⊆R)
  rw [card_union_of_disjoint (mask_disjoint G sat.prop R ij),six] at room
  change (G.neighborFinset i∩R).card+(G.neighborFinset j∩R).card≤6 at room
  have ten : 10≤(N i).card+(N j).card := by omega
  have four : U.card≤4 := by omega
  let XL := L p∩L q
  let XD := D p∩D q
  have united : XL∪XD⊆U := by
    intro x xm
    rcases mem_union.mp xm with xL|xD
    · exact mem_inter.mpr ⟨(split p) ▸ mem_union_left _ (mem_inter.mp xL).1,(split q) ▸ mem_union_left _ (mem_inter.mp xL).2⟩
    · exact mem_inter.mpr ⟨(split p) ▸ mem_union_right _ (mem_inter.mp xD).1,(split q) ▸ mem_union_right _ (mem_inter.mp xD).2⟩
  have size := card_le_card united
  have dis : Disjoint XL XD := ab.mono (inter_subset_left.trans inter_subset_right) (inter_subset_left.trans inter_subset_right)
  rw [card_union_of_disjoint dis] at size
  have intersection : (box p∩box q).card=XL.card*XD.card := by
    dsimp only [box,XL,XD]; rw [product_inter_product,card_product]
  have sub := union_subset (SixIsolateCut.rect G sat.prop A B p) (SixIsolateCut.rect G sat.prop A B q)
  change box p∪box q⊆DenseThirteen.holes G A B at sub
  have lim := (card_le_card sub).trans holes
  have area := card_union_add_card_inter (box p) (box q)
  rw [leaf p pm pd,leaf q qm qd,intersection] at area
  have tight (a b : ℕ) (s : a+b≤4) (h : 4≤a*b) : a=2 ∧ b=2 := by
    have : a≤4 := by omega
    interval_cases a <;> omega
  obtain ⟨two,other⟩ := tight XL.card XD.card (by omega) (by omega)
  rw [two,other] at area size
  have eq := eq_of_subset_of_card_le sub (by omega)
  have obstruct (t a b : V) (tm : t∈R) (atEdge : G.Adj a t) (low : 5≤(N t).card)
      (ub : (N b).card=7) (ua : U⊆N a) (un : U⊆N b) (cover : DenseThirteen.holes G A B⊆box a∪box b) : False := by
    have inside : box t⊆box b := by
      intro xy h
      have m := cover (SixIsolateCut.rect G sat.prop A B t h)
      exact (mem_union.mp m).resolve_left (fun e => Finset.disjoint_left.mp (mask_disjoint G sat.prop A atEdge)
        (mem_product.mp e).1 (mem_product.mp h).1)
    have count := counts t
    have lmax : (L t).card≤4 := (ctl t tm).2.1
    have dmax : (D t).card≤4 := (ctl t tm).2.2.1
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<(L t).card by omega)
    obtain ⟨y,ym⟩ := card_pos.mp (show 0<(D t).card by omega)
    have ls : L t⊆L b := fun z zm => (mem_product.mp (inside (mem_product.mpr ⟨zm,ym⟩ : (z,y)∈box t))).1
    have ds : D t⊆D b := fun z zm => (mem_product.mp (inside (mem_product.mpr ⟨xm,zm⟩ : (x,z)∈box t))).2
    have ns : N t⊆N b := by rw [split,split]; exact union_subset_union ls ds
    have finalCount := card_le_card (union_subset ns un)
    rw [card_union_of_disjoint ((mask_disjoint G sat.prop W atEdge.symm).mono_right ua)] at finalCount
    change (N t).card+U.card≤(N b).card at finalCount
    omega
  by_cases hi : 5≤(N i).card
  · exact obstruct i p q im pi hi (by have := hits q qm; omega) inter_subset_left inter_subset_right eq.ge
  · exact obstruct j q p jm jq.symm (by omega) (by have := hits p pm; omega) inter_subset_right inter_subset_left
      (by rw [union_comm]; exact eq.ge)

#print axioms adjacent_leaf_parents_cut

/-- In an obstruction the two attachment vertices on the square either
coincide or are opposite on the square. -/
theorem two_leaves_nonadjacent_support (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ S⊆R,S.card=4 ∧ (G.induce (S:Set V)).edgeFinset.card=4 ∧
    ∃ p q : V,p≠q ∧ R\S={p,q} ∧ ¬G.Adj p q ∧
    ∃ i∈S,∃ j∈S,G.neighborFinset p∩R={i} ∧ G.neighborFinset q∩R={j} ∧ ¬G.Adj i j := by
  classical
  intro R six e bad
  obtain ⟨S,sub,sc,edges,p,q,ne,rest,nopq,pc,qc⟩ := two_leaves_necessary G sat order mass cap uv six e bad
  have join : S∪{p,q}=R := by rw [←rest,union_sdiff_of_subset sub]
  have pm : p∈R := join ▸ mem_union_right S (by simp)
  have qm : q∈R := join ▸ mem_union_right S (by simp)
  have trim (x y : V) (h : R=S∪{x,y}) (no : ¬G.Adj x y) : G.neighborFinset x∩R=G.neighborFinset x∩S := by
    ext a
    by_cases ax : a=x
    · subst a; simp
    by_cases ay : a=y
    · subst a; simp [no]
    · simp [h,ay]
  have ptr := trim p q join.symm nopq
  have qtr := trim q p (by rw [pair_comm q p]; exact join.symm) (fun a => nopq a.symm)
  obtain ⟨i,ip⟩ := card_eq_one.mp pc
  obtain ⟨j,jq⟩ := card_eq_one.mp qc
  have im : i∈G.neighborFinset p∩S := by rw [ip]; simp
  have jm : j∈G.neighborFinset q∩S := by rw [jq]; simp
  refine ⟨S,sub,sc,edges,p,q,ne,rest,nopq,i,(mem_inter.mp im).2,j,(mem_inter.mp jm).2,ptr.trans ip,qtr.trans jq,?_⟩
  intro ij
  exact bad (adjacent_leaf_parents_cut G sat order mass cap uv six e p pm q qm
    i (sub (mem_inter.mp im).2) j (sub (mem_inter.mp jm).2) ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
    ij ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm (by rwa [ptr]) (by rwa [qtr]))

#print axioms two_leaves_nonadjacent_support
end Erdos23AdjacentNine.SixTailCut
