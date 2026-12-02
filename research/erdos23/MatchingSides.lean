import MatchingFrame

/-! Two disjoint residual edges, one with both endpoints of degree eight. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MatchingSides
open private mask mask_add mask_disjoint FiveHighParts.induced_volume from AdjacentNine
open private HubStar.root_sizes from HubStar
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
open private PathDeficit.extend from PathDeficit
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- n is the smaller attachment size of the full edge. The two extra
-- rectangles count the holes forced inside its uncovered large square.
private theorem prices (n a b c d x y z w D : ℕ) (small : n≤3)
    (al : a+c≤7) (bl : b+d≤7) (deficient : a+b+c+d≤13)
    (budget : 14≤a+b+c+d+D)
    (xa : x≤a) (yb : y≤b) (zc : z≤c) (wd : w≤d)
    (left : a+c≤x+z+n) (right : b+d≤y+w+n)
    (holes : 2*n*(7-n)+x*y+z*w+D≤24) :
    2*n+min (a+d) (b+c)≤8 := by
  have half : min (a+d) (b+c)≤6 := by omega
  interval_cases n
  · omega
  · omega
  · norm_num at holes
    by_cases hx : x=0
    · have hw : w=0 := by
        by_contra ne
        have := Nat.le_mul_of_pos_right z (Nat.pos_of_ne_zero ne)
        omega
      omega
    · have hz : z=0 := by
        by_contra ne
        have := Nat.le_mul_of_pos_left y (Nat.pos_of_ne_zero hx)
        have := Nat.le_mul_of_pos_left w (Nat.pos_of_ne_zero ne)
        omega
      have hy : y=0 := by
        by_contra ne
        have := Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero ne)
        omega
      omega
  · norm_num at holes
    omega

omit [Fintype V] in
private theorem outside (S L X Z : Finset V) (l : L⊆S) (xs : X⊆S) (zs : Z⊆S)
    (dis : Disjoint X Z) :
    X.card+Z.card≤(L∩X).card+(L∩Z).card+(S.card-L.card) := by
  have cover : (X\L)∪(Z\L)⊆S\L := union_subset (fun _ m => mem_sdiff.mpr ⟨xs (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩) (fun _ m => mem_sdiff.mpr ⟨zs (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩)
  have bound := card_le_card cover
  rw [card_union_of_disjoint (dis.mono sdiff_subset sdiff_subset),card_sdiff_of_subset l] at bound
  have h := card_sdiff_add_card_inter X L
  have k := card_sdiff_add_card_inter Z L
  rw [inter_comm X L] at h
  rw [inter_comm Z L] at k
  omega

private theorem rectangles (ht : G.CliqueFree 3) (A B : Finset V) {p q s t : V}
    (pq : G.Adj p q) (st : G.Adj s t) :
    let L := mask G A
    let T := mask G B
    (L p).card*(T p).card+(L q).card*(T q).card+
      ((L q∩L s).card*(T p∩T s).card+(L q∩L t).card*(T p∩T t).card)
      ≤ (DenseThirteen.holes G A B).card := by
  classical
  intro L T
  let P := L p ×ˢ T p
  let Q := L q ×ˢ T q
  let U (i : V) := (L q∩L i) ×ˢ (T p∩T i)
  have lp : Disjoint (L p) (L q) := mask_disjoint G ht A pq
  have tp : Disjoint (T p) (T q) := mask_disjoint G ht B pq
  have dpq : Disjoint P Q := disjoint_product.mpr (.inl lp)
  have pu (i) : Disjoint P (U i) := disjoint_product.mpr (.inl (lp.mono_right inter_subset_left))
  have qu (i) : Disjoint Q (U i) := disjoint_product.mpr (.inr (tp.symm.mono_right inter_subset_left))
  have du : Disjoint (U s) (U t) := disjoint_product.mpr (.inl ((mask_disjoint G ht A st).mono inter_subset_right inter_subset_right))
  have sep : Disjoint (P∪Q) (U s∪U t) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨pu s,pu t⟩,disjoint_union_right.mpr ⟨qu s,qu t⟩⟩
  have us (i) : U i⊆DenseThirteen.holes G A B :=
    (product_subset_product inter_subset_right inter_subset_right).trans (SixIsolateCut.rect G ht A B i)
  have sub : (P∪Q)∪(U s∪U t)⊆DenseThirteen.holes G A B := union_subset
    (union_subset (SixIsolateCut.rect G ht A B p) (SixIsolateCut.rect G ht A B q)) (union_subset (us s) (us t))
  simpa only [card_union_of_disjoint sep,card_union_of_disjoint dpq,card_union_of_disjoint du,P,Q,U,card_product] using card_le_card sub

private theorem attachment_price (ht : G.CliqueFree 3) (A B S K : Finset V) (D : ℕ)
    (holes : (DenseThirteen.holes G A B).card+D≤24) (hs : S.card=7) (hk : K.card=7)
    {p q s t : V} (pq : G.Adj p q) (st : G.Adj s t) :
    let L := mask G A
    let T := mask G B
    let l := fun x => (L x).card
    let r := fun x => (T x).card
    (∀ x,x=p ∨ x=q ∨ x=s ∨ x=t → L x⊆S ∧ T x⊆K) →
    l p+r p=7 → l q+r q=7 →
    l s+r s+l t+r t≤13 → 14≤l s+r s+l t+r t+D →
    min (l p+r q) (r p+l q)+min (l s+r t) (r s+l t)≤8 := by
  classical
  intro L T l r sub hp hq low budget
  have inside (x y : V) (e : G.Adj x y) (lx : L x⊆S) (ly : L y⊆S)
      (rx : T x⊆K) (ry : T y⊆K) : l x+l y≤7 ∧ r x+r y≤7 := by
    have a := card_le_card (union_subset lx ly)
    have b := card_le_card (union_subset rx ry)
    rw [card_union_of_disjoint (mask_disjoint G ht A e),hs] at a
    rw [card_union_of_disjoint (mask_disjoint G ht B e),hk] at b
    exact ⟨a,b⟩
  have ps := sub p (.inl rfl)
  have qs := sub q (.inr (.inl rfl))
  have ss := sub s (.inr (.inr (.inl rfl)))
  have ts := sub t (.inr (.inr (.inr rfl)))
  obtain ⟨al,bl⟩ := inside s t st ss.1 ts.1 ss.2 ts.2
  have oriented (i j : V) (e : G.Adj i j) (isub : L i⊆S ∧ T i⊆K) (jsub : L j⊆S ∧ T j⊆K)
      (hi : l i+r i=7) (hj : l j+r j=7) (sm : l i≤l j) :
      l i+r j+min (l s+r t) (r s+l t)≤8 := by
    obtain ⟨ls,rs⟩ := inside i j e isub.1 jsub.1 isub.2 jsub.2
    have eqr : r j=l i := by omega
    have eql : l j=7-l i := by omega
    have eqi : r i=7-l i := by omega
    have h := rectangles G ht A B e st
    change l i*r i+l j*r j+((L j∩L s).card*(T i∩T s).card+(L j∩L t).card*(T i∩T t).card)≤_ at h
    rw [eqr,eql,eqi,Nat.mul_comm (7-l i) (l i)] at h
    have lh := outside S (L j) (L s) (L t) jsub.1 ss.1 ts.1 (mask_disjoint G ht A st)
    have rh := outside K (T i) (T s) (T t) isub.2 ss.2 ts.2 (mask_disjoint G ht B st)
    rw [hs,show (L j).card=7-l i from eql] at lh
    rw [hk,show (T i).card=7-l i from eqi] at rh
    have small : l i≤3 := by omega
    have cancel : 7-(7-l i)=l i := by omega
    rw [cancel] at lh rh
    have bound := prices (l i) (l s) (r s) (l t) (r t)
      (L j∩L s).card (T i∩T s).card (L j∩L t).card (T i∩T t).card D small al bl low budget
      (card_le_card inter_subset_right) (card_le_card inter_subset_right)
      (card_le_card inter_subset_right) (card_le_card inter_subset_right) lh rh (by
        rw [Nat.mul_assoc,two_mul]; omega)
    omega
  rcases le_total (l p) (l q) with sm|sm
  · have h := oriented p q pq ps qs hp hq sm
    omega
  · have h := oriented q p pq.symm qs ps hq hp sm
    omega

/-- If either of the two disjoint residual edges has degree eight at both
ends, deleting at most sixteen edges makes the graph bipartite. -/
theorem full_edge_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    (∀ t∈R,(G.neighborFinset t∩R).card≤1) →
    (∃ a∈R,∃ b∈R,G.Adj a b ∧ G.degree a=8 ∧ G.degree b=8) →
    ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro R six two sparse ⟨a,ar,b,br,ab,da,db⟩
  let N (t : V) := G.neighborFinset t∩R
  let F := R.filter fun t => (N t).card=1
  have fr : F⊆R := filter_subset ..
  have four : F.card=4 := by
    have vol := FiveHighParts.induced_volume G R
    change (∑ t∈R,(N t).card)=2*(G.induce (R:Set V)).edgeFinset.card at vol
    rw [two] at vol
    have row (t : V) (tm : t∈R) : (N t).card=(if (N t).card=1 then 1 else 0) := by
      have bound := sparse t tm; change (N t).card≤1 at bound
      split <;> omega
    rw [sum_congr rfl row,sum_boole] at vol
    exact vol
  have mate (a : V) (am : a∈F) : ∃ b∈F,G.Adj a b := by
    obtain ⟨b,bm⟩ := card_pos.mp (show 0<(N a).card by rw [(mem_filter.mp am).2]; decide)
    obtain ⟨e,br⟩ := mem_inter.mp bm
    have ab := (G.mem_neighborFinset _ _).mp e
    have pos := card_pos.mpr (show (N b).Nonempty from ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,fr am⟩⟩)
    have lim := sparse b br
    change (N b).card≤1 at lim
    exact ⟨b,mem_filter.mpr ⟨br,by omega⟩,ab⟩
  have unique (a b t : V) (ar : a∈R) (br : b∈R) (tr : t∈R) (ab : G.Adj a b) (at' : G.Adj a t) : t=b := by
    have sub : {b}⊆N a := singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,br⟩)
    have eq : {b}=N a := eq_of_subset_of_card_le sub (by rw [card_singleton]; exact sparse a ar)
    exact mem_singleton.mp (eq.symm ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr at',tr⟩ : t∈G.neighborFinset a∩R))
  have active (x y : V) (xr : x∈R) (yr : y∈R) (xy : G.Adj x y) : x∈F := by
    have pos := card_pos.mpr (show (N x).Nonempty from ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,yr⟩⟩)
    have one : (N x).card≤1 := sparse x xr
    exact mem_filter.mpr ⟨xr,by omega⟩
  have af := active a b ar br ab
  have bf := active b a br ar ab.symm
  let T := F\{a,b}
  have tc : T.card=2 := by
    rw [show T=F\{a,b} from rfl,card_sdiff_of_subset (insert_subset af (singleton_subset_iff.mpr bf)),card_pair ab.ne,four]
  obtain ⟨k,l,kl,teq⟩ := card_eq_two.mp tc
  have kt : k∈T := teq ▸ mem_insert_self _ _
  have lt : l∈T := teq ▸ mem_insert_of_mem (mem_singleton_self _)
  have kf := (mem_sdiff.mp kt).1
  have lf := (mem_sdiff.mp lt).1
  have off (x : V) (xm : x∈T) : x≠a ∧ x≠b := by simpa [T] using (mem_sdiff.mp xm).2
  have edge : G.Adj k l := by
    obtain ⟨t,tf,adj⟩ := mate k kf
    have ta : t≠a := by intro eq; subst t; exact (off _ kt).2 (unique a b k (fr af) (fr bf) (fr kf) ab adj.symm)
    have tb : t≠b := by intro eq; subst t; exact (off _ kt).1 (unique b a k (fr bf) (fr af) (fr kf) ab.symm adj.symm)
    have tm : t∈T := mem_sdiff.mpr ⟨tf,by simp [ta,tb]⟩
    rw [teq] at tm
    rcases mem_insert.mp tm with eq|eq
    · exact (adj.ne eq.symm).elim
    · exact (mem_singleton.mp eq) ▸ adj
  let Z := R\F
  have zc : Z.card=2 := by rw [show Z=R\F from rfl,card_sdiff_of_subset fr,six,four]
  have classify (x : V) (xm : x∈F) : x=a ∨ x=b ∨ x=k ∨ x=l := by
    by_cases aa : x=a
    · exact .inl aa
    by_cases bb : x=b
    · exact .inr (.inl bb)
    have m : x∈T := mem_sdiff.mpr ⟨xm,by simp [aa,bb]⟩
    rw [teq] at m
    exact .inr (.inr (by simpa using m))
  by_cases full : G.degree k=8 ∧ G.degree l=8
  · obtain ⟨c,h⟩ := MatchingFrame.two_disjoint_edges_cut G ht order mass cap uv six two sparse (by
      intro x xr y yr e
      rcases classify x (active x y xr yr e) with rfl|rfl|rfl|rfl
      exacts [da,db,full.1,full.2])
    exact ⟨c,h.trans (by decide)⟩
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let L := mask G A
  let P := mask G B
  let D := ∑ x∈R,(8-G.degree x)
  have sep : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G ht univ uv
  have row (x : V) : (L x).card+(P x).card+(N x).card=G.degree x := by
    rw [←mask_add G x A B sep]
    change (mask G (A∪B) x).card+(mask G R x).card=_
    rw [←mask_add G x (A∪B) R disjoint_compl_right,show A∪B∪R=univ from union_compl _]
    simp [mask]
  have ak := cap k
  have al := cap l
  have one (x : V) (xm : x∈F) : (N x).card=1 := (mem_filter.mp xm).2
  have ra := row a
  have rb := row b
  have rk := row k
  have rl := row l
  rw [one a af,da] at ra
  rw [one b bf,db] at rb
  rw [one k kf] at rk
  rw [one l lf] at rl
  have sd : (8-G.degree k)+(8-G.degree l)≤D := by
    have sub : {k,l}⊆R := insert_subset (fr kf) (singleton_subset_iff.mpr (fr lf))
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun x => 8-G.degree x) sub (fun _ _ _ => Nat.zero_le _)
    simpa [kl,D] using h
  obtain ⟨du,dv⟩ := HubStar.root_sizes G ht order cap uv six
  have ca : A.card=8 := (G.card_neighborFinset_eq_degree u).trans du
  have cb : B.card=8 := (G.card_neighborFinset_eq_degree v).trans dv
  have budget := SixFringe.root_pair_accounting G ht cap uv
  change (∑ x∈A,(B\G.neighborFinset x).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=
    A.card*B.card+8*R.card at budget
  rw [←SixIsolateCut.holes_sum,ca,cb,six,two,mass] at budget
  have av : v∈A := (G.mem_neighborFinset _ _).mpr uv
  have bu : u∈B := (G.mem_neighborFinset _ _).mpr uv.symm
  have support (x : V) (xr : x∈R) : L x⊆A.erase v ∧ P x⊆B.erase u := by
    obtain ⟨ux,vx⟩ : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [R] using xr
    exact ⟨fun y m => mem_erase.mpr ⟨fun eq => vx ((eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1 : G.Adj x v).symm),(mem_inter.mp m).2⟩,
      fun y m => mem_erase.mpr ⟨fun eq => ux ((eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1 : G.Adj x u).symm),(mem_inter.mp m).2⟩⟩
  have price := attachment_price G ht A B (A.erase v) (B.erase u) D (by omega)
    (by rw [card_erase_of_mem av,ca]) (by rw [card_erase_of_mem bu,cb]) ab edge
    (fun x h => support x (by rcases h with rfl|rfl|rfl|rfl; exacts [ar,br,fr kf,fr lf]))
    (by change (L a).card+(P a).card=7; omega) (by change (L b).card+(P b).card=7; omega)
    (by change (L k).card+(P k).card+(L l).card+(P l).card≤13; omega)
    (by change 14≤(L k).card+(P k).card+(L l).card+(P l).card+D; omega)
  let cost (x : V) (side : Bool) := if side then (L x).card else (P x).card
  let orient (x y : V) := decide ((L x).card+(P y).card≤(P x).card+(L y).card)
  have cheap (x y : V) : cost x (orient x y)+cost y (!orient x y)=
      min ((L x).card+(P y).card) ((P x).card+(L y).card) := by
    by_cases le : (L x).card+(P y).card≤(P x).card+(L y).card
    · simp [cost,orient,le]
    · simp [cost,orient,le,min_eq_right (Nat.le_of_not_ge le)]
  let g (x : V) := if x=a then orient a b else if x=b then !orient a b else
    if x=k then orient k l else if x=l then !orient k l else decide ((L x).card≤(P x).card)
  have ga : g a=orient a b := by simp [g]
  have gb : g b=(!orient a b) := by simp [g,ab.ne.symm]
  have gk : g k=orient k l := by simp [g,(off _ kt).1,(off _ kt).2]
  have gl : g l=(!orient k l) := by simp [g,(off _ lt).1,(off _ lt).2,kl.symm]
  have proper (x : V) (xm : x∈R) (y : V) (ym : y∈R) (e : G.Adj x y) : g x≠g y := by
    rcases classify x (active x y xm ym e) with eq|eq|eq|eq <;> subst x
    · rw [unique a b y ar br ym ab e,ga,gb]; simp
    · rw [unique b a y br ar ym ab.symm e,ga,gb]; simp
    · rw [unique k l y (fr kf) (fr lf) ym edge e,gk,gl]; simp
    · rw [unique l k y (fr lf) (fr kf) ym edge.symm e,gk,gl]; simp
  have zero : lossOn G R g=0 := sum_eq_zero fun x xm =>
    sum_eq_zero fun y ym => if_neg (fun h => proper x xm y ym h.1 h.2)
  let C (x : V) := cost x (g x)
  have fsum : (∑ x∈F,C x)≤8 := by
    have sub : {a,b}⊆F := insert_subset af (singleton_subset_iff.mpr bf)
    have split := sum_sdiff sub (f:=C)
    change (∑ x∈T,C x)+(∑ x∈({a,b}:Finset V),C x)=_ at split
    rw [teq] at split
    simp only [sum_insert (by simpa using kl : k∉({l}:Finset V)),sum_singleton,
      sum_insert (by simpa using ab.ne : a∉({b}:Finset V)),C,ga,gb,gk,gl,cheap] at split
    change min ((L a).card+(P b).card) ((P a).card+(L b).card)+
      min ((L k).card+(P l).card) ((P k).card+(L l).card)≤8 at price
    change (∑ x∈F,cost x (g x))≤8
    omega
  have iso (x : V) (xm : x∈Z) : C x≤4 := by
    have nf := (mem_sdiff.mp xm).2
    have no (y : V) (yf : y∈F) : x≠y := fun eq => nf (eq ▸ yf)
    have gx : g x=decide ((L x).card≤(P x).card) := by simp [g,no a af,no b bf,no k kf,no l lf]
    have rr := row x
    have cc := cap x
    change cost x (g x)≤4
    rw [gx]
    by_cases le : (L x).card≤(P x).card <;> simp [cost,le] <;> omega
  have zsum := sum_le_sum (s:=Z) (g:=fun _ => 4) iso
  rw [sum_const,zc,Nat.nsmul_eq_mul] at zsum
  have whole := sum_sdiff fr (f:=C)
  change (∑ x∈Z,C x)+(∑ x∈F,C x)=∑ x∈R,C x at whole
  obtain ⟨c,h⟩ := PathDeficit.extend G ht uv g
  change lossOn G univ c=lossOn G R g+2*(∑ x∈R,C x) at h
  rw [zero] at h
  exact ⟨c,by omega⟩

#print axioms full_edge_cut

/-- Every residual edge in the two-edge matching case of a counterexample
has an endpoint of degree at most seven in the original graph. -/
theorem every_edge_needs_deficit (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → 2≤(G.induce (R:Set V)).edgeFinset.card →
    (∀ t∈R,(G.neighborFinset t∩R).card≤1) →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ x∈R,∀ y∈R,G.Adj x y → G.degree x≤7 ∨ G.degree y≤7 := by
  classical
  intro R six lo sparse bad x xr y yr xy
  have hi := ClawCut.at_most_two_residual_edges G sat order mass cap uv six bad
  by_contra! no
  have dx := cap x
  have dy := cap y
  obtain ⟨c,h⟩ := full_edge_cut G sat.prop order mass cap uv six (Nat.le_antisymm hi lo) sparse
    ⟨x,xr,y,yr,xy,by omega,by omega⟩
  exact bad ⟨c,h.trans (by decide)⟩

#print axioms every_edge_needs_deficit
end Erdos23AdjacentNine.MatchingSides
