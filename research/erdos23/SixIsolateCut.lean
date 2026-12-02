import SixCycleCut

/-! An isolated vertex in a six-edge, six-vertex residual forces a
complete bipartite graph on the remaining five vertices. Its two
centres and the isolate need too many missing cross edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixIsolateCut
open private mask mask_add mask_disjoint internal_sum Independent neighbor_independent
  volume_union independent_zero FiveHighParts.induced_volume from AdjacentNine
open private SixCycleCut.n SixCycleCut.score SixCycleCut.symmetry SixCycleCut.cut_bound from SixCycleCut
open private DenseThirteen.holes from Thirteen
local notation "n" => SixCycleCut.n
local notation "score" => SixCycleCut.score
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem zero_row {S : Finset V} {x : V} (h : n G S x=0)
    {y : V} (ym : y∈S) : ¬G.Adj x y := by
  intro e
  have pos : 0<n G S x := card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ym⟩⟩
  omega

private theorem isolate_shape (R : Finset V) (six : R.card=6)
    (edges : (G.induce (R:Set V)).edgeFinset.card=6) (z : V) (zm : z∈R)
    (iso : n G R z=0) (c : V → Bool) (proper : ∀ x∈R,∀ y∈R,G.Adj x y → c x≠c y) :
    ∃ P Q : Finset V,P.card=3 ∧ Q.card=2 ∧ Disjoint P Q ∧ P∪Q=R.erase z ∧
      Independent G P ∧ Independent G Q ∧ ∀ x∈P,∀ y∈Q,G.Adj x y := by
  classical
  let T := R.erase z
  let X := T.filter fun x => c x=true
  let Y := T\X
  have xt : X⊆T := filter_subset ..
  have yt : Y⊆T := sdiff_subset
  have tr : T⊆R := erase_subset ..
  have sep : Disjoint X Y := disjoint_sdiff
  have split : X∪Y=T := union_sdiff_of_subset xt
  have ix : Independent G X := fun a am b bm e => proper a (tr (xt am)) b (tr (xt bm)) e
    ((mem_filter.mp am).2.trans (mem_filter.mp bm).2.symm)
  have fb (y) (ym : y∈Y) : c y=false := by have h := (mem_sdiff.mp ym).2; simpa [X,yt ym] using h
  have iy : Independent G Y := fun a am b bm e => proper a (tr (yt am)) b (tr (yt bm)) e ((fb a am).trans (fb b bm).symm)
  have sz := card_union_of_disjoint sep
  have tc : T.card=5 := by dsimp [T]; rw [card_erase_of_mem zm,six]
  rw [split,tc] at sz
  have vol : (∑ x∈R,n G R x)=12 := (FiveHighParts.induced_volume G R).trans (by rw [edges])
  have er := sum_erase_add (s:=R) (n G R) zm
  rw [vol,iso,add_zero] at er
  have rows (x) (xm : x∈T) : n G R x=n G T x := by
    apply congrArg card
    ext y
    by_cases e : y=z
    · subst y; have no : ¬G.Adj x z := fun h => zero_row G iso (tr xm) h.symm
      simp [mask,T,no]
    · simp [mask,T,e]
  change (∑ x∈T,n G R x)=12 at er
  rw [sum_congr rfl rows] at er
  have parts := volume_union G X Y sep
  rw [split,independent_zero G X ix,independent_zero G Y iy] at parts
  change (∑ x∈T,n G T x)=0+0+2*score G Y X at parts
  have val : score G Y X=6 := (show ∀ k : ℕ,12=0+0+2*k → k=6 by omega) _ (er.symm.trans parts)
  have vmax := sum_le_sum (s:=Y) fun x _ => (card_le_card inter_subset_right : n G X x≤X.card)
  rw [sum_const,Nat.nsmul_eq_mul] at vmax
  change score G Y X≤Y.card*X.card at vmax
  have sizes (a b : ℕ) (s : a+b=5) (h : 6≤b*a) : (a=3 ∧ b=2) ∨ (a=2 ∧ b=3) := by
    have : a≤5 := by omega
    interval_cases a <;> omega
  have alt := sizes X.card Y.card sz.symm (val ▸ vmax)
  have eq : Y.card*X.card=6 := by rcases alt with h|h <;> rw [h.1,h.2]
  have cross (x) (xm : x∈Y) (y) (ym : y∈X) : G.Adj x y := by
    have all : n G X x=X.card := by
      by_contra ne
      have le (i : V) : n G X i≤X.card := card_le_card inter_subset_right
      have lt := sum_lt_sum (s:=Y) (fun i _ => le i) ⟨x,xm,lt_of_le_of_ne (le x) ne⟩
      rw [sum_const,Nat.nsmul_eq_mul,eq] at lt
      change score G Y X<6 at lt; omega
    have same : mask G X x=X := eq_of_subset_of_card_le inter_subset_right all.ge
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (show y∈mask G X x by rw [same]; exact ym)).1
  rcases alt with h|h
  · exact ⟨X,Y,h.1,h.2,sep,split,ix,iy,fun x xm y ym => (cross y ym x xm).symm⟩
  · exact ⟨Y,X,h.2,h.1,sep.symm,(union_comm ..).trans split,iy,ix,cross⟩

private theorem holes_sum (X Y : Finset V) :
    (DenseThirteen.holes G X Y).card=∑ x∈X,(Y\G.neighborFinset x).card := by
  classical
  unfold DenseThirteen.holes
  rw [card_filter,sum_product]
  apply sum_congr rfl
  intro x _
  rw [sum_boole,Nat.cast_id]
  exact congrArg card (by ext; simp)

private theorem rect (ht : G.CliqueFree 3) (X Y : Finset V) (x : V) :
    mask G X x ×ˢ mask G Y x ⊆ DenseThirteen.holes G X Y := by
  intro p pm
  obtain ⟨l,r⟩ := mem_product.mp pm
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp l).2,(mem_inter.mp r).2⟩,
    neighbor_independent G ht x _ _ (mem_inter.mp l).1 (mem_inter.mp r).1⟩

private noncomputable def used (X Q : Finset V) (z : V) :=
  (mask G X z).filter fun x => 0<n G Q x

-- The rectangles of the two centres occupy at least seven cells. At
-- most four can lie outside the isolate rectangle.
private theorem center_rectangles (ht : G.CliqueFree 3) (X Y Q : Finset V) (z : V)
    (qc : Q.card=2) (left : score G X Q=5) (five : ∀ q∈Q,n G X q+n G Y q=5)
    (cap : ∀ q∈Q,n G X q≤4 ∧ n G Y q≤4) (zx : n G X z=4) (zy : n G Y z=4)
    (holes : (DenseThirteen.holes G X Y).card≤20) :
    3≤(used G X Q z).card*(used G Y Q z).card := by
  classical
  obtain ⟨p,q,ne,qq⟩ := card_eq_two.mp qc
  have pm : p∈Q := by simp [qq]
  have qm : q∈Q := by simp [qq]
  have s := SixCycleCut.symmetry G X Q
  rw [left] at s
  change 5=∑ x∈Q,n G X x at s
  rw [qq,sum_insert (by simpa using ne),sum_singleton] at s
  have hp := five p pm
  have hq := five q qm
  obtain ⟨lp,rp⟩ := cap p pm
  obtain ⟨lq,rq⟩ := cap q qm
  let block (i : V) := mask G X i ×ˢ mask G Y i
  let U := block p∪block q
  have area (i) : (block i).card=n G X i*n G Y i := card_product ..
  have common (S : Finset V) : (mask G S p∩mask G S q).card≤min (n G S p) (n G S q) :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have overlap : (block p∩block q).card≤min (n G X p) (n G X q)*min (n G Y p) (n G Y q) := by
    dsimp only [block]; rw [product_inter_product,card_product]; exact Nat.mul_le_mul (common X) (common Y)
  have unionArea := card_union_add_card_inter (block p) (block q)
  rw [area,area] at unionArea
  change U.card+_= _ at unionArea
  have calcArea (a b c d i h : ℕ) (s : a+b=5) (t : a+c=5) (v : b+d=5)
      (la : a≤4) (lb : b≤4) (m : i≤min a b*min c d) (eq : h+i=a*c+b*d) : 7≤h := by
    interval_cases a <;> interval_cases b <;> simp_all <;> omega
  have seven := calcArea _ _ _ _ _ _ s.symm hp hq lp lq overlap unionArea
  have sub : U∪block z ⊆ DenseThirteen.holes G X Y := union_subset
    (union_subset (rect G ht X Y p) (rect G ht X Y q)) (rect G ht X Y z)
  have lim := (card_le_card sub).trans holes
  have count := card_union_add_card_inter U (block z)
  rw [area,zx,zy] at count
  have inter : U∩block z ⊆ used G X Q z ×ˢ used G Y Q z := by
    intro a am
    obtain ⟨au,az⟩ := mem_inter.mp am
    obtain ⟨xz,yz⟩ := mem_product.mp az
    have lift (i) (im : i∈Q) (m : a∈block i) : a∈used G X Q z ×ˢ used G Y Q z := by
      obtain ⟨xi,yi⟩ := mem_product.mp m
      have pos (x) (e : x∈G.neighborFinset i) : 0<n G Q x :=
        card_pos.mpr ⟨i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp e).symm,im⟩⟩
      exact mem_product.mpr ⟨mem_filter.mpr ⟨xz,pos _ (mem_inter.mp xi).1⟩,mem_filter.mpr ⟨yz,pos _ (mem_inter.mp yi).1⟩⟩
    exact (mem_union.mp au).elim (lift p pm) (lift q qm)
  have small := card_le_card inter
  rw [card_product] at small
  omega

private theorem side (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    (X Y P Q R : Finset V) (z : V) (pc : P.card=3) (qc : Q.card=2) (yc : Y.card=8)
    (xy : Disjoint X Y) (pq : Disjoint P Q) (wr : Disjoint (X∪Y) R) (allv : (X∪Y)∪R=univ)
    (ix : Independent G X) (sub : P∪Q⊆R) (cross : ∀ p∈P,∀ q∈Q,G.Adj p q)
    (zx : n G X z=4) (zy : n G Y z=4) (holes : (DenseThirteen.holes G X Y).card≤20)
    (balance : score G X P=score G X Q+4) :
    let j := (used G X Q z).card
    score G X P≤9 ∧ (score G X P=9 → j≤2 ∧
      (j=2 → 3≤score G (X\mask G X z) P ∧ score G (Y\mask G Y z) P=0)) := by
  classical
  intro j
  let I := mask G X z
  let O := X\I
  let J := used G X Q z
  let L := I\J
  let hole (x : V) := (Y\G.neighborFinset x).card
  have ic : I.card=4 := zx
  have js : J⊆I := filter_subset ..
  have jc : J.card=j := rfl
  have lc : L.card=4-j := by rw [show L=I\J from rfl,card_sdiff_of_subset js,ic,jc]
  have maxj : j≤4 := ic ▸ card_le_card js
  have part (S : Finset V) : score G O S+score G I S=score G X S := sum_sdiff (inter_subset_right : I⊆X)
  have inn (S : Finset V) : score G L S+score G J S=score G I S := sum_sdiff js
  have notBoth {x : V} (pos : 0<n G Q x) : n G P x=0 := by
    obtain ⟨q,ym⟩ := card_pos.mp pos
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p pm
    exact neighbor_independent G ht x p q (mem_inter.mp pm).1 (mem_inter.mp ym).1 (cross p (mem_inter.mp pm).2 q (mem_inter.mp ym).2)
  have jp : score G J P=0 := sum_eq_zero (fun x xm => notBoth (mem_filter.mp xm).2)
  have lq : score G L Q=0 := by
    apply sum_eq_zero
    intro x xm
    by_contra! pos
    exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨(mem_sdiff.mp xm).1,by omega⟩)
  have maxS (S T : Finset V) : score G S T≤S.card*T.card := by
    calc
      _ ≤ ∑ _x∈S,T.card := sum_le_sum (fun x _ => (card_le_card inter_subset_right : n G T x≤T.card))
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]
  have pl := inn P
  have ql := inn Q
  have pcap := maxS L P
  have qcap := maxS J Q
  rw [lc,pc] at pcap
  rw [jc,qc] at qcap
  have rectangle (x : V) (xm : x∈I) : mask G Y z⊆Y\G.neighborFinset x := by
    intro y ym
    exact mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun e => neighbor_independent G ht z x y
      (mem_inter.mp xm).1 (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp e)⟩
  have base (x) (xm : x∈I) : 4≤hole x := zy ▸ card_le_card (rectangle x xm)
  have cost (x) (xm : x∈O) : n G P x+n G Q x≤hole x := by
    have xX := (mem_sdiff.mp xm).1
    have zero : mask G X x=∅ := eq_empty_iff_forall_notMem.mpr (fun y h =>
      ix x xX y (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1))
    have h := mask_add G x (X∪Y) R wr
    rw [allv,mask_add G x X Y xy,zero,card_empty] at h
    change (G.neighborFinset x∩univ).card=0+n G Y x+n G R x at h
    rw [inter_univ,G.card_neighborFinset_eq_degree] at h
    have inc := card_le_card (inter_subset_inter_left sub : mask G (P∪Q) x⊆mask G R x)
    change (mask G (P∪Q) x).card≤(mask G R x).card at inc
    rw [mask_add G x P Q pq] at inc
    have sum := card_sdiff_add_card_inter Y (G.neighborFinset x)
    rw [yc,inter_comm Y] at sum
    change hole x+n G Y x=8 at sum
    change n G P x+n G Q x≤n G R x at inc
    have := cap x
    omega
  have pay := sum_le_sum (s:=O) fun x xm => cost x xm
  rw [sum_add_distrib] at pay
  change score G O P+score G O Q≤∑ x∈O,hole x at pay
  have wide := sum_le_sum (s:=I) fun x xm => base x xm
  rw [sum_const,ic,Nat.nsmul_eq_mul] at wide
  have splitH : (∑ x∈O,hole x)+(∑ x∈I,hole x)=∑ x∈X,hole x := sum_sdiff inter_subset_right
  have total : (∑ x∈X,hole x)≤20 := holes_sum G X Y ▸ holes
  have p := part P
  have q := part Q
  have calcBounds (a b u v w t j : ℕ) (bal : a=b+4) (pa : u+w=a) (pb : v+t=b)
      (lim : u+v≤4) (k : j≤4) (wc : w≤(4-j)*3) (tc : t≤j*2) :
      a≤9 ∧ (a=9 → j≤2 ∧ (j=2 → 3≤u ∧ u+v=4 ∧ 5≤w)) := by omega
  obtain ⟨maxP,rest⟩ := calcBounds _ _ _ _ _ _ j balance p q (by omega) maxj (by omega) (by omega)
  refine ⟨maxP,fun nine => ⟨(rest nine).1,fun two => ?_⟩⟩
  obtain ⟨out3,out4,in5⟩ := (rest nine).2 two
  refine ⟨out3,?_⟩
  have trip : ∃ x∈L,n G P x=3 := by
    by_contra! none
    have up := sum_le_sum (s:=L) fun x xm => show n G P x≤2 by
      have := none x xm
      have h : n G P x≤3 := pc ▸ card_le_card inter_subset_right
      omega
    rw [sum_const,lc,two,Nat.nsmul_eq_mul] at up
    change score G L P≤(4-2)*2 at up
    omega
  obtain ⟨x,xl,full⟩ := trip
  have xi := (mem_sdiff.mp xl).1
  have exactH : hole x=4 := by
    have lo := base x xi
    by_contra ne
    have lt := sum_lt_sum (s:=I) (fun i im => base i im) ⟨x,xi,by omega⟩
    rw [sum_const,ic,Nat.nsmul_eq_mul] at lt
    omega
  have only : mask G Y z=Y\G.neighborFinset x :=
    eq_of_subset_of_card_le (rectangle x xi) (by change hole x≤n G Y z; omega)
  have allP : mask G P x=P := eq_of_subset_of_card_le inter_subset_right (by change P.card≤n G P x; omega)
  apply sum_eq_zero
  intro y ym
  by_contra! pos
  obtain ⟨p,pm⟩ := card_pos.mp (show 0<n G P y by omega)
  have no : ¬G.Adj x y := fun e => neighbor_independent G ht p x y
    ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp (show p∈mask G P x by rw [allP]; exact (mem_inter.mp pm).2)).1).symm)
    ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp pm).1).symm) e
  exact (mem_sdiff.mp ym).2 (only ▸ mem_sdiff.mpr ⟨(mem_sdiff.mp ym).1,fun h => no ((G.mem_neighborFinset _ _).mp h)⟩)

/-- Six residual vertices spanning six edges, one isolated within the
residual, suffice for the seventeen-edge cut at ambient mass 86. -/
theorem six_edge_isolated_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    ∀ z∈R,(G.neighborFinset z∩R).card=0 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six e z zm iso
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  have ab : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G sat.prop univ uv
  have acap : A.card≤8 := by simpa [A] using cap u
  have bcap : B.card≤8 := by simpa [B] using cap v
  have size : 22-(A.card+B.card)=6 := by
    change (A∪B)ᶜ.card=6 at six
    simpa only [card_compl,order,card_union_of_disjoint ab] using six
  have ac : A.card=8 := by omega
  have bc : B.card=8 := by omega
  have wr : Disjoint (A∪B) R := disjoint_compl_right
  have allv : (A∪B)∪R=univ := union_compl _
  by_contra bad
  have prop : ∃ c : V → Bool,∀ x∈R,∀ y∈R,G.Adj x y → c x≠c y := by
    by_contra non
    exact bad (SixFringe.six_edge_nonbipartite_cut G sat order mass cap uv six e non)
  have full := SixSeven.bipartite_six_edge_obstruction G sat.prop cap uv six e prop bad
  obtain ⟨c,ok⟩ := prop
  obtain ⟨P,Q,pc,qc,pq,join,ip,iq,cross⟩ := isolate_shape G R six e z zm iso c ok
  have tr : P∪Q⊆R := join ▸ erase_subset ..
  have ps : P⊆R := fun _ h => tr (mem_union_left Q h)
  have qs : Q⊆R := fun _ h => tr (mem_union_right P h)
  have offp : z∉P := fun h => (notMem_erase z R) (join ▸ mem_union_left Q h)
  have offq : z∉Q := fun h => (notMem_erase z R) (join ▸ mem_union_right P h)
  change n G R z=0 at iso
  have attach (x) (xm : x∈R) : n G A x+n G B x+n G R x=8 := by
    have h := mask_add G x (A∪B) R wr
    rw [allv,mask_add G x A B ab] at h
    change (G.neighborFinset x∩univ).card=_ at h
    rw [inter_univ,G.card_neighborFinset_eq_degree,(full x xm).1] at h
    exact h.symm
  obtain ⟨_,az,bz⟩ := full z zm
  have atz := attach z zm
  change n G A z≤4 at az
  change n G B z≤4 at bz
  have za : n G A z=4 := by omega
  have zb : n G B z=4 := by omega
  have inner (S T : Finset V) (st : S∪T=R.erase z) (ind : Independent G S)
      (edges : ∀ x∈S,∀ y∈T,G.Adj x y) (x) (xm : x∈S) : n G R x=T.card := by
    have xs : x∈R := (mem_erase.mp (st ▸ mem_union_left T xm : x∈R.erase z)).2
    have eq : mask G R x=T := by
      ext y
      constructor
      · intro ym
        have yr := (mem_inter.mp ym).2
        have exy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
        have yz : y≠z := fun h => zero_row G iso xs (h ▸ exy.symm)
        have yu : y∈S∪T := by rw [st]; exact mem_erase.mpr ⟨yz,yr⟩
        exact (mem_union.mp yu).resolve_left (fun h => ind x xm y h exy)
      · intro ym
        have yr := (mem_erase.mp (st ▸ mem_union_right S ym : y∈R.erase z)).2
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (edges x xm y ym),yr⟩
    exact congrArg card eq
  have rev := (union_comm Q P).trans join
  have partP (p) (pm : p∈P) : n G A p+n G B p=6 := by
    have h := attach p (ps pm)
    rw [inner P Q join ip cross p pm,qc] at h; omega
  have partQ (q) (qm : q∈Q) : n G A q+n G B q=5 := by
    have h := attach q (qs qm)
    rw [inner Q P rev iq (fun x xm y ym => (cross y ym x xm).symm) q qm,pc] at h; omega
  have tally (S : Finset V) (k : ℕ) (h : ∀ i∈S,n G A i+n G B i=k) :
      score G A S+score G B S=S.card*k := by
    rw [SixCycleCut.symmetry G A S,SixCycleCut.symmetry G B S]
    change (∑ x∈S,n G A x)+(∑ x∈S,n G B x)=_
    rw [←sum_add_distrib,sum_congr rfl h,sum_const,Nat.nsmul_eq_mul]
  have pt := tally P 6 partP
  have qt := tally Q 5 partQ
  rw [pc] at pt
  rw [qc] at qt
  let Q' := insert z Q
  have parts : P∪Q'=R := by
    change P∪insert z Q=R
    rw [union_insert,join,insert_erase zm]
  have dis : Disjoint P Q' := disjoint_insert_right.mpr ⟨offp,pq⟩
  have independent : Independent G Q' := by
    intro x xm y ym h
    rcases mem_insert.mp xm with rfl|xq <;> rcases mem_insert.mp ym with rfl|yq
    · exact G.loopless.irrefl _ h
    · exact zero_row G iso (qs yq) h
    · exact zero_row G iso (qs xq) h.symm
    · exact iq _ xq _ yq h
  have free (i : V) : Independent G (G.neighborFinset i) := fun x xm y ym => neighbor_independent G sat.prop i x y xm ym
  have addQ (X : Finset V) : score G X Q'=n G X z+score G X Q := by
    rw [SixCycleCut.symmetry G X Q',SixCycleCut.symmetry G X Q]
    exact sum_insert offq
  have b₁ := SixCycleCut.cut_bound G A B P Q' ab dis (parts ▸ wr) (parts ▸ allv)
    (free u) (free v) ip independent bad
  have swap := (union_comm Q' P).trans parts
  have b₂ := SixCycleCut.cut_bound G A B Q' P ab dis.symm (swap ▸ wr) (swap ▸ allv)
    (free u) (free v) independent ip bad
  rw [addQ,zb] at b₁
  rw [addQ,za] at b₂
  have balA : score G A P=score G A Q+4 := by omega
  have balB : score G B P=score G B Q+4 := by omega
  have hlim (i j : V) (ij : G.Adj i j) (h : (G.neighborFinset i∪G.neighborFinset j)ᶜ=R) :
      (DenseThirteen.holes G (G.neighborFinset i) (G.neighborFinset j)).card≤20 := by
    have tally := SixFringe.root_pair_accounting G sat.prop cap ij
    dsimp only at tally
    rw [h,e,six] at tally
    have area : (G.neighborFinset i).card*(G.neighborFinset j).card≤8*8 :=
      Nat.mul_le_mul (by simpa using cap i) (by simpa using cap j)
    rw [holes_sum]; omega
  have ha := hlim u v uv rfl
  have hb := hlim v u uv.symm (by rw [union_comm])
  have lx := side G sat.prop cap A B P Q R z pc qc bc ab pq wr allv (free u) tr cross za zb ha balA
  have ly := side G sat.prop cap B A P Q R z pc qc ac ab.symm pq (by rwa [union_comm B A]) (by rwa [union_comm B A])
    (free v) tr cross zb za hb balB
  have a9 : score G A P=9 := by have := lx.1; have := ly.1; omega
  have b9 : score G B P=9 := by have := lx.1; have := ly.1; omega
  have box := center_rectangles G sat.prop A B Q z qc (by omega) partQ (fun q qm => (full q (qs qm)).2) za zb ha
  obtain ⟨la,ka⟩ := lx.2 a9
  obtain ⟨lb,kb⟩ := ly.2 b9
  have forced (a b : ℕ) (ha : a≤2) (hb : b≤2) (v : 3≤a*b) : a=2 ∧ b=2 := by
    interval_cases a <;> omega
  obtain ⟨hA,hB⟩ := forced _ _ la lb box
  have none := (ka hA).2
  have enough := (kb hB).1
  omega

#print axioms six_edge_isolated_cut

private theorem make_square (ht : G.CliqueFree 3) (R : Finset V) (i j : V)
    (im : i∈R) (jm : j∈R) (ne : i≠j) (many : 1<(mask G R i∩mask G R j).card) :
    ∃ S⊆R,S.card=4 ∧ (G.induce (S:Set V)).edgeFinset.card=4 := by
  classical
  obtain ⟨p,pm,q,qm,pq⟩ := one_lt_card.mp many
  let X : Finset V := {i,j}
  let Y : Finset V := {p,q}
  have xc : X.card=2 := card_pair ne
  have yc : Y.card=2 := card_pair pq
  have xR : X⊆R := insert_subset im (singleton_subset_iff.mpr jm)
  have yS : Y⊆mask G R i∩mask G R j := insert_subset pm (singleton_subset_iff.mpr qm)
  have yR : Y⊆R := fun _ h => (mem_inter.mp (mem_inter.mp (yS h)).1).2
  have cross (x) (hx : x∈X) (y) (hy : y∈Y) : G.Adj x y := by
    obtain ⟨a,b⟩ := mem_inter.mp (yS hy)
    simp only [X,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> first | exact (G.mem_neighborFinset _ _).mp (mem_inter.mp a).1 | exact (G.mem_neighborFinset _ _).mp (mem_inter.mp b).1
  have sep : Disjoint X Y := Finset.disjoint_left.mpr fun x xm ym => G.loopless.irrefl _ (cross x xm x ym)
  have ix : Independent G X := fun x xm y ym => neighbor_independent G ht p x y
    ((G.mem_neighborFinset _ _).mpr (cross x xm p (by simp [Y])).symm)
    ((G.mem_neighborFinset _ _).mpr (cross y ym p (by simp [Y])).symm)
  have iy : Independent G Y := fun x xm y ym => neighbor_independent G ht i x y
    ((G.mem_neighborFinset _ _).mpr (cross i (by simp [X]) x xm))
    ((G.mem_neighborFinset _ _).mpr (cross i (by simp [X]) y ym))
  have row (y) (ym : y∈Y) : (mask G X y).card=2 := by
    have eq : mask G X y=X := inter_eq_right.mpr fun x xm => (G.mem_neighborFinset _ _).mpr (cross x xm y ym).symm
    rw [eq,xc]
  refine ⟨X∪Y,union_subset xR yR,by rw [card_union_of_disjoint sep,xc,yc],?_⟩
  have val := volume_union G X Y sep
  rw [independent_zero G X ix,independent_zero G Y iy,sum_congr rfl row,sum_const,yc,Nat.nsmul_eq_mul] at val
  have vol : (∑ x∈X∪Y,(mask G (X∪Y) x).card)=2*(G.induce ((X∪Y : Finset V):Set V)).edgeFinset.card := FiveHighParts.induced_volume G (X∪Y)
  exact (show ∀ k : ℕ,2*k=0+0+2*(2*2) → k=4 by omega) _ (vol.symm.trans val)

/-- At six residual edges any surviving obstruction consists of a square
with two attached leaves, or a square with a path of length two attached. -/
theorem six_edge_square_attachments (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ S⊆R,S.card=4 ∧ (G.induce (S:Set V)).edgeFinset.card=4 ∧
      ∃ p q : V,p≠q ∧ R\S={p,q} ∧
        ((G.Adj p q ∧ (G.neighborFinset p∩S).card+(G.neighborFinset q∩S).card=1) ∨
         (¬G.Adj p q ∧ (G.neighborFinset p∩S).card=1 ∧ (G.neighborFinset q∩S).card=1)) := by
  classical
  intro R six e bad
  have high : ∃ i∈R,∃ j∈R,i≠j ∧ 1<(mask G R i∩mask G R j).card := by
    by_contra! no
    exact bad (SixCycleCut.six_square_free_neighbourhood_cut G sat order mass cap uv six e.ge no)
  obtain ⟨i,im,j,jm,ne,many⟩ := high
  obtain ⟨S,sub,sc,edges⟩ := make_square G sat.prop R i j im jm ne many
  let T := R\S
  have tc : T.card=2 := by dsimp [T]; rw [card_sdiff_of_subset sub,six,sc]
  obtain ⟨p,q,ne,ts⟩ := card_eq_two.mp tc
  have join : S∪T=R := union_sdiff_of_subset sub
  have sep : Disjoint S T := disjoint_sdiff
  have pr : p∈R := (sdiff_subset : T⊆R) (show p∈T by rw [ts]; simp)
  have qr : q∈R := (sdiff_subset : T⊆R) (show q∈T by rw [ts]; simp)
  have pos (x) (xm : x∈R) : 0<n G R x := by
    by_contra! non
    exact bad (six_edge_isolated_cut G sat order mass cap uv six e x xm (by change n G R x=0; omega))
  have pair (x y : V) (s : T={x,y}) : (mask G T x).card=(if G.Adj x y then 1 else 0) := by
    by_cases adj : G.Adj x y
    · have eq : mask G T x={y} := by ext a; simp [mask,s,adj]
      simp [eq,adj]
    · have eq : mask G T x=∅ := by ext a; simp [mask,s]; aesop
      simp [eq,adj]
  have pT := pair p q ts
  have qT := pair q p (ts.trans (pair_comm ..))
  have volR : (∑ x∈R,(mask G R x).card)=12 := (FiveHighParts.induced_volume G R).trans (by rw [e])
  have volS : (∑ x∈S,(mask G S x).card)=8 := (FiveHighParts.induced_volume G S).trans (by rw [edges])
  have sum2 (f : V → ℕ) : (∑ x∈T,f x)=f p+f q := by rw [ts,sum_insert (by simpa using ne),sum_singleton]
  have val := volume_union G S T sep
  rw [join,volR,volS,sum2,sum2,pT,qT] at val
  refine ⟨S,sub,sc,edges,p,q,ne,ts,?_⟩
  change (G.Adj p q ∧ (mask G S p).card+(mask G S q).card=1) ∨
    (¬G.Adj p q ∧ (mask G S p).card=1 ∧ (mask G S q).card=1)
  by_cases adj : G.Adj p q
  · simp only [adj,adj.symm,if_true] at val
    exact Or.inl ⟨adj,by omega⟩
  · have rev : ¬G.Adj q p := fun h => adj h.symm
    simp only [adj,rev,if_false] at val pT qT
    have a := mask_add G p S T sep
    have b := mask_add G q S T sep
    rw [join,pT] at a
    rw [join,qT] at b
    have hp : 0<(mask G R p).card := pos p pr
    have hq : 0<(mask G R q).card := pos q qr
    exact Or.inr ⟨adj,by omega,by omega⟩

#print axioms six_edge_square_attachments
end Erdos23AdjacentNine.SixIsolateCut
