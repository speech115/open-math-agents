import PathExchange

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PathSquares
-- Margins of one full isolate inside the two cross-squares left by the
-- path. The three path rectangles themselves use base missing pairs.
private def base (a : ℕ) := a*(6-a)+(7-a)*a+(6-a)
private theorem middle : ∀ a : Fin 7, ∀ l r x y : Fin 7,
    2≤a.val → a.val≤4 → l.val≤a.val → r.val≤a.val →
    x.val≤6-a.val → y.val≤6-a.val → l.val+r.val+x.val+y.val=8 →
    25≤base a.val+l.val*r.val+x.val*y.val := by
  intro a
  fin_cases a <;> decide +kernel

private theorem raw_path_price (a l r x y : ℕ) (left : 1≤a) (right : a≤5)
    (hl : l≤a) (hr : r≤a) (hx : x≤6-a) (hy : y≤6-a) (size : l+r+x+y=8)
    (holes : a*(6-a)+(7-a)*a+(6-a)+l*r+x*y≤24) :
    min (3*a+1) (19-3*a)≤4 := by
  by_cases h : 2≤a ∧ a≤4
  · have f := middle ⟨a,by omega⟩ ⟨l,by omega⟩ ⟨r,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ h.1 h.2 hl hr hx hy size
    change 25≤a*(6-a)+(7-a)*a+(6-a)+l*r+x*y at f
    omega
  · omega

open private mask mask_add mask_disjoint neighbor_independent from AdjacentNine
open private PathExchange.exhaust PathExchange.misses_isolates from PathExchange
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
open private HubStar.root_sizes HubStar.touches from HubStar
open private ComponentCut.orientation_lower from ComponentCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Count five disjoint rectangles. The first three are supplied by the
-- path, the last two by one vertex from the three residual isolates.
private theorem five_rectangles (ht : G.CliqueFree 3) (A B : Finset V) {h i j : V}
    (hi : G.Adj h i) (hj : G.Adj h j) (z : V) :
    let L := mask G A
    let T := mask G B
    T i⊆T j →
    (L h).card*(T h).card+(L i).card*(T i).card+(L j).card*((T j).card-(T i).card)+
      (L z∩L h).card*(T z∩T i).card+(L z∩L j).card*(T z∩T h).card≤
      (DenseThirteen.holes G A B).card := by
  classical
  intro L T right
  let H := L h ×ˢ T h
  let X := L i ×ˢ T i
  let Y := L j ×ˢ (T j\T i)
  let P := (L z∩L h) ×ˢ (T z∩T i)
  let Q := (L z∩L j) ×ˢ (T z∩T h)
  have li : Disjoint (L h) (L i) := mask_disjoint G ht A hi
  have lj : Disjoint (L h) (L j) := mask_disjoint G ht A hj
  have ti : Disjoint (T h) (T i) := mask_disjoint G ht B hi
  have tj : Disjoint (T h) (T j) := mask_disjoint G ht B hj
  have hx : Disjoint H X := disjoint_product.mpr (.inl li)
  have hy : Disjoint H Y := disjoint_product.mpr (.inl lj)
  have xy : Disjoint X Y := disjoint_product.mpr (.inr disjoint_sdiff)
  have hp : Disjoint H P := disjoint_product.mpr (.inr (ti.mono_right inter_subset_right))
  have xp : Disjoint X P := disjoint_product.mpr (.inl (li.symm.mono_right inter_subset_right))
  have yp : Disjoint Y P := disjoint_product.mpr (.inl (lj.symm.mono_right inter_subset_right))
  have hq : Disjoint H Q := disjoint_product.mpr (.inl (lj.mono_right inter_subset_right))
  have xq : Disjoint X Q := disjoint_product.mpr (.inr (ti.symm.mono_right inter_subset_right))
  have yq : Disjoint Y Q := disjoint_product.mpr (.inr (tj.symm.mono sdiff_subset inter_subset_right))
  have pq : Disjoint P Q := disjoint_product.mpr (.inl (lj.mono inter_subset_right inter_subset_right))
  have dY : Disjoint (H∪X) Y := disjoint_union_left.mpr ⟨hy,xy⟩
  have dP : Disjoint ((H∪X)∪Y) P := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hp,xp⟩,yp⟩
  have dQ : Disjoint (((H∪X)∪Y)∪P) Q :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hq,xq⟩,yq⟩,pq⟩
  have rect (x : V) : L x ×ˢ T x⊆DenseThirteen.holes G A B := SixIsolateCut.rect G ht A B x
  have sub : (((H∪X)∪Y)∪P)∪Q⊆DenseThirteen.holes G A B := union_subset (union_subset
    (union_subset (union_subset (rect h) (rect i)) ((product_subset_product_right sdiff_subset).trans (rect j)))
    ((product_subset_product inter_subset_left inter_subset_left).trans (rect z)))
    ((product_subset_product inter_subset_left inter_subset_left).trans (rect z))
  simpa only [card_union_of_disjoint dQ,card_union_of_disjoint dP,card_union_of_disjoint dY,
    card_union_of_disjoint hx,H,X,Y,P,Q,card_product,card_sdiff_of_subset right] using card_le_card sub

-- One private neighbour lies on each root side. On this orientation the
-- larger left leaf neighbourhood belongs to i and the larger right one to j.
private theorem oriented (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    ∀ h∈R,∀ i∈R,∀ j∈R,i≠j → G.Adj h i → G.Adj h j →
    G.degree h=8 → G.degree i=8 → G.degree j=8 →
    ∀ s∈A,∀ t∈B,G.neighborFinset i\G.neighborFinset j={s} →
    G.neighborFinset j\G.neighborFinset i={t} → (∀ x∈R,G.degree x=8) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six two h hr i ir j jr ij hi hj dh di dj s sa t tb ds dt full
  by_contra bad
  let L := mask G A
  let T := mask G B
  let F : Finset V := {h,i,j}
  let I := R\F
  have sub : F⊆R := insert_subset hr (insert_subset ir (singleton_subset_iff.mpr jr))
  have fc : F.card=3 := by simp [F,hi.ne,hj.ne,ij]
  have ic : I.card=3 := by rw [show I=R\F from rfl,card_sdiff_of_subset sub,six,fc]
  obtain ⟨z,zm⟩ := card_pos.mp (show 0<I.card by omega)
  have zr := (mem_sdiff.mp zm).1
  have out : z≠h ∧ z≠i ∧ z≠j := by simpa [F] using (mem_sdiff.mp zm).2
  have path := PathExchange.exhaust G R two.le hr ir jr ij hi hj
  have iso (w : V) (wr : w∈R) : ¬G.Adj w z := by intro e; have := path w wr z zr e; tauto
  have ab : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G sat.prop univ uv
  have far (x : V) (xr : x∈R) : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [R,A,B] using xr
  have split (x : V) : (L x).card+(T x).card+(mask G R x).card=G.degree x := by
    rw [←mask_add G x A B ab,←mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right),
      show A∪B∪R=univ from union_compl _]; simp [mask]
  have hub : mask G R h={i,j} := by
    ext x
    simp only [mask,mem_inter,G.mem_neighborFinset,mem_insert,mem_singleton]
    constructor
    · rintro ⟨e,xr⟩; exact ((path h hr x xr e).resolve_right (fun c => e.ne c.1.symm)).2
    · rintro (rfl|rfl); exacts [⟨hi,ir⟩,⟨hj,jr⟩]
  have leaf (w : V) (wr : w∈R) (hw : G.Adj h w) : mask G R w={h} := by
    ext x
    simp only [mask,mem_inter,G.mem_neighborFinset,mem_singleton]
    constructor
    · rintro ⟨e,xr⟩; have co := path w wr x xr e; exact (co.resolve_left (fun c => hw.ne c.1.symm)).1
    · rintro rfl; exact ⟨hw.symm,hr⟩
  have isolated : mask G R z=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
    iso w (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm
  have rh := split h
  have ri := split i
  have rj := split j
  have rz := split z
  rw [hub,card_pair ij,dh] at rh
  rw [leaf i ir hi,card_singleton,di] at ri
  rw [leaf j jr hj,card_singleton,dj] at rj
  rw [isolated,card_empty,full z zr] at rz
  have frag {a b w : V} (d : G.neighborFinset a\G.neighborFinset b={w}) :
      G.Adj a w ∧ ¬G.Adj b w := by
    have m := mem_sdiff.mp (show w∈G.neighborFinset a\G.neighborFinset b from d ▸ mem_singleton_self _)
    simpa using m
  obtain ⟨is',js⟩ := frag ds
  obtain ⟨jt,it⟩ := frag dt
  have subset_same (K : Finset V) {x y w : V} (d : G.neighborFinset x\G.neighborFinset y={w})
      (off : w∉K) : mask G K x⊆mask G K y := by
    intro a am
    refine mem_inter.mpr ⟨?_,(mem_inter.mp am).2⟩
    by_contra no
    have m : a∈G.neighborFinset x\G.neighborFinset y := mem_sdiff.mpr ⟨(mem_inter.mp am).1,no⟩
    exact off (mem_singleton.mp (d ▸ m) ▸ (mem_inter.mp am).2)
  have left : L j⊆L i := subset_same A dt (fun m => Finset.disjoint_left.mp ab m tb)
  have right : T i⊆T j := subset_same B ds (Finset.disjoint_left.mp ab sa)
  have diff (K : Finset V) {x y w : V} (d : G.neighborFinset x\G.neighborFinset y={w}) (wm : w∈K) :
      mask G K x\mask G K y={w} := by
    have eq : mask G K x\mask G K y=(G.neighborFinset x\G.neighborFinset y)∩K := by ext; simp only [mask,mem_inter,mem_sdiff]; tauto
    rw [eq,d,singleton_inter_of_mem wm]
  have dl := diff A ds sa
  have dr := diff B dt tb
  change L i\L j={s} at dl
  change T j\T i={t} at dr
  have cl := card_sdiff_of_subset left
  have cr := card_sdiff_of_subset right
  rw [dl,card_singleton] at cl
  rw [dr,card_singleton] at cr
  have hs : ¬G.Adj h s := fun e => neighbor_independent G sat.prop i h s
    ((G.mem_neighborFinset _ _).mpr hi.symm) ((G.mem_neighborFinset _ _).mpr is') e
  have ht : ¬G.Adj h t := fun e => neighbor_independent G sat.prop j h t
    ((G.mem_neighborFinset _ _).mpr hj.symm) ((G.mem_neighborFinset _ _).mpr jt) e
  have avoid (w x : V) (wr : w∈R) (wx : G.Adj w x) : x≠u ∧ x≠v :=
    ⟨fun e => (far w wr).1 (e ▸ wx.symm),fun e => (far w wr).2 (e ▸ wx.symm)⟩
  have as' := avoid i s ir is'
  have at' := avoid j t jr jt
  have sn := PathExchange.misses_isolates G sat order mass cap bad uv hj dh dj hr jr
    (fun m => mem_compl.mp m (mem_union_left B sa)) zr hs js (iso h hr) (iso j jr) as'.1 as'.2
  have tn := PathExchange.misses_isolates G sat order mass cap bad uv hi dh di hr ir
    (fun m => mem_compl.mp m (mem_union_right A tb)) zr ht it (iso h hr) (iso i ir) at'.1 at'.2
  obtain ⟨du,dv⟩ := HubStar.root_sizes G sat.prop order cap uv six
  have ca : A.card=8 := (G.card_neighborFinset_eq_degree u).trans du
  have cb : B.card=8 := (G.card_neighborFinset_eq_degree v).trans dv
  have av : v∈A := (G.mem_neighborFinset _ _).mpr uv
  have bu : u∈B := (G.mem_neighborFinset _ _).mpr uv.symm
  have scA : (A.erase v).card=7 := by rw [card_erase_of_mem av,ca]
  have scB : (B.erase u).card=7 := by rw [card_erase_of_mem bu,cb]
  have supports (w : V) (wr : w∈R) : L w⊆A.erase v ∧ T w⊆B.erase u :=
    ⟨fun x m => mem_erase.mpr ⟨fun eq => (far w wr).2 (eq ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm),(mem_inter.mp m).2⟩,
     fun x m => mem_erase.mpr ⟨fun eq => (far w wr).1 (eq ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm),(mem_inter.mp m).2⟩⟩
  have sepA : Disjoint (L h) (L i) := mask_disjoint G sat.prop A hi
  have sepB : Disjoint (T h) (T j) := mask_disjoint G sat.prop B hj
  have subA := union_subset (supports h hr).1 (supports i ir).1
  have subB := union_subset (supports h hr).2 (supports j jr).2
  have lo := card_le_card subA
  have ro := card_le_card subB
  rw [card_union_of_disjoint sepA,scA] at lo
  rw [card_union_of_disjoint sepB,scB] at ro
  have coverA : L h∪L i=A.erase v := eq_of_subset_of_card_le subA (by rw [scA,card_union_of_disjoint sepA]; omega)
  have coverB : T h∪T j=B.erase u := eq_of_subset_of_card_le subB (by rw [scB,card_union_of_disjoint sepB]; omega)
  have total {P Q K X : Finset V} (dis : Disjoint P Q) (cov : P∪Q=K) (subX : X⊆K) :
      (X∩P).card+(X∩Q).card=X.card := by
    rw [←card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right),
      ←inter_union_distrib_left,cov,inter_eq_left.mpr subX]
  have cutdiff {P Q X : Finset V} {w : V} (pq : Q⊆P) (one : P\Q={w}) (no : w∉X) :
      X∩P=X∩Q := by
    apply Subset.antisymm _ (inter_subset_inter_left pq)
    intro x m
    refine mem_inter.mpr ⟨(mem_inter.mp m).1,?_⟩
    by_contra n
    have s : x∈P\Q := mem_sdiff.mpr ⟨(mem_inter.mp m).2,n⟩
    exact no (mem_singleton.mp (one ▸ s) ▸ (mem_inter.mp m).1)
  have za := total sepA coverA (supports z zr).1
  have zb := total sepB coverB (supports z zr).2
  rw [cutdiff (X:=L z) left dl (fun m => sn ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm)] at za
  rw [cutdiff (X:=T z) right dr (fun m => tn ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm)] at zb
  let a := (L h).card
  have pos : 1≤a := HubStar.touches G sat uv hr
  have posB : 1≤(T h).card := HubStar.touches G sat uv.symm (by rwa [union_comm] : h∈(B∪A)ᶜ)
  have hb : (T h).card=6-a := by dsimp only [a]; omega
  have ia : (L i).card=7-a := by dsimp only [a]; omega
  have ja : (L j).card=6-a := by dsimp only [a]; omega
  have ib : (T i).card=a := by dsimp only [a]; omega
  have jb : (T j).card=a+1 := by dsimp only [a]; omega
  let l := (L z∩L h).card
  let r := (T z∩T i).card
  let x := (L z∩L j).card
  let y := (T z∩T h).card
  have hist := five_rectangles G sat.prop A B hi hj z right
  change (L h).card*(T h).card+(L i).card*(T i).card+(L j).card*((T j).card-(T i).card)+l*r+x*y≤_ at hist
  rw [←cr,hb,ia,ib,ja] at hist
  change a*(6-a)+(7-a)*a+(6-a)*1+l*r+x*y≤_ at hist
  rw [Nat.mul_one] at hist
  have holes := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ w∈A,(B\G.neighborFinset w).card)+_+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=
    A.card*B.card+8*R.card at holes
  rw [←SixIsolateCut.holes_sum,ca,cb,six,two,mass] at holes
  have hl : l≤a := card_le_card inter_subset_right
  have hr' : r≤a := ib ▸ (card_le_card (inter_subset_right (s₁:=T z) (s₂:=T i)))
  have hx : x≤6-a := ja ▸ (card_le_card (inter_subset_right (s₁:=L z) (s₂:=L j)))
  have hy : y≤6-a := hb ▸ (card_le_card (inter_subset_right (s₁:=T z) (s₂:=T h)))
  change l+x=(L z).card at za
  change y+r=(T z).card at zb
  have price := raw_path_price a l r x y pos (by dsimp only [a]; omega) hl hr' hx hy (by omega) (by omega)
  let g (w : V) := if w=h then decide (3*a+1≤19-3*a) else if w=i ∨ w=j then !decide (3*a+1≤19-3*a)
    else decide ((L w).card≤(T w).card)
  have gh : g h=decide (3*a+1≤19-3*a) := by simp [g]
  have gi : g i=(!decide (3*a+1≤19-3*a)) := by simp [g,hi.ne.symm]
  have gj : g j=(!decide (3*a+1≤19-3*a)) := by simp [g,hj.ne.symm]
  have proper (w : V) (wr : w∈R) (k : V) (kr : k∈R) (e : G.Adj w k) : g w≠g k := by
    rcases path w wr k kr e with ⟨wh,ki|kj⟩|⟨kh,wi|wj⟩ <;> subst w <;> subst k <;> simp [gh,gi,gj]
  let C (w : V) := if g w then (L w).card else (T w).card
  have fsum : (∑ w∈F,C w)≤4 := by
    have e : (∑ w∈F,C w)=C h+C i+C j := by simp [F,hi.ne,hj.ne,ij,add_assoc]
    rw [e]
    by_cases cmp : 3*a+1≤19-3*a
    · simp only [C,gh,gi,gj,decide_eq_true cmp,Bool.not_true,if_true,Bool.false_eq_true,if_false,ib,jb]
      change a+a+(a+1)≤4; omega
    · simp only [C,gh,gi,gj,decide_eq_false cmp,Bool.not_false,if_true,Bool.false_eq_true,if_false,hb,ia,ja]
      omega
  have isoBound (w : V) (wm : w∈I) : C w≤4 := by
    have e : w≠h ∧ w≠i ∧ w≠j := by simpa [F] using (mem_sdiff.mp wm).2
    have row := split w
    have degree := cap w
    by_cases c : (L w).card≤(T w).card <;> simp [C,g,e.1,e.2.1,e.2.2,c] <;> omega
  have bound := sum_le_sum (s:=I) (g:=fun _ => 4) isoBound
  rw [sum_const,ic,Nat.nsmul_eq_mul] at bound
  have all := sum_sdiff sub (f:=C)
  change (∑ w∈I,C w)+(∑ w∈F,C w)=∑ w∈R,C w at all
  have low := ComponentCut.orientation_lower G sat.prop uv bad g proper
  change 18≤∑ w∈R,C w at low
  omega

/-- If the full-degree leaves of the residual path have different open
neighbourhoods, there is a cut losing at most seventeen edges. -/
theorem full_path_cut_of_distinct_leaves (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    ∀ h∈R,∀ i∈R,∀ j∈R,i≠j → G.Adj h i → G.Adj h j →
    G.degree h=8 → G.degree i=8 → G.degree j=8 →
    G.neighborFinset i≠G.neighborFinset j → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six two h hr i ir j jr ij hi hj dh di dj diff
  by_contra bad
  obtain ⟨s,sr,t,tr,st,ds,dt,_,full⟩ := (PathExchange.full_leaves_exchange G sat order mass cap uv
    six two h hr i ir j jr ij hi hj dh di dj bad).resolve_left (fun m => diff m.1)
  have high (x : V) (xr : x∈R) := full x (ne_of_mem_of_not_mem xr sr) (ne_of_mem_of_not_mem xr tr)
  have side (w : V) (wr : w∉R) : w∈G.neighborFinset u ∨ w∈G.neighborFinset v := by
    apply mem_union.mp; by_contra m; exact wr (mem_compl.mpr m)
  rcases side s sr with su|sv <;> rcases side t tr with tu|tv
  · exact neighbor_independent G sat.prop u s t su tu st
  · exact bad (oriented G sat order mass cap uv six two h hr i ir j jr ij hi hj dh di dj s su t tv ds dt high)
  · exact bad (oriented G sat order mass cap uv six two h hr j jr i ir ij.symm hj hi dh dj di t tu s sv dt ds high)
  · exact neighbor_independent G sat.prop v s t sv tv st

#print axioms full_path_cut_of_distinct_leaves

/-- In a counterexample the leaves are twins and at least one root has a twin outside the residual. -/
theorem full_path_forces_twins (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    ∀ h∈R,∀ i∈R,∀ j∈R,i≠j → G.Adj h i → G.Adj h j →
    G.degree h=8 → G.degree i=8 → G.degree j=8 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    G.neighborFinset i=G.neighborFinset j ∧ ∃ w∉R,w≠u ∧ w≠v ∧
      (G.neighborFinset w=G.neighborFinset u ∨ G.neighborFinset w=G.neighborFinset v) := by
  classical
  intro R six two h hr i ir j jr ij hi hj dh di dj bad
  have same : G.neighborFinset i=G.neighborFinset j := by
    by_contra diff
    exact bad (full_path_cut_of_distinct_leaves G sat order mass cap uv six two h hr i ir j jr ij hi hj dh di dj diff)
  rcases PathExchange.full_leaves_exchange G sat order mass cap uv six two h hr i ir j jr ij hi hj dh di dj bad with twins|alt
  · exact twins
  · obtain ⟨s,_,t,_,_,ds,_⟩ := alt
    have m := mem_sdiff.mp (show s∈G.neighborFinset i\G.neighborFinset j from ds ▸ mem_singleton_self _)
    exact (m.2 (same ▸ m.1)).elim

#print axioms full_path_forces_twins

/-- The two roots having unique neighbourhoods suffices for the cut. -/
theorem full_path_cut_at_unique_roots (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    ∀ h∈R,∀ i∈R,∀ j∈R,i≠j → G.Adj h i → G.Adj h j →
    G.degree h=8 → G.degree i=8 → G.degree j=8 →
    (∀ w,G.neighborFinset w=G.neighborFinset u → w=u) →
    (∀ w,G.neighborFinset w=G.neighborFinset v → w=v) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six two h hr i ir j jr ij hi hj dh di dj uonly vonly
  by_contra bad
  obtain ⟨_,w,_,wu,wv,eq|eq⟩ := full_path_forces_twins G sat order mass cap uv six two h hr i ir j jr ij hi hj dh di dj bad
  · exact wu (uonly w eq)
  · exact wv (vonly w eq)

#print axioms full_path_cut_at_unique_roots
end Erdos23AdjacentNine.PathSquares
