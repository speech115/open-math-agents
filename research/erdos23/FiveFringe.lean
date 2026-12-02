import CommonLeaves

/-! The only nonbipartite six-vertex residual with at most five edges
is a pentagon and an isolate. Count the two-element attachment types
on each root side and the missing pairs they force. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveFringe
open private mask mask_disjoint mask_add internal_sum Independent neighbor_independent
  volume_union FiveHighParts.induced_volume from AdjacentNine
open private FullCycle.incidence FullCycle.around FullCycle.delete_type from FullCycle
open private SixFringe.Proper SixFringe.triple SixFringe.pentagon_of_triple from SixFringe
open private SixCycleCut.nonedge_common from SixCycleCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem sparse_cycle (ht : G.CliqueFree 3) (R : Finset V) (six : R.card=6)
    (e : (G.induce (R:Set V)).edgeFinset.card≤5) (f : Fin 5 → V)
    (inj : Function.Injective f) (inside : ∀ i,f i∈R)
    (cycle : ∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j)) :
    (G.induce (R:Set V)).edgeFinset.card=5 ∧ (∀ i,(mask G R (f i)).card=2) ∧
    ∀ i,SixFringe.Proper G (R.erase (f i)) := by
  classical
  let Y := univ.image f
  have sub : Y⊆R := by intro x xm; obtain ⟨i,_,rfl⟩ := mem_image.mp xm; exact inside i
  have five : Y.card=5 := by simp [Y,card_image_of_injective _ inj]
  have single : (R\Y).card=1 := by rw [card_sdiff_of_subset sub,six,five]
  obtain ⟨w,ww⟩ := card_eq_one.mp single
  have wy : w∉Y := (mem_sdiff.mp (show w∈R\Y by rw [ww]; simp)).2
  have split : Y∪{w}=R := by rw [←ww,union_sdiff_of_subset sub]
  have dis : Disjoint Y {w} := by simpa using wy
  have diff (i) : f i≠w := fun h => wy (h ▸ mem_image_of_mem f (mem_univ i))
  have chord : ∀ i j : Fin 5,FullCycle.step i j=false → i=j ∨ ∃ k,FullCycle.step k i=true ∧ FullCycle.step k j=true := by decide
  have exactCycle (i j) : G.Adj (f i) (f j) ↔ FullCycle.step i j=true := by
    refine ⟨fun h => ?_,cycle i j⟩
    cases hs : FullCycle.step i j
    · rcases chord i j hs with rfl|⟨k,ki,kj⟩
      · exact (G.loopless.irrefl _ h).elim
      · exact (neighbor_independent G ht (f k) (f i) (f j) ((G.mem_neighborFinset _ _).mpr (cycle k i ki))
          ((G.mem_neighborFinset _ _).mpr (cycle k j kj)) h).elim
    · rfl
  have two (i) : (mask G Y (f i)).card=2 := by
    let T := univ.filter (fun j => FullCycle.step i j=true)
    have eq : mask G Y (f i)=T.image f := by
      ext y
      by_cases ym : y∈Y
      · obtain ⟨j,_,rfl⟩ := mem_image.mp ym
        simp [mask,Y,T,exactCycle,inj.mem_finset_image]
      · have none : y∉T.image f := fun h => ym (image_subset_image (subset_univ T) h)
        simp [mask,ym,none]
    rw [eq,card_image_of_injective _ inj]
    exact (show ∀ i : Fin 5,(univ.filter fun j => FullCycle.step i j=true).card=2 by decide) i
  have sumY (h : V → ℕ) : (∑ y∈Y,h y)=∑ i,h (f i) := sum_image (fun _ _ _ _ eq => inj eq)
  let r (i : Fin 5) : ℕ := if G.Adj (f i) w then 1 else 0
  have oneRow (x : V) : (mask G {w} x).card=(if G.Adj x w then 1 else 0) := by
    by_cases adj : G.Adj x w <;> simp [mask,inter_comm _ ({w}:Finset V),adj]
  have rows (i) : (mask G R (f i)).card=2+r i := by rw [←split,mask_add G _ Y _ dis,two,oneRow]
  have allv := volume_union G Y {w} dis
  rw [split,sumY,←internal_sum G Y {w},sumY] at allv
  simp only [two,oneRow,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sum_singleton,
    G.loopless.irrefl,if_false] at allv
  have vol := FiveHighParts.induced_volume G R
  change (∑ i∈R,(mask G R i).card)=2*(G.induce (R:Set V)).edgeFinset.card at vol
  rw [vol] at allv
  change 2*(G.induce (R:Set V)).edgeFinset.card=5*2+0+2*∑ i,r i at allv
  have zero : (∑ i,r i)=0 := by omega
  have nil (i) : r i=0 := (sum_eq_zero_iff.mp zero i (mem_univ i))
  have none (i) : ¬G.Adj (f i) w := by simpa [r] using nil i
  refine ⟨by omega,fun i => by simpa [nil i] using rows i,fun i => ?_⟩
  obtain ⟨b,ok⟩ := FullCycle.delete_type i
  let c (x : V) := if x=w then false else b (Function.invFun f x)
  have cf (j) : c (f j)=b j := by simp [c,diff,Function.leftInverse_invFun inj j]
  have classify (x) (xm : x∈R.erase (f i)) : x=w ∨ ∃ j,j≠i ∧ x=f j := by
    have h := (mem_erase.mp xm).2
    rw [←split,mem_union,mem_singleton] at h
    rcases h with ym|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ym
      exact Or.inr ⟨j,fun eq => (mem_erase.mp xm).1 (congrArg f eq),rfl⟩
    · exact Or.inl h
  refine ⟨c,fun x xm y ym xy => ?_⟩
  rcases classify x xm with rfl|⟨j,ji,rfl⟩ <;> rcases classify y ym with rfl|⟨k,ki,rfl⟩
  · exact (G.loopless.irrefl _ xy).elim
  · exact (none k xy.symm).elim
  · exact (none j xy).elim
  · rw [cf,cf]; exact ok j k ji ki ((exactCycle j k).mp xy)

private noncomputable def trace (f : Fin 5 → V) (x : V) := univ.filter fun i => G.Adj (f i) x
private noncomputable def single (f : Fin 5 → V) (X Y : Finset V) :=
  (X ×ˢ Y).filter fun t => (trace G f t.1∩trace G f t.2).card=1

private theorem sum_mask (f : Fin 5 → V) (X : Finset V) :
    (∑ i,(mask G X (f i)).card)=∑ x∈X,(trace G f x).card := by
  classical
  have one (i) : mask G X (f i)=X.filter (G.Adj (f i)) := by ext; simp [mask,and_comm]
  simp_rw [one,card_filter]
  rw [sum_comm]
  simp only [trace,card_filter]

-- A missing pair witnessed by exactly one pentagon vertex costs a
-- full extra unit relative to the bound of two witnesses per pair.
private theorem product_bound (ht : G.CliqueFree 3) (f : Fin 5 → V) (X Y : Finset V)
    (lim : ∀ x,(trace G f x).card≤2) :
    (∑ i,(mask G X (f i)).card*(mask G Y (f i)).card)+(single G f X Y).card≤
      2*∑ x∈X,(Y\G.neighborFinset x).card := by
  classical
  let h (i : Fin 5) (x : V) : ℕ := if G.Adj (f i) x then 1 else 0
  have row (T : Finset V) (i) : (mask G T (f i)).card=∑ x∈T,h i x := by
    rw [show mask G T (f i)=T.filter (G.Adj (f i)) by ext; simp [mask,and_comm]]
    simp [h]
  let common (x y : V) := (trace G f x∩trace G f y).card
  have count (x y : V) : (∑ i,h i x*h i y)=common x y := by
    rw [show common x y=(univ.filter (fun i => G.Adj (f i) x ∧ G.Adj (f i) y)).card by
      dsimp [common,trace]; congr 1; ext; simp]
    rw [card_filter]
    exact sum_congr rfl fun i _ => by by_cases a : G.Adj (f i) x <;> by_cases b : G.Adj (f i) y <;> simp [a,b,h]
  have prod : (∑ i,(mask G X (f i)).card*(mask G Y (f i)).card)=∑ x∈X,∑ y∈Y,common x y := by
    simp_rw [row,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [sum_comm]; simp_rw [count]
  have cost (x y : V) : common x y+(if common x y=1 then 1 else 0)≤
      2*(if ¬G.Adj x y then 1 else 0) := by
    by_cases xy : G.Adj x y
    · have zero : common x y=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i im =>
        neighbor_independent G ht (f i) x y ((G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_inter.mp im).1).2)
          ((G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_inter.mp im).2).2) xy)
      simp [xy,zero]
    · have small : common x y≤2 := (card_le_card inter_subset_left).trans (lim x)
      simp only [xy,not_false_eq_true,if_true]
      split <;> omega
  have total := sum_le_sum (s:=X) fun x _ => sum_le_sum (s:=Y) fun y _ => cost x y
  simp only [sum_add_distrib,←mul_sum] at total
  have forb (x) : (∑ y∈Y,if ¬G.Adj x y then 1 else 0)=(Y\G.neighborFinset x).card := by
    rw [sum_boole,Nat.cast_id]; congr 1; ext; simp
  rw [prod]
  change _+((X ×ˢ Y).filter (fun t => common t.1 t.2=1)).card≤_
  rw [card_filter,sum_product]
  simpa only [forb] using total

private theorem single_of_one (f : Fin 5 → V) (X Y : Finset V)
    (cover : ∀ i,0<(mask G Y (f i)).card) (x : V) (xm : x∈X) (one : (trace G f x).card=1) :
    0<(single G f X Y).card := by
  obtain ⟨i,eq⟩ := card_eq_one.mp one
  obtain ⟨y,ym⟩ := card_pos.mp (cover i)
  have iy : i∈trace G f y := mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1⟩
  exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨xm,(mem_inter.mp ym).2⟩,
    by rw [eq,inter_eq_left.mpr (singleton_subset_iff.mpr iy),card_singleton]⟩⟩

private abbrev ring := FullCycle.around
private abbrev meet (i j : Fin 5) := (ring i∩ring j).card=1
private theorem mates : ∀ i : Fin 5,∃ j k : Fin 5,j≠k ∧ j≠i ∧ k≠i ∧ meet i j ∧ meet i k := by decide
private theorem connected_types : ∀ T : Finset (Fin 5),T.Nonempty → T≠univ →
    ∃ i∈T,∃ j∉T,meet i j := by decide
private theorem two_tests : ∀ i : Fin 5,∃ j k : Fin 5,∀ t : Fin 5,t≠i → j∈ring t ∨ k∈ring t := by decide
private theorem flip_meet {i j : Fin 5} (h : meet i j) : meet j i := by simpa [meet,inter_comm] using h

-- Double types form a pentagon under the relation of sharing exactly
-- one representative. Each type occurs at least twice: two other
-- representatives cover all fourteen central vertices outside that type
-- and each has at most six central neighbours.
private theorem four_singles (f : Fin 5 → V) (X Y : Finset V) (xy : Disjoint X Y)
    (xc : X.card=7) (yc : Y.card=7)
    (typed : ∀ x∈X∪Y,∃ t,trace G f x=ring t)
    (six : ∀ i,(mask G (X∪Y) (f i)).card≤6) : 4≤(single G f X Y).card := by
  classical
  let C := X∪Y
  have labels (x : V) : ∃ t,x∈C → trace G f x=ring t := by
    by_cases xm : x∈C
    · obtain ⟨t,h⟩ := typed x xm; exact ⟨t,fun _ => h⟩
    · exact ⟨0,fun h => (xm h).elim⟩
  choose tag rep using labels
  let cls (F : Finset V) (i : Fin 5) := F.filter fun x => tag x=i
  have large (i) : 2≤(cls X i).card+(cls Y i).card := by
    obtain ⟨j,k,cover⟩ := two_tests i
    have included : C\cls C i⊆mask G C (f j)∪mask G C (f k) := by
      intro x xm
      obtain ⟨xc,ex⟩ := mem_sdiff.mp xm
      have diff : tag x≠i := fun h => ex (mem_filter.mpr ⟨xc,h⟩)
      have lift (l : Fin 5) (lt : l∈ring (tag x)) : x∈mask G C (f l) := by
        rw [←rep x xc] at lt
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp lt).2,xc⟩
      exact (cover (tag x) diff).elim (fun a => mem_union_left _ (lift j a)) (fun a => mem_union_right _ (lift k a))
    have bound := (card_le_card included).trans (card_union_le ..)
    have cj := six j
    have ck := six k
    change (mask G C (f j)).card≤6 at cj
    change (mask G C (f k)).card≤6 at ck
    rw [card_sdiff_of_subset (filter_subset ..)] at bound
    change C.card-(cls C i).card≤_ at bound
    have count : (cls C i).card=(cls X i).card+(cls Y i).card := by
      dsimp only [cls,C]; rw [filter_union,card_union_of_disjoint (xy.mono (filter_subset ..) (filter_subset ..))]
    have cc : C.card=14 := by dsimp [C]; rw [card_union_of_disjoint xy,xc,yc]
    omega
  have apart (F : Finset V) {i j : Fin 5} (ij : i≠j) : Disjoint (cls F i) (cls F j) := by
    exact Finset.disjoint_left.mpr fun _ a b => ij ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have rect (i j : Fin 5) (shared : meet i j) : cls X i ×ˢ cls Y j⊆single G f X Y := by
    intro x xm
    obtain ⟨a,b⟩ := mem_product.mp xm
    obtain ⟨ax,ta⟩ := mem_filter.mp a
    obtain ⟨by',tb⟩ := mem_filter.mp b
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨ax,by'⟩,?_⟩
    rw [rep _ (mem_union_left _ ax),rep _ (mem_union_right _ by'),ta,tb]
    exact shared
  by_cases mixed : ∃ i,(cls X i).Nonempty ∧ (cls Y i).Nonempty
  · obtain ⟨i,xi,yi⟩ := mixed
    obtain ⟨j,k,jk,ji,ki,a,b⟩ := mates i
    let U := cls X j∪cls X k
    let D := cls Y j∪cls Y k
    have sub : ((cls X i ×ˢ D)∪(U ×ˢ cls Y i))⊆single G f X Y := by
      apply union_subset
      · dsimp only [D]; rw [product_union]; exact union_subset (rect i j a) (rect i k b)
      · dsimp only [U]; rw [union_product]; exact union_subset (rect j i (flip_meet a)) (rect k i (flip_meet b))
    have sep : Disjoint (cls X i ×ˢ D) (U ×ˢ cls Y i) := Finset.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp (disjoint_union_right.mpr ⟨apart X ji.symm,apart X ki.symm⟩) (mem_product.mp hx).1 (mem_product.mp hy).1
    have cnt := card_le_card sub
    rw [card_union_of_disjoint sep,card_product,card_product] at cnt
    have dx := Nat.mul_le_mul_right D.card (card_pos.mpr xi)
    have uy := Nat.mul_le_mul_left U.card (card_pos.mpr yi)
    rw [Nat.one_mul] at dx
    rw [Nat.mul_one] at uy
    have uc : U.card=(cls X j).card+(cls X k).card := card_union_of_disjoint (apart X jk)
    have dc : D.card=(cls Y j).card+(cls Y k).card := card_union_of_disjoint (apart Y jk)
    have := large j; have := large k
    omega
  · let T := univ.filter fun i => (cls X i).Nonempty
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<X.card by omega)
    obtain ⟨y,ym⟩ := card_pos.mp (show 0<Y.card by omega)
    have xt : tag x∈T := mem_filter.mpr ⟨mem_univ _,⟨x,mem_filter.mpr ⟨xm,rfl⟩⟩⟩
    have yt : tag y∉T := fun h => mixed ⟨tag y,(mem_filter.mp h).2,⟨y,mem_filter.mpr ⟨ym,rfl⟩⟩⟩
    obtain ⟨i,hi,j,hj,rel⟩ := connected_types T ⟨_,xt⟩ (fun eq => yt (eq ▸ mem_univ _))
    have zeroY : (cls Y i).card=0 := by
      by_contra! pos
      exact mixed ⟨i,(mem_filter.mp hi).2,card_pos.mp (by omega)⟩
    have zeroX : (cls X j).card=0 := by
      by_contra! pos
      exact hj (mem_filter.mpr ⟨mem_univ _,card_pos.mp (by omega)⟩)
    have li := large i; have lj := large j
    have cnt := card_le_card (rect i j rel)
    rw [card_product] at cnt
    exact (Nat.mul_le_mul (by omega : 2≤(cls X i).card) (by omega : 2≤(cls Y j).card)).trans cnt

private theorem price (a b d D : ℕ) (deg : a+b+d=6) (pivot : D+d+2*max a b≤10) :
    (D=2 → 16≤2*(a*b)+5*d) ∧ (D=3 → 9≤a*b+3*d) ∧ (D=4 → 18≤2*(a*b)+5*d) := by
  have := Nat.le_max_left a b
  have := Nat.le_max_right a b
  have ha : a≤6 := by omega
  constructor
  · intro e; interval_cases a <;> omega
  constructor <;> intro e <;> interval_cases a <;> omega

/-- At five or fewer residual edges the pentagon with an isolated vertex
also forces a cut of the full graph deleting at most seventeen edges. -/
theorem sparse_nonbipartite_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card≤5 →
    (¬∃ c : V → Bool,∀ x∈R,∀ y∈R,G.Adj x y → c x≠c y) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six few non
  obtain ⟨I,is,ic,ind⟩ := SixFringe.triple G sat.prop R six
  obtain ⟨f,inj,inside,cycle⟩ := (SixFringe.pentagon_of_triple G sat.prop R I is six ic ind).resolve_left non
  obtain ⟨e,rows,erase⟩ := sparse_cycle G sat.prop R six few f inj inside cycle
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let X := A.erase v
  let Y := B.erase u
  let C := X∪Y
  let a (i) := (mask G X (f i)).card
  let b (i) := (mask G Y (f i)).card
  let d (x : V) := 8-G.degree x
  let s := ∑ i,d (f i)
  let D := ∑ x∈R,d x
  let H := ∑ x∈A,(B\G.neighborFinset x).card
  let prod := ∑ i,a i*b i
  have ab : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G sat.prop univ uv
  have xy : Disjoint X Y := ab.mono (erase_subset ..) (erase_subset ..)
  have sz := six
  change (A∪B)ᶜ.card=6 at sz
  rw [card_compl,order,card_union_of_disjoint ab] at sz
  have acap : A.card≤8 := by simpa [A] using cap u
  have bcap : B.card≤8 := by simpa [B] using cap v
  have ac : A.card=8 := by omega
  have bc : B.card=8 := by omega
  have va : v∈A := (G.mem_neighborFinset _ _).mpr uv
  have ub : u∈B := (G.mem_neighborFinset _ _).mpr uv.symm
  have xc : X.card=7 := by dsimp [X]; rw [card_erase_of_mem va,ac]
  have yc : Y.card=7 := by dsimp [Y]; rw [card_erase_of_mem ub,bc]
  have cc : C.card=14 := by dsimp [C]; rw [card_union_of_disjoint xy,xc,yc]
  have away (i) : ¬G.Adj u (f i) ∧ ¬G.Adj v (f i) := by simpa [R] using inside i
  have trim (F : Finset V) (i : Fin 5) (t : V) (miss : ¬G.Adj t (f i)) :
      mask G (F.erase t) (f i)=mask G F (f i) := by
    ext x
    by_cases xt : x=t
    · subst x; simp [mask,show ¬G.Adj (f i) t from fun h => miss h.symm]
    · simp [mask,xt]
  have ma (i) : (mask G A (f i)).card=a i := congrArg card (trim A i v (away i).2).symm
  have mb (i) : (mask G B (f i)).card=b i := congrArg card (trim B i u (away i).1).symm
  have deg (i) : a i+b i+d (f i)=6 := by
    have h := mask_add G (f i) (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G _ A B ab,rows,ma,mb] at h
    change (G.neighborFinset (f i)∩univ).card=a i+b i+2 at h
    rw [inter_univ,G.card_neighborFinset_eq_degree] at h
    have := cap (f i)
    dsimp only [d]; omega
  have ts := (FullCycle.incidence G sat.prop f away cycle).1
  have lim (x) : (trace G f x).card≤2 := (ts x).1
  have stack (i) : (mask G C (f i)).card=a i+b i := mask_add G (f i) X Y xy
  have stack6 (i) : (mask G C (f i)).card≤6 := by rw [stack]; have := deg i; omega
  have all := sum_congr (s₁:=(univ : Finset (Fin 5))) rfl fun i _ => deg i
  rw [sum_add_distrib,←sum_congr rfl (fun i (_ : i∈(univ : Finset (Fin 5))) => stack i),
    sum_mask,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at all
  change (∑ x∈C,(trace G f x).card)+s=5*6 at all
  have maxHits := sum_le_sum (s:=C) fun x _ => lim x
  rw [sum_const,cc,Nat.nsmul_eq_mul] at maxHits
  have subset : univ.image f⊆R := by intro x xm; obtain ⟨i,_,rfl⟩ := mem_image.mp xm; exact inside i
  have dsub := sum_le_sum_of_subset (f:=d) subset
  rw [sum_image (fun _ _ _ _ eq => inj eq)] at dsub
  change s≤D at dsub
  have identity := SixFringe.root_pair_accounting G sat.prop cap uv
  change H+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at identity
  rw [ac,bc,six,e] at identity
  have holes : H+D≤21 := by omega
  have small := product_bound G sat.prop f X Y lim
  have smallH : (∑ x∈X,(Y\G.neighborFinset x).card)≤H := by
    apply (sum_le_sum (s:=X) (fun x _ => card_le_card
      (show Y\G.neighborFinset x⊆B\G.neighborFinset x from fun _ h => mem_sdiff.mpr
        ⟨(mem_erase.mp (mem_sdiff.mp h).1).2,(mem_sdiff.mp h).2⟩))).trans
    exact sum_le_sum_of_subset (erase_subset ..)
  change prod+(single G f X Y).card≤2* (∑ x∈X,(Y\G.neighborFinset x).card) at small
  have gap : prod+(single G f X Y).card≤2*H := by omega
  by_contra bad
  have pivot (i) : D+d (f i)+2*max (a i) (b i)≤10 := by
    have fail := fun h => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six (f i) (inside i) (erase i) h)
    change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+D+d (f i)+2*max (mask G A (f i)).card (mask G B (f i)).card at fail
    rw [e,ma,mb] at fail
    omega
  have dmax : D≤4 := by
    have h := pivot 0
    have m := Nat.le_max_left (a 0) (b 0)
    have n := Nat.le_max_right (a 0) (b 0)
    have := deg 0
    omega
  have bill (i) := price (a i) (b i) (d (f i)) D (deg i) (pivot i)
  rcases (show D=2 ∨ D=3 ∨ D=4 by omega) with two|three|four
  · have pay := sum_le_sum (s:=(univ : Finset (Fin 5))) fun i _ => (bill i).1 two
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sum_add_distrib,←mul_sum] at pay
    change 5*16≤2*prod+5*s at pay
    have full : ∀ x∈C,(trace G f x).card=2 :=
      (sum_eq_sum_iff_of_le (s:=C) (fun x _ => lim x)).mp (by rw [sum_const,cc,Nat.nsmul_eq_mul]; omega)
    have extra := four_singles G f X Y xy xc yc (fun x xm => (ts x).2 (full x xm)) stack6
    omega
  · have pay := sum_le_sum (s:=(univ : Finset (Fin 5))) fun i _ => (bill i).2.1 three
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sum_add_distrib,←mul_sum] at pay
    change 5*9≤prod+3*s at pay
    have lost : (∑ x∈C,(2-(trace G f x).card))=1 := by
      have split := sum_congr (s₁:=C) rfl fun x _ => Nat.sub_add_cancel (lim x)
      rw [sum_add_distrib,sum_const,cc,Nat.nsmul_eq_mul] at split
      omega
    have one : ∃ x∈C,(trace G f x).card=1 := by
      by_contra! none
      have zero (x) (xm : x∈C) : 2-(trace G f x).card=0 := by
        have hi := single_le_sum (s:=C) (f:=fun y => 2-(trace G f y).card) (fun _ _ => Nat.zero_le _) xm
        rw [lost] at hi
        have := none x xm; have := lim x; omega
      rw [sum_eq_zero zero] at lost; omega
    have cover (r t : V) (i : Fin 5) (rt : G.Adj r t) (rf : ¬G.Adj r (f i)) (tf : ¬G.Adj t (f i)) :
        0<(mask G ((G.neighborFinset r).erase t) (f i)).card := by
      have ne : r≠f i := fun eq => tf (eq ▸ rt.symm)
      obtain ⟨x,rx,fx⟩ := SixCycleCut.nonedge_common G sat ne rf
      have xt : x≠t := fun eq => tf (eq ▸ fx.symm)
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr fx,
        mem_erase.mpr ⟨xt,(G.mem_neighborFinset _ _).mpr rx⟩⟩⟩
    obtain ⟨x,xm,one⟩ := one
    have pos : 0<(single G f X Y).card := by
      rcases mem_union.mp xm with xX|xY
      · exact single_of_one G f X Y (fun i => cover v u i uv.symm (away i).2 (away i).1) x xX one
      · have pos := single_of_one G f Y X (fun i => cover u v i uv (away i).1 (away i).2) x xY one
        obtain ⟨⟨y,z⟩,h⟩ := card_pos.mp pos
        obtain ⟨p,h⟩ := mem_filter.mp h
        exact card_pos.mpr ⟨(z,y),mem_filter.mpr ⟨mem_product.mpr (mem_product.mp p).symm,by simpa only [inter_comm] using h⟩⟩
    omega
  · have pay := sum_le_sum (s:=(univ : Finset (Fin 5))) fun i _ => (bill i).2.2 four
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sum_add_distrib,←mul_sum] at pay
    change 5*18≤2*prod+5*s at pay
    omega

#print axioms sparse_nonbipartite_cut

/-- For any adjacent root pair with a six-vertex residual, failure of
the global cut now forces a bipartite residual with at most five edges. -/
theorem sparse_bipartite_necessary (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (G.induce (R:Set V)).edgeFinset.card≤5 ∧
    ∃ c : V → Bool,∀ x∈R,∀ y∈R,G.Adj x y → c x≠c y := by
  intro R six bad
  have bound : (G.induce (R:Set V)).edgeFinset.card≤5 := by
    by_contra! many
    exact bad (CommonLeaves.six_or_more_cut G sat order mass cap uv six many)
  refine ⟨bound,?_⟩
  by_contra non
  exact bad (sparse_nonbipartite_cut G sat order mass cap uv six bound non)

#print axioms sparse_bipartite_necessary
end Erdos23AdjacentNine.FiveFringe
