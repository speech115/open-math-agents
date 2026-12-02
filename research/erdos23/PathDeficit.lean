import IsolateWidth

/-! Two isolated vertices and a four-vertex path among six common nonneighbours.
Orient each end edge independently and allow the middle edge to be monochromatic. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PathDeficit
open Broom (Counts)
open private mask mask_add mask_disjoint mono loss_on_union neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private NineCover.proper from NineReroot
open private FourBlocks.vertex from FourBlocks
open private HubStar.root_sizes HubStar.touches from HubStar
open private SquareTwo.confined from SquareTwo
open private internal_sum from AdjacentNine
open private IsolateWidth.rows IsolateWidth.row_mem IsolateWidth.fits IsolateWidth.edgeCost from IsolateWidth
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private def scores (D K : ℕ) : List (ℕ×ℕ) := do
  let p ← IsolateWidth.rows D 7
  let q ← IsolateWidth.rows (D-p.d) 6
  guard (decide (p.a+q.a≤7 ∧ p.b+q.b≤7 ∧ p.a*p.b+q.a*q.b≤K))
  pure (p.d+q.d,IsolateWidth.edgeCost p q)

private theorem score_mem (D K : ℕ) (p q : Counts) (dp : p.d+q.d≤D)
    (sp : p.a+p.b+p.d=7) (sq : q.a+q.b+q.d=6) (ok : IsolateWidth.fits K p q) :
    (p.d+q.d,IsolateWidth.edgeCost p q)∈scores D K := by
  unfold scores
  apply List.mem_flatMap.mpr ⟨p,IsolateWidth.row_mem _ _ _ (by omega) sp,?_⟩
  apply List.mem_flatMap.mpr ⟨q,IsolateWidth.row_mem _ _ _ (by omega) sq,?_⟩
  change p.a+q.a≤7 ∧ p.b+q.b≤7 ∧ p.a*p.b+q.a*q.b≤K at ok
  simp [ok]

private def exceptional (D t lo hi : ℕ) : Prop :=
  t=0 ∧ 1≤D ∧ (if D=2 then 2≤lo ∧ 3≤hi else 3≤lo ∧ hi=4) ∧ (D=3 → lo=4)
private instance (D t lo hi : ℕ) : Decidable (exceptional D t lo hi) := by unfold exceptional; infer_instance

private def audit (D hi : ℕ) :=
  let pairs := (scores D (23-D-hi)).eraseDups
  pairs.all fun x => pairs.all fun y => (List.range (hi+1)).all fun lo =>
    let t := D-x.1-y.1
    decide (x.1+y.1≤D → 2*(lo+hi)+t≤16 →
      (lo+hi+x.2+y.2+1≤17 ∨ exceptional D t lo hi) ∧
      (2≤t → lo+hi+x.2+y.2+1≤16))

set_option maxHeartbeats 2500000 in
private theorem checked : ∀ D hi : Fin 5,audit D.val hi.val=true := by
  intro D hi
  fin_cases D <;> fin_cases hi <;> decide +kernel

private theorem combine (D lo hi t : ℕ) (small : D≤4) (width : hi≤4) (sorted : lo≤hi)
    (p q r s : Counts) (defects : p.d+q.d+(r.d+s.d)+t=D) (budget : 2*(lo+hi)+t≤16)
    (sp : p.a+p.b+p.d=7) (sq : q.a+q.b+q.d=6)
    (sr : r.a+r.b+r.d=7) (ss : s.a+s.b+s.d=6)
    (ep : IsolateWidth.fits (23-D-hi) p q) (er : IsolateWidth.fits (23-D-hi) r s) :
    let cost := lo+hi+IsolateWidth.edgeCost p q+IsolateWidth.edgeCost r s+1
    (cost≤17 ∨ exceptional D t lo hi) ∧ (2≤t → cost≤16) := by
  have ck := checked ⟨D,by omega⟩ ⟨hi,by omega⟩
  change audit D hi=true at ck
  unfold audit at ck
  have l := List.all_eq_true.mp ck _ (List.mem_eraseDups.mpr (score_mem D _ p q (by omega) sp sq ep))
  have r' := List.all_eq_true.mp l _ (List.mem_eraseDups.mpr (score_mem D _ r s (by omega) sr ss er))
  have h := List.all_eq_true.mp r' lo (List.mem_range.mpr (by omega))
  have eq : D-(p.d+q.d)-(r.d+s.d)=t := by omega
  exact eq ▸ (of_decide_eq_true h (by omega) (by simpa [eq] using budget))

private theorem extend (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (g : V → Bool) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    ∃ c : V → Bool, lossOn G univ c=lossOn G R g+2*(∑ x∈R,if g x then (mask G A x).card else (mask G B x).card) := by
  classical
  intro A B W R
  let c (x : V) := if x∈R then g x else decide (x∈A)
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have ca (x) (xm : x∈A) : c x=true := by
    have h : x∈W := mem_union_left _ xm
    simp [c,R,h,xm]
  have cb (x) (xm : x∈B) : c x=false := by
    have h : x∈W := mem_union_right _ xm
    have na : x∉A := fun a => Finset.disjoint_left.mp ab a xm
    simp [c,R,h,na]
  have cr (x) (xm : x∈R) : c x=g x := if_pos xm
  have root := NineCover.proper G A B (fun x xm y ym => neighbor_independent G ht u x y xm ym)
    (fun x xm y ym => neighbor_independent G ht v x y xm ym)
  have cw (x) (xm : x∈W) : c x=decide (x∈A) := if_neg (fun h => (mem_compl.mp h) xm)
  have zero (S : Finset V) (proper : ∀ x∈S,∀ y∈S,G.Adj x y → c x≠c y) : lossOn G S c=0 := by
    exact sum_eq_zero fun x xm => sum_eq_zero fun y ym => if_neg (fun h => proper x xm y ym h.1 h.2)
  have zw := zero W (fun x xm y ym h => by rw [cw x xm,cw y ym]; exact root x xm y ym h)
  have zr : lossOn G R c=lossOn G R g := sum_congr rfl fun x xm => sum_congr rfl fun y ym => by simp [mono,cr x xm,cr y ym]
  have row (x) (xm : x∈R) : (∑ y∈W,mono G c x y)=if g x then (mask G A x).card else (mask G B x).card := by
    unfold mono
    rw [sum_boole,Nat.cast_id]
    cases gx : g x
    · change (W.filter _).card=(mask G B x).card
      congr 1; ext y
      by_cases a : y∈A
      · have b : y∉B := Finset.disjoint_left.mp ab a
        simp [mask,b,cr x xm,gx,ca y a]
      · by_cases b : y∈B
        · simp [mask,W,a,b,cr x xm,gx,cb y b]
        · simp [mask,W,a,b]
    · change (W.filter _).card=(mask G A x).card
      congr 1; ext y
      by_cases b : y∈B
      · have a : y∉A := fun h => Finset.disjoint_left.mp ab h b
        simp [mask,a,cr x xm,gx,cb y b]
      · by_cases a : y∈A
        · simp [mask,W,a,b,cr x xm,gx,ca y a]
        · simp [mask,W,a,b]
  have cut := loss_on_union G W R disjoint_compl_right c
  rw [show W∪R=univ from union_compl _,zw,zr,sum_congr rfl row] at cut
  exact ⟨c,by omega⟩


/-- Labels 0 and 1 are isolated. The other four form the path 2,3,4,5. -/
def pathNeighbors (i : Fin 6) : Finset (Fin 6) := ![∅,∅,{3},{2,4},{3,5},{4}] i
private def degrees : Fin 6 → ℕ := ![0,0,1,2,2,1]
private def tint (z w e t : Bool) : Fin 6 → Bool := ![z,w,e,!e,!t,t]

private theorem path_bound (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (f : Fin 6 → V) (inj : Function.Injective f) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let D := ∑ i∈R,(8-G.degree i)
    let width (i : Fin 6) := min (G.neighborFinset (f i)∩A).card (G.neighborFinset (f i)∩B).card
    let t := (8-G.degree (f 0))+(8-G.degree (f 1))
    R=univ.image f → (∀ i j,G.Adj (f i) (f j) ↔ j∈pathNeighbors i) →
    ∃ c : V → Bool,(lossOn G univ c≤34 ∨ exceptional D t (min (width 0) (width 1)) (max (width 0) (width 1))) ∧
      (2≤t → lossOn G univ c≤32) := by
  classical
  intro A B R D width t cover shape
  have six : R.card=6 := by rw [cover,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let r (i : Fin 6) := FourBlocks.vertex G A B (f i)
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have pull (F : V → ℕ) : (∑ i∈R,F i)=∑ j,F (f j) := by rw [cover,sum_image fun _ _ _ _ eq => inj eq]
  have count (i : Fin 6) : (mask G R (f i)).card=degrees i := by
    have eq : mask G R (f i)=(pathNeighbors i).image f := by
      ext w
      constructor
      · intro m
        obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ (mem_inter.mp m).2)
        exact mem_image_of_mem f ((shape i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
      · intro m
        obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((shape i j).mpr jm),inside j⟩
    rw [eq,card_image_of_injective _ inj]
    exact (by decide : ∀ j : Fin 6,(pathNeighbors j).card=degrees j) i
  have e3 : (G.induce (R:Set V)).edgeFinset.card=3 := by
    have vol := FiveHighParts.induced_volume G R
    change (∑ i∈R,(mask G R i).card)=_ at vol
    rw [pull] at vol
    simp only [count] at vol
    rw [show (∑ j,degrees j)=6 by decide] at vol
    omega
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have small : D≤4 := (sum_le_sum_of_subset (f:=fun i => 8-G.degree i) (subset_univ R)).trans (by omega)
  have ds : (r 0).d+(r 1).d+(r 2).d+(r 3).d+(r 4).d+(r 5).d=D := by
    have h := pull (fun w => 8-G.degree w)
    simp only [Fin.sum_univ_succ] at h
    change D=(r 0).d+((r 1).d+((r 2).d+((r 3).d+((r 4).d+((r 5).d+0))))) at h
    omega
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have split (i) : (r i).a+(r i).b+(r i).d+degrees i=8 := by
    have h := mask_add G (f i) (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G (f i) A B sep,count] at h
    change (G.neighborFinset (f i)∩univ).card=(r i).a+(r i).b+degrees i at h
    rw [inter_univ,G.card_neighborFinset_eq_degree] at h
    have d : (r i).d+G.degree (f i)=8 := Nat.sub_add_cancel (cap _)
    omega
  let lo := min (width 0) (width 1)
  let hi := max (width 0) (width 1)
  have condition (i j : Fin 6) (ij : j∈pathNeighbors i) : IsolateWidth.fits (23-D-hi) (r i) (r j) := by
    have e := (shape i j).mpr ij
    have priceAt (k : Fin 6) (iso : degrees k=0) : (r i).a*(r i).b+(r j).a*(r j).b+width k+D≤23 := by
      have empty : G.neighborFinset (f k)∩R=∅ := card_eq_zero.mp ((count k).trans iso)
      have price := IsolateWidth.isolate_width_budget G sat mass.ge cap uv six (f k) (inside k) empty (f i) (inside i) (f j) (inside j) e
      change (r i).a*(r i).b+(r j).a*(r j).b+width k+D+(G.induce (R:Set V)).edgeFinset.card≤26 at price
      rw [e3] at price
      omega
    have price0 := priceAt 0 (by decide)
    have price1 := priceAt 1 (by decide)
    dsimp only [hi] at *
    have side (K : Finset V) (t : V) (tm : t∈K) (kc : K.card≤8) (no : ∀ s : Fin 6,¬G.Adj (f s) t) :
        (mask G K (f i)).card+(mask G K (f j)).card≤7 := by
      have inc (s) : mask G K (f s)⊆K.erase t := fun x m =>
        mem_erase.mpr ⟨fun eq => no s (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1),(mem_inter.mp m).2⟩
      have le := card_le_card (union_subset (inc i) (inc j))
      rw [card_union_of_disjoint (mask_disjoint G sat.prop K e),card_erase_of_mem tm] at le; omega
    refine ⟨side A v ((G.mem_neighborFinset _ _).mpr uv) (by simpa [A] using cap u) ?_,
      side B u ((G.mem_neighborFinset _ _).mpr uv.symm) (by simpa [B] using cap v) ?_,by omega⟩
    · exact fun s h => (mem_compl.mp (inside s)) (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm))
    · exact fun s h => (mem_compl.mp (inside s)) (mem_union_left _ ((G.mem_neighborFinset _ _).mpr h.symm))
  have s0 := split 0
  change (r 0).a+(r 0).b+(r 0).d+0=8 at s0
  have s1 := split 1
  change (r 1).a+(r 1).b+(r 1).d+0=8 at s1
  have s2 := split 2
  change (r 2).a+(r 2).b+(r 2).d+1=8 at s2
  have s3 := split 3
  change (r 3).a+(r 3).b+(r 3).d+2=8 at s3
  have s4 := split 4
  change (r 4).a+(r 4).b+(r 4).d+2=8 at s4
  have s5 := split 5
  change (r 5).a+(r 5).b+(r 5).d+1=8 at s5
  have costWidth (k : Fin 6) : 2*width k≤(r k).a+(r k).b := by
    change 2*min (r k).a (r k).b≤_; omega
  have w0 := costWidth 0
  have w1 := costWidth 1
  have ws : lo+hi=width 0+width 1 := by dsimp only [lo,hi]; omega
  have td : t=(r 0).d+(r 1).d := rfl
  have price := combine D lo hi t small (by dsimp [hi]; omega) (by dsimp [lo,hi]; omega)
    (r 2) (r 3) (r 5) (r 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (condition 2 3 (by decide)) (condition 5 4 (by decide))
  have choose (a b : ℕ) : ∃ t : Bool,(if t then a else b)=min a b := by
    by_cases h : a≤b
    · exact ⟨true,by simp [h]⟩
    · exact ⟨false,by simp [Nat.min_def,h]⟩
  obtain ⟨z,zw⟩ := choose (r 0).a (r 0).b
  obtain ⟨w,ww⟩ := choose (r 1).a (r 1).b
  obtain ⟨e,ew⟩ := choose ((r 2).a+(r 3).b) ((r 2).b+(r 3).a)
  obtain ⟨h,hw⟩ := choose ((r 5).a+(r 4).b) ((r 5).b+(r 4).a)
  let g (v : V) := decide (v∈(univ.filter fun i => tint z w e h i=true).image f)
  have gf (i : Fin 6) : g (f i)=tint z w e h i := by simp [g,inj.eq_iff]
  obtain ⟨c,hc⟩ := extend G sat.prop uv g
  change lossOn G univ c=lossOn G R g+2*(∑ i∈R,if g i then (mask G A i).card else (mask G B i).card) at hc
  have localCost : lossOn G R g≤2 := by
    unfold lossOn
    rw [pull]
    simp_rw [pull]
    simp only [mono,shape,gf]
    exact (by decide : ∀ z w e h : Bool,(∑ i,∑ j,if j∈pathNeighbors i ∧ tint z w e h i=tint z w e h j then (1:ℕ) else 0)≤2) z w e h
  rw [pull] at hc
  change lossOn G univ c=lossOn G R g+2*(∑ i,if g (f i) then (r i).a else (r i).b) at hc
  simp only [gf,Fin.sum_univ_succ] at hc
  change (if z then (r 0).a else (r 0).b)=width 0 at zw
  change (if w then (r 1).a else (r 1).b)=width 1 at ww
  have bound : lossOn G univ c≤2*(lo+hi+IsolateWidth.edgeCost (r 2) (r 3)+IsolateWidth.edgeCost (r 5) (r 4)+1) := by
    rw [ws,←zw,←ww]
    unfold IsolateWidth.edgeCost
    rw [←ew,←hw]
    cases e <;> cases h <;> simp [tint] at hc ⊢ <;> omega
  exact ⟨c,price.1.imp (by omega) id,fun h => by have := price.2 h; omega⟩

private theorem leak (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card≤5 →
    (∀ x : V,(G.neighborFinset x∩R).card≤4) →
    ∀ z∈R,G.neighborFinset z∩R=∅ → G.degree z=8 → ∃ x∈G.neighborFinset z,5≤(G.neighborFinset x∩R).card+(8-G.degree x) := by
  classical
  intro A B W R six few residual z zr iso dz
  by_contra! noLeak
  change mask G R z=∅ at iso
  change ∀ x,(mask G R x).card≤4 at residual
  let N := G.neighborFinset z
  have nsize : N.card=8 := (G.card_neighborFinset_eq_degree _).trans dz
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have account (x) : (mask G A x).card+(mask G B x).card+(mask G R x).card=G.degree x := by
    have h := mask_add G x W R (show Disjoint W R from disjoint_compl_right)
    rw [show W∪R=univ from union_compl _,show W=A∪B from rfl,mask_add G x A B sep] at h
    simpa [mask] using h.symm
  have sides := account z
  rw [iso,card_empty,add_zero,dz] at sides
  obtain ⟨du,dv⟩ := HubStar.root_sizes G sat.prop order cap uv six
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans du
  have bc : B.card=8 := (G.card_neighborFinset_eq_degree _).trans dv
  have apos := HubStar.touches G sat uv zr
  have rev : z∈(B∪A)ᶜ := by rwa [union_comm]
  have bpos := HubStar.touches G sat uv.symm rev
  have onside (r x : V) (xr : x∈G.neighborFinset r) : mask G (G.neighborFinset r) x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G sat.prop r x y xr (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have bound (X : Finset V) (sz : X.card=8) (x : V) (xz : x∈N)
      (count : (mask G X x).card+(mask G R x).card=G.degree x) :
      mask G X z⊆X\G.neighborFinset x ∧ (X\G.neighborFinset x).card≤4 := by
    have sub : mask G X z⊆X\G.neighborFinset x := fun y ym => mem_sdiff.mpr ⟨(mem_inter.mp ym).2,
      fun yx => neighbor_independent G sat.prop z x y xz (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp yx)⟩
    have h := card_sdiff_add_card_inter X (G.neighborFinset x)
    rw [inter_comm,sz] at h
    change _+(mask G X x).card=8 at h
    have := residual x
    have clean := noLeak x xz
    change (mask G R x).card+(8-G.degree x)<5 at clean
    have dx := cap x
    exact ⟨sub,by omega⟩
  have fromA (x) (xm : x∈mask G A z) := bound B bc x (mem_inter.mp xm).1 (by
    have h := account x
    rwa [onside u x (mem_inter.mp xm).2,card_empty,zero_add] at h)
  have fromB (x) (xm : x∈mask G B z) := bound A ac x (mem_inter.mp xm).1 (by
    have h := account x
    rwa [onside v x (mem_inter.mp xm).2,card_empty,add_zero] at h)
  obtain ⟨a,am⟩ := card_pos.mp apos
  obtain ⟨b,bm⟩ := card_pos.mp bpos
  have la := (card_le_card (fromB b bm).1).trans (fromB b bm).2
  have lb := (card_le_card (fromA a am).1).trans (fromA a am).2
  have conf := SquareTwo.confined G sat uv iso
    (fun x xm => (eq_of_subset_of_card_le (fromA x xm).1 (by have := (fromA x xm).2; omega)).symm)
    (fun x xm => (eq_of_subset_of_card_le (fromB x xm).1 (by have := (fromB x xm).2; omega)).symm)
  let d (x : V) := 8-G.degree x
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have pay := sum_le_sum_of_subset (f:=d) (subset_univ R)
  change (∑ x∈R,d x)≤∑ x,(8-G.degree x) at pay
  have row (r) : (mask G W r).card+(mask G R r).card+d r=8 := by
    have h := mask_add G r W R (show Disjoint W R from disjoint_compl_right)
    rw [show W∪R=univ from union_compl _] at h
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree] at h
    have t := Nat.sub_add_cancel (cap r)
    dsimp only [d,mask]; omega
  have tally := sum_congr (s₁:=R) rfl fun r _ => row r
  have volume : (∑ x∈R,(mask G R x).card)=2*_ := FiveHighParts.induced_volume G R
  simp only [sum_add_distrib,volume,sum_const,six,Nat.nsmul_eq_mul] at tally
  have small := sum_le_sum (s:=R) (f:=fun r => (mask G W r).card) (g:=fun r => (mask G N r).card)
    fun r rm => card_le_card (fun _ tm => mem_inter.mpr ⟨(mem_inter.mp tm).1,conf r rm tm⟩)
  rw [internal_sum G R N] at small
  have lim := sum_le_sum (s:=N) (f:=fun r => (mask G R r).card) (g:=fun _ => 4) (fun r _ => residual r)
  rw [sum_const,nsize,Nat.nsmul_eq_mul] at lim
  omega

/-- With at most five edges in the residual and at most four residual neighbours
per vertex, an isolated vertex of degree eight must see a deficient vertex. -/
theorem full_isolate_neighbour (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card≤5 →
    (∀ x : V,(G.neighborFinset x∩R).card≤4) →
    ∀ z∈R,G.neighborFinset z∩R=∅ → G.degree z=8 → ∃ x∈G.neighborFinset z,G.degree x<8 := by
  intro A B W R six few width z zr iso dz
  obtain ⟨x,xn,h⟩ := leak G sat order mass cap uv six few width z zr iso dz
  change 5≤(G.neighborFinset x∩R).card+(8-G.degree x) at h
  exact ⟨x,xn,by have := width x; omega⟩

#print axioms full_isolate_neighbour

/-- Independent orientations of the two end edges yield a cut of size at most
seventeen if either isolate is deficient or every residual vertex has degree eight.
A combined deficit of at least two at the isolates improves the bound to sixteen. -/
theorem path_cut_of_deficit (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ f : Fin 6 → V, Function.Injective f → R=univ.image f →
    (∀ i j,G.Adj (f i) (f j) ↔ j∈pathNeighbors i) →
    let t := (8-G.degree (f 0))+(8-G.degree (f 1))
    (0<t ∨ (∑ i∈R,(8-G.degree i))=0) →
    ∃ c : V → Bool,lossOn G univ c≤34 ∧ (2≤t → lossOn G univ c≤32) := by
  intro R f inj cover shape t eligible
  obtain ⟨c,cut,better⟩ := path_bound G sat order mass cap uv f inj cover shape
  refine ⟨c,cut.resolve_right ?_,better⟩
  intro exc
  obtain ⟨zero,pos,_⟩ := exc
  change t=0 at zero
  change 1≤∑ i∈R,(8-G.degree i) at pos
  omega

#print axioms path_cut_of_deficit

private theorem capacity (R : Finset V) (f : Fin 6 → V) (inj : Function.Injective f)
    (cover : R=univ.image f) (ht : G.CliqueFree 3) (shape : ∀ i j,G.Adj (f i) (f j) ↔ j∈pathNeighbors i) (x : V) :
    (G.neighborFinset x∩R).card+(if G.Adj x (f 0) then 0 else 1)+(if G.Adj x (f 1) then 0 else 1)≤4 := by
  classical
  let J := univ.filter fun i => G.Adj x (f i)
  have equal : G.neighborFinset x∩R=J.image f := by
    ext y
    simp only [cover,J,mem_inter,mem_image,mem_univ,true_and,mem_filter,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨xy,i,rfl⟩; exact ⟨i,xy,rfl⟩
    · rintro ⟨i,xi,rfl⟩; exact ⟨xi,i,rfl⟩
  rw [equal,card_image_of_injective _ inj,show J=univ.filter (fun i => G.Adj x (f i)) from rfl,card_filter]
  have exclude (i j : Fin 6) (edge : j∈pathNeighbors i) : ¬(G.Adj x (f i) ∧ G.Adj x (f j)) :=
    fun h => neighbor_independent G ht x _ _ ((G.mem_neighborFinset _ _).mpr h.1)
      ((G.mem_neighborFinset _ _).mpr h.2) ((shape i j).mpr edge)
  have e := exclude 2 3 (by decide)
  have h := exclude 5 4 (by decide)
  simp only [Fin.sum_univ_succ]
  change (if G.Adj x (f 0) then 1 else 0)+((if G.Adj x (f 1) then 1 else 0)+
    ((if G.Adj x (f 2) then 1 else 0)+((if G.Adj x (f 3) then 1 else 0)+
    ((if G.Adj x (f 4) then 1 else 0)+((if G.Adj x (f 5) then 1 else 0)+0)))))+(if G.Adj x (f 0) then 0 else 1)+(if G.Adj x (f 1) then 0 else 1)≤4
  clear * - e h
  split_ifs <;> first | decide | tauto

/-- A counterexample with this path has two degree-eight isolates. Between one
and three units of degree deficit lie in the residual. The side widths satisfy
the additional restrictions recorded for each remaining deficit. -/
theorem path_obstruction (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let D := ∑ i∈R,(8-G.degree i)
    ∀ f : Fin 6 → V, Function.Injective f → R=univ.image f →
    (∀ i j,G.Adj (f i) (f j) ↔ j∈pathNeighbors i) →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    let width (i : Fin 6) := min (G.neighborFinset (f i)∩A).card (G.neighborFinset (f i)∩B).card
    let lo := min (width 0) (width 1)
    let hi := max (width 0) (width 1)
    G.degree (f 0)=8 ∧ G.degree (f 1)=8 ∧ 1≤D ∧ D≤3 ∧
    (D=1 → 3≤lo ∧ hi=4) ∧ (D=2 → 2≤lo ∧ 3≤hi) ∧ (D=3 → lo=4 ∧ hi=4) := by
  classical
  intro A B R D f inj cover shape bad width lo hi
  obtain ⟨c,cut,_⟩ := path_bound G sat order mass cap uv f inj cover shape
  obtain ⟨tz,pos,hwidth,hthree⟩ := cut.resolve_left (fun h => bad ⟨c,h⟩)
  change 1≤D at pos
  change (if D=2 then 2≤lo ∧ 3≤hi else 3≤lo ∧ hi=4) at hwidth
  change D=3 → lo=4 at hthree
  have d0 := cap (f 0)
  have d1 := cap (f 1)
  have full : G.degree (f 0)=8 ∧ G.degree (f 1)=8 := by omega
  have six : R.card=6 := by rw [cover,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ _)
  have iso : G.neighborFinset (f 0)∩R=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x xm
    obtain ⟨j,_,e⟩ := mem_image.mp (cover ▸ (mem_inter.mp xm).2)
    have a := (shape 0 j).mp ((G.mem_neighborFinset _ _).mp (e.symm ▸ (mem_inter.mp xm).1))
    exact (notMem_empty j) a
  have widthCap (x : V) : (G.neighborFinset x∩R).card≤4 := by
    have := capacity G R f inj cover sat.prop shape x; omega
  have few := TreeOverlap.at_most_three_residual_edges G sat order mass cap uv six bad
  obtain ⟨x,xz,dx⟩ := full_isolate_neighbour G sat order mass cap uv six (few.trans (by decide)) widthCap (f 0) (inside 0) iso full.1
  have outside : x∉R := fun xm => notMem_empty x (iso ▸ (mem_inter.mpr ⟨xz,xm⟩ : x∈G.neighborFinset (f 0)∩R))
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have pay := sum_le_sum_of_subset (f:=fun i => 8-G.degree i) (subset_univ (insert x R))
  rw [sum_insert outside] at pay
  change (8-G.degree x)+D≤_ at pay
  exact ⟨full.1,full.2,pos,by omega,fun h => by simpa [h] using hwidth,
    fun h => by simpa [h] using hwidth,fun h => ⟨hthree h,(by simpa [h] using hwidth : 3≤lo ∧ hi=4).2⟩⟩

#print axioms path_obstruction

-- Summing the missing cross pairs incident to each side of an isolated
-- vertex bounds the product of its two side widths.
private theorem balanced (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    R.card=6 → 2≤∑ i∈R,(8-G.degree i) → (∀ x,(mask G R x).card≤4) →
    ∀ z∈R,mask G R z=∅ → G.degree z=8 →
    (mask G A z).card=4 ∧ (mask G B z).card=4 ∧
    ∀ x∈G.neighborFinset z,4≤(mask G R x).card+(8-G.degree x) := by
  classical
  intro A B W R six two width z zr iz dz
  let N := G.neighborFinset z
  let L := mask G A z
  let T := mask G B z
  let k (x : V) := (mask G R x).card
  let d (x : V) := 8-G.degree x
  let price (x : V) := if x∈A then (B\G.neighborFinset x).card else (A\G.neighborFinset x).card
  have sub : N⊆W := by
    intro x xm; by_contra h
    exact notMem_empty x (iz ▸ (mem_inter.mpr ⟨xm,mem_compl.mpr h⟩ : x∈G.neighborFinset z∩R))
  have ns : N.card=8 := (G.card_neighborFinset_eq_degree _).trans dz
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  obtain ⟨du,dv⟩ := HubStar.root_sizes G sat.prop order cap uv six
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans du
  have bc : B.card=8 := (G.card_neighborFinset_eq_degree _).trans dv
  have account (x) : (mask G A x).card+(mask G B x).card+k x=G.degree x := by
    have h := mask_add G x W R (show Disjoint W R from disjoint_compl_right)
    rw [show W∪R=univ from union_compl _,show W=A∪B from rfl,mask_add G x A B sep] at h
    simpa [mask,k] using h.symm
  have sides := account z
  rw [show k z=0 from congrArg card iz,dz,add_zero] at sides
  change L.card+T.card=8 at sides
  have count := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at count
  have total : (∑ x,d x)=4 := by dsimp only [d]; omega
  have parts : (∑ x∈W,d x)+(∑ x∈R,d x)=∑ x,d x := by
    rw [←sum_union (show Disjoint W R from disjoint_compl_right),show W∪R=univ from union_compl _]
  have ext : (∑ x∈W,d x)≤2 := by have h : 2≤∑ x∈R,d x := two; omega
  have pay (S : Finset V) (hs : S⊆W) : (∑ x∈S,d x)≤2 := (sum_le_sum_of_subset (f:=d) hs).trans ext
  have onside (r x : V) (xr : x∈G.neighborFinset r) : mask G (G.neighborFinset r) x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G sat.prop r x y xr (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have pA (x) (xa : x∈A) : price x=(B\G.neighborFinset x).card := if_pos xa
  have pB (x) (xb : x∈B) : price x=(A\G.neighborFinset x).card := if_neg (fun a => Finset.disjoint_left.mp sep a xb)
  have exactPrice (x) (xw : x∈W) : price x=k x+d x := by
    have cnt := account x
    have deg := cap x
    rcases mem_union.mp xw with xa|xb
    · rw [onside u x xa,card_empty,zero_add] at cnt
      have h := card_sdiff_add_card_inter B (G.neighborFinset x)
      rw [inter_comm,bc] at h
      change _+(mask G B x).card=8 at h
      rw [pA x xa]; dsimp only [d]; omega
    · rw [onside v x xb,card_empty,add_zero] at cnt
      have h := card_sdiff_add_card_inter A (G.neighborFinset x)
      rw [inter_comm,ac] at h
      change _+(mask G A x).card=8 at h
      rw [pB x xb]; dsimp only [d]; omega
  have away (S : Finset V) (x) (xn : x∈N) : mask G S z⊆S\G.neighborFinset x := fun y ym =>
    mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun xy => neighbor_independent G sat.prop z x y xn
      (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp xy)⟩
  have sideA (x) (xm : x∈L) : T.card≤price x := by rw [pA x (mem_inter.mp xm).2]; exact card_le_card (away B x (mem_inter.mp xm).1)
  have sideB (x) (xm : x∈T) : L.card≤price x := by rw [pB x (mem_inter.mp xm).2]; exact card_le_card (away A x (mem_inter.mp xm).1)
  change ∀ x,k x≤4 at width
  have sideBound (S : Finset V) (hS : S⊆N) (m : ℕ) (h : ∀ x∈S,m≤price x) : S.card*m≤S.card*4+2 := by
    have q := sum_le_sum (s:=S) (f:=fun _ => m) (g:=fun x => 4+d x) (by
      intro x xm; have := h x xm; have := width x; have := exactPrice x (sub (hS xm)); omega)
    rw [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at q
    have := pay S (hS.trans sub); omega
  have ba := sideBound L inter_subset_left T.card sideA
  have bb := sideBound T inter_subset_left L.card sideB
  have left : 0<L.card := HubStar.touches G sat uv zr
  have right : 0<T.card := HubStar.touches G sat uv.symm (by rwa [union_comm] : z∈(B∪A)ᶜ)
  have check : ∀ a b : Fin 9,0<a.val → 0<b.val → a.val+b.val=8 →
      a.val*b.val≤a.val*4+2 → b.val*a.val≤b.val*4+2 → a.val=4 ∧ b.val=4 := by decide
  obtain ⟨ls,ts⟩ := check ⟨L.card,by omega⟩ ⟨T.card,by omega⟩ left right sides ba bb
  refine ⟨ls,ts,?_⟩
  intro x xn
  change 4≤k x+d x
  have h := exactPrice x (sub xn)
  rcases mem_union.mp (sub xn) with xa|xb
  · have := sideA x (mem_inter.mpr ⟨xn,xa⟩); change T.card=4 at ts; omega
  · have := sideB x (mem_inter.mpr ⟨xn,xb⟩); change L.card=4 at ls; omega

/-- If at least two units of degree deficit lie in the residual of a path
counterexample, its isolates have precisely the same eight neighbours,
four on each root side. -/
theorem path_twin_isolates (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    ∀ f : Fin 6 → V, Function.Injective f → R=univ.image f →
    (∀ i j,G.Adj (f i) (f j) ↔ j∈pathNeighbors i) →
    2≤∑ i∈R,(8-G.degree i) → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    G.neighborFinset (f 0)=G.neighborFinset (f 1) ∧
    (G.neighborFinset (f 0)∩A).card=4 ∧ (G.neighborFinset (f 0)∩B).card=4 := by
  classical
  intro A B R f inj cover shape two bad
  obtain ⟨d0,d1,_⟩ := path_obstruction G sat order mass cap uv f inj cover shape bad
  have six : R.card=6 := by rw [cover,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ _)
  have iso (i : Fin 6) (ei : pathNeighbors i=∅) : G.neighborFinset (f i)∩R=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x xm
    obtain ⟨j,_,eq⟩ := mem_image.mp (cover ▸ (mem_inter.mp xm).2)
    exact notMem_empty j (ei ▸ (shape i j).mp ((G.mem_neighborFinset _ _).mp (eq.symm ▸ (mem_inter.mp xm).1)))
  let k (x : V) := (G.neighborFinset x∩R).card
  let d (x : V) := 8-G.degree x
  have bounds (x) : k x+(if G.Adj x (f 0) then 0 else 1)+(if G.Adj x (f 1) then 0 else 1)≤4 :=
    capacity G R f inj cover sat.prop shape x
  have width (x) : k x≤4 := by have := bounds x; omega
  have z := iso 0 (by decide)
  have w := iso 1 (by decide)
  obtain ⟨la,lb,bz⟩ := balanced G sat order mass cap uv six two width (f 0) (inside 0) z d0
  obtain ⟨_,_,bw⟩ := balanced G sat order mass cap uv six two width (f 1) (inside 1) w d1
  refine ⟨?_,la,lb⟩
  by_contra ne
  let N := G.neighborFinset (f 0)
  let T := G.neighborFinset (f 1)
  have sz : N.card=T.card := by simp [N,T,d0,d1]
  have xdiff : ¬N⊆T := fun h => ne (eq_of_subset_of_card_le h sz.ge)
  have ydiff : ¬T⊆N := fun h => ne (eq_of_subset_of_card_le h sz.le).symm
  obtain ⟨x,xn,xt⟩ := Finset.not_subset.mp xdiff
  obtain ⟨y,yt,yn⟩ := Finset.not_subset.mp ydiff
  have xy : x≠y := fun eq => xt (eq ▸ yt)
  have atx := bounds x
  have aty := bounds y
  have nt : ¬G.Adj x (f 1) := fun e => xt ((G.mem_neighborFinset _ _).mpr e.symm)
  have nn : ¬G.Adj y (f 0) := fun e => yn ((G.mem_neighborFinset _ _).mpr e.symm)
  rw [if_neg nt] at atx
  rw [if_neg nn] at aty
  have lowX : k x≤3 := by omega
  have lowY : k y≤3 := by omega
  have dx : 1≤d x := by have h : 4≤k x+d x := bz x xn; omega
  have dy : 1≤d y := by have h : 4≤k y+d y := bw y yt; omega
  have few := TreeOverlap.at_most_three_residual_edges G sat order mass cap uv six bad
  obtain ⟨p,pn,hp⟩ := leak G sat order mass cap uv six (few.trans (by decide)) width (f 0) (inside 0) z d0
  change 5≤k p+d p at hp
  have dp : 1≤d p := by have := width p; omega
  have off (i r : V) (empty : G.neighborFinset i∩R=∅) (ir : r∈G.neighborFinset i) : r∉R :=
    fun h => notMem_empty r (empty ▸ (mem_inter.mpr ⟨ir,h⟩ : r∈G.neighborFinset i∩R))
  have xr := off _ _ z xn
  have yr := off _ _ w yt
  have pr := off _ _ z pn
  have py : p≠y := fun eq => yn (eq ▸ pn)
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have pay (S : Finset V) : (∑ i∈S,d i)≤4 := (sum_le_sum_of_subset (f:=d) (subset_univ S)).trans (by dsimp only [d]; omega)
  change 2≤∑ i∈R,d i at two
  by_cases eq : p=x
  · subst p
    have h := pay (insert x (insert y R))
    rw [sum_insert (by simp [xy,xr]),sum_insert yr] at h; omega
  · have h := pay (insert p (insert x (insert y R)))
    rw [sum_insert (by simp [eq,py,pr]),sum_insert (by simp [xy,xr]),sum_insert yr] at h; omega

#print axioms path_twin_isolates

end Erdos23AdjacentNine.PathDeficit
