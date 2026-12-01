import FiveCut
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! Residual configurations with six edges and a vertex of residual degree four. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint Independent neighbor_independent residual_edge_frame volume_peel
  independent_zero arc mono hits insert_loss internal_sum star_of_no_matching from AdjacentNine
open private FiveHighParts.induced_volume from AdjacentNine
open private meets_two_edges from FiveResidual
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem remove_vertex_volume (F : Finset V) {s : V} (sf : s∈F) :
    (∑ x∈F,(mask G F x).card)=(∑ x∈F.erase s,(mask G (F.erase s) x).card)+2*(mask G F s).card := by
  classical
  let K := F.erase s
  have sep : Disjoint K {s} := disjoint_singleton_right.mpr (notMem_erase s F)
  have join : K∪{s}=F := by ext i; simp [K]; grind
  have peel := volume_peel G K {s} sep
  rw [join,sum_singleton,show mask G {s} s=∅ by ext; simp [mask],card_empty,sum_singleton,Nat.add_zero] at peel
  exact peel

-- Two edges on K give total residual degree four. The degrees at
-- adjacent vertices count their mutual edge twice and sum to at most three.
private theorem two_edge_ends (K : Finset V) (vol : (∑ x∈K,(mask G K x).card)=4)
    {a b : V} (ak : a∈K) (bk : b∈K) (ab : G.Adj a b) :
    (mask G K a).card+(mask G K b).card≤3 := by
  classical
  let P : Finset V := {a,b}
  have sub : P⊆K := insert_subset ak (singleton_subset_iff.mpr bk)
  have peel := volume_peel G (K\P) P sdiff_disjoint
  have m (x y : V) (e : G.Adj x y) : mask G {x,y} x={y} := by ext i; simp [mask,e]
  have ma : mask G P a={b} := m a b ab
  have mb : mask G P b={a} := by change mask G {a,b} b={a}; rw [pair_comm]; exact m b a ab.symm
  rw [sdiff_union_of_subset sub,vol,sum_pair ab.ne,ma,mb,card_singleton,card_singleton,sum_pair ab.ne] at peel
  omega

private theorem four_hub_frame (G : SimpleGraph V) {F : Finset V} {s : V}
    (sf : s∈F) (size : (G.induce (F : Set V)).edgeFinset.card=6) (four : (mask G F s).card=4) :
    (∑ x∈F.erase s,(mask G (F.erase s) x).card)=4 := by
  have h := remove_vertex_volume G F sf
  rw [show (∑ x∈F,(mask G F x).card)=2*(G.induce (F : Set V)).edgeFinset.card from FiveHighParts.induced_volume G F,size,four] at h
  omega

/-- In a six-edge obstruction, the three residual nonneighbors of a
degree-four residual center form an independent set. -/
theorem adjacent_sevens_six_hub_independent_86 (ht : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ b : V → Bool,lossOn G univ b≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=6 → ∀ s∈F,(G.neighborFinset s∩F).card=4 →
    ∀ a∈F.erase s,∀ b∈F.erase s,¬G.Adj s a → ¬G.Adj s b → ¬G.Adj a b := by
  classical
  intro F size s sf four a ak b bk sa sb ab
  let K := F.erase s
  let N (x : V) := G.neighborFinset x
  let J := mask G F s
  let I := K\J
  let W := mask G ((N u∪N v)\{u,v}) s
  let δ (x : V) := 8-G.degree x
  let miss (w : V) := (I\N w).card
  let color (x : V) := decide (x∈(K∪{u,v})∪W)
  obtain ⟨_,_,wc,ic,sw⟩ := adjacent_sevens_center_switch_86 G ht order mass cap uv du dv s sf
  change W.card+J.card+δ s=8 at wc; change I.card+J.card=7 at ic; change J.card=4 at four
  change lossOn G univ color+12*W.card+4*(∑ w∈W,miss w)+2*δ s≤40+4*(_-J.card)+4*(W.card*I.card) at sw
  rw [size,four,show I.card=3 by omega] at sw
  have far : 34<lossOn G univ color := Nat.lt_of_not_ge (fun h => bad ⟨color,h⟩)
  have ai : a∈I := mem_sdiff.mpr ⟨ak,fun m => sa ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
  have bi : b∈I := mem_sdiff.mpr ⟨bk,fun m => sb ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
  have each (w : V) : 1≤miss w := by
    by_contra! h
    have all : I⊆N w := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show miss w=0 by omega))
    exact neighbor_independent G ht w a b (all ai) (all bi) ab
  have tally := sum_le_sum (s:=W) (fun w _ => each w)
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at tally
  have δs : 2≤δ s := by omega
  have edge := (residual_edge_frame G ht order cap uv du dv).2.2.2.2 a (mem_erase.mp ak).2 b (mem_erase.mp bk).2 ab
  change 4≤(mask G F a).card+δ a+((mask G F b).card+δ b) at edge
  have same (x : V) (nx : ¬G.Adj s x) : mask G K x=mask G F x := by
    ext i
    simp only [mask,K,mem_inter,mem_erase,G.mem_neighborFinset]
    constructor
    · rintro ⟨h,_,f⟩; exact ⟨h,f⟩
    · rintro ⟨h,f⟩; exact ⟨h,fun e => nx (e ▸ h.symm),f⟩
  have ends := two_edge_ends G K (four_hub_frame G sf size four) ak bk ab
  rw [same a sa,same b sb] at ends
  have pair : ({a,b}:Finset V)⊆K := insert_subset ak (singleton_subset_iff.mpr bk)
  have small := sum_le_sum_of_subset (f:=δ) pair
  have all := (adjacent_sevens_window_86 G ht order mass cap uv du dv bad).2.1
  change (∑ i∈F,δ i)≤2 at all
  have split := sum_erase_add (s:=F) (f:=δ) sf
  change (∑ i∈K,δ i)+δ s=_ at split
  rw [sum_pair ab.ne] at small
  omega

#print axioms adjacent_sevens_six_hub_independent_86

-- A disjoint pair left after deleting the hub uses a deficit at each edge.
-- At deficit two, a three-edge matching violates the stronger matching bound.
theorem adjacent_sevens_six_hub_matching_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=6 → ∀ s∈F,(G.neighborFinset s∩F).card=4 →
    let K := F.erase s
    ∀ a∈K,∀ b∈K,∀ p∈K,∀ q∈K,G.Adj a b → G.Adj p q → Disjoint ({a,b}:Finset V) {p,q} →
    ∃ b : V → Bool,lossOn G univ b≤34 := by
  classical
  intro F size s sf four K a ak b bk p pk q qk ab pq apart
  by_contra bad
  let J := mask G F s
  let P : Finset V := {a,b}
  let Q : Finset V := {p,q}
  let D (x : V) := 8-G.degree x
  let k (x : V) := (mask G K x).card
  have kin : K⊆F := erase_subset ..
  have pins : P⊆K := insert_subset ak (singleton_subset_iff.mpr bk)
  have qins : Q⊆K := insert_subset pk (singleton_subset_iff.mpr qk)
  have ends : P∪Q⊆K := union_subset pins qins
  have vol := four_hub_frame G sf size four
  change (∑ i∈K,k i)=4 at vol
  have sum := sum_le_sum_of_subset (f:=k) ends
  change Disjoint P Q at apart
  rw [sum_union apart,show (∑ x∈P,k x)=k a+k b from sum_pair ab.ne,
    show (∑ x∈Q,k x)=k p+k q from sum_pair pq.ne,vol] at sum
  have pos (x y : V) (yf : y∈K) (h : G.Adj x y) : 1≤k x :=
    card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,yf⟩⟩
  have ka := pos a b bk ab; have kb := pos b a ak ab.symm
  have kp := pos p q qk pq; have kq := pos q p pk pq.symm
  have join : K∪{s}=F := by ext i; simp [K]; grind
  have sep : Disjoint K {s} := disjoint_singleton_right.mpr (notMem_erase s F)
  have charge (x y : V) (xk : x∈K) (yk : y∈K) (xy : G.Adj x y) (two : k x+k y=2) : 1≤D x+D y := by
    let extra (i : V) := (mask G {s} i).card
    have small (i : V) : extra i≤1 := by
      have bnd := card_le_card (show mask G {s} i⊆{s} from inter_subset_right)
      simpa only [card_singleton] using bnd
    have hit (i) (pos : 0<extra i) : G.Adj s i := by
      obtain ⟨j,jm⟩ := card_pos.mp pos
      have e := mem_singleton.mp (mem_inter.mp jm).2
      exact e ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm
    have one : extra x+extra y≤1 := by
      have bx := small x; have by' := small y
      by_contra! h
      exact neighbor_independent G sat.prop s x y ((G.mem_neighborFinset _ _).mpr (hit x (by omega)))
        ((G.mem_neighborFinset _ _).mpr (hit y (by omega))) xy
    have ex := mask_add G x K {s} sep; have ey := mask_add G y K {s} sep
    rw [join] at ex ey
    change (mask G F x).card=k x+extra x at ex; change (mask G F y).card=k y+extra y at ey
    have wt := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.2 x (kin xk) y (kin yk) xy
    change 4≤(mask G F x).card+D x+((mask G F y).card+D y) at wt
    omega
  have c1 := charge a b ak bk ab (by omega)
  have c2 := charge p q pk qk pq (by omega)
  have spend := sum_le_sum_of_subset (f:=D) (ends.trans kin)
  rw [sum_union apart,show (∑ i∈P,D i)=D a+D b from sum_pair ab.ne,
    show (∑ i∈Q,D i)=D p+D q from sum_pair pq.ne] at spend
  have limit := (adjacent_sevens_window_86 G sat.prop order mass cap uv du dv bad).2.1
  change (∑ i∈F,D i)≤2 at limit
  have deny (M : Finset (Finset V)) (many : 3≤M.card)
      (pairs : ∀ f∈M,∃ x∈F,∃ y∈F,G.Adj x y ∧ f={x,y})
      (sepM : ∀ x∈M,∀ y∈M,x≠y → Disjoint x y) : False := by
    have bnd := (adjacent_sevens_strong_matching_budget_86 G sat.prop order mass cap uv du dv bad
      (by change (G.induce (F : Set V)).edgeFinset.card≠7; omega)
      (show (∑ x∈F,D x)=2 by omega) M (by omega) pairs sepM).2 sat
    change 5*M.card≤2*(G.induce (F : Set V)).edgeFinset.card+2 at bnd
    omega
  have noS : s∉P∪Q := fun m => notMem_erase s F (ends m)
  have incl : J⊆P∪Q := by
    intro y ym
    exact (meets_two_edges G deny (kin ak) (kin bk) (kin pk) (kin qk) ab pq apart sf (mem_inter.mp ym).2
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)).resolve_left noS
  have eq : J=P∪Q := eq_of_subset_of_card_le incl (by
    rw [card_union_of_disjoint apart,show P.card=2 from card_pair ab.ne,show Q.card=2 from card_pair pq.ne]
    exact four.ge)
  have all : P⊆J := eq.symm ▸ (show P⊆P∪Q from subset_union_left)
  exact neighbor_independent G sat.prop s a b (mem_inter.mp (all (mem_insert_self _ _))).1
    (mem_inter.mp (all (mem_insert_of_mem (mem_singleton_self b)))).1 ab

#print axioms adjacent_sevens_six_hub_matching_cut_86

/-- The two extra edges at a four-neighbor center share their other center.
If this center is adjacent to the first, its two remaining neighbors both
avoid the first center. Otherwise they both neighbor the first center. -/
theorem adjacent_sevens_six_hub_shapes_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ b : V → Bool,lossOn G univ b≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=6 → ∀ s∈F,(G.neighborFinset s∩F).card=4 →
    let K := F.erase s
    ∃ t∈K,(G.neighborFinset t∩K).card=2 ∧
      (∀ x∈K,∀ y∈K,G.Adj x y → x=t ∨ y=t) ∧
      ((G.Adj s t ∧ (G.neighborFinset t∩F).card=3 ∧ ∀ x∈G.neighborFinset t∩K,¬G.Adj s x) ∨
       (¬G.Adj s t ∧ (G.neighborFinset t∩F).card=2 ∧ ∀ x∈G.neighborFinset t∩K,G.Adj s x)) := by
  classical
  intro F size s sf four K
  have kvol := four_hub_frame G sf size four
  have kc : K.card=7 := by
    change (F.erase s).card=7
    rw [card_erase_of_mem sf,(residual_edge_frame G sat.prop order cap uv du dv).1]
  obtain ⟨t,tk,cov⟩ := star_of_no_matching G sat.prop K (card_pos.mp (by omega))
    (fun a ak b bk p pk q qk ab pq d =>
      bad (adjacent_sevens_six_hub_matching_cut_86 G sat order mass cap uv du dv size s sf four a ak b bk p pk q qk ab pq d))
  have free : Independent G (K.erase t) := by
    intro x xm y ym edge
    exact (cov x (mem_erase.mp xm).2 y (mem_erase.mp ym).2 edge).elim (mem_erase.mp xm).1 (mem_erase.mp ym).1
  have remove := remove_vertex_volume G K tk
  rw [independent_zero G _ free] at remove
  change (∑ x∈K,(mask G K x).card)=4 at kvol
  have dt : (mask G K t).card=2 := by omega
  refine ⟨t,tk,dt,cov,?_⟩
  have join : K∪{s}=F := by ext i; simp [K]; grind
  have h := mask_add G t K {s} (disjoint_singleton_right.mpr (notMem_erase s F))
  rw [join,dt] at h
  by_cases st : G.Adj s t
  · have row : mask G {s} t={s} := inter_eq_right.mpr (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr st.symm))
    rw [row,card_singleton] at h
    exact Or.inl ⟨st,h,fun x xm => neighbor_independent G sat.prop t s x ((G.mem_neighborFinset _ _).mpr st.symm) (mem_inter.mp xm).1⟩
  · have row : mask G {s} t=∅ := by ext x; simp [mask]; grind [G.adj_comm]
    rw [row,card_empty] at h
    apply Or.inr; refine ⟨st,h,?_⟩
    intro x xm
    by_contra sx
    exact adjacent_sevens_six_hub_independent_86 G sat.prop order mass cap uv du dv bad size s sf four t tk x
      (mem_inter.mp xm).2 st sx ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)

#print axioms adjacent_sevens_six_hub_shapes_86

-- A shortest odd closed walk has neither repeated vertices nor a chord.
-- Cutting it at two equal vertices, or along a chord, gives two shorter
-- closed walks whose lengths have odd sum.
private theorem shortest_odd_polygon {X : Type*} (L : SimpleGraph X) (bad : ¬L.IsBipartite) :
    ∃ n : ℕ, Odd n ∧ ∃ f : Fin n ↪ X,
      (∀ i j : Fin n,i.val+1=j.val ∨ (i.val+1=n ∧ j.val=0) → L.Adj (f i) (f j)) ∧
      (∀ i j : Fin n,i<j → L.Adj (f i) (f j) → i.val+1=j.val ∨ (i.val=0 ∧ j.val+1=n)) := by
  classical
  have non : ∃ n : ℕ,∃ x,∃ w : L.Walk x x,w.length=n ∧ Odd n := by
    by_contra! h
    apply bad
    apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
    intro x w
    exact Nat.not_odd_iff_even.mp (fun odd => h w.length x w rfl odd)
  let n := Nat.find non
  obtain ⟨x,w,len,odd⟩ := Nat.find_spec non
  change w.length=n at len; change Odd n at odd
  have evenShort {y} (v : L.Walk y y) (small : v.length<n) : Even v.length := by
    apply Nat.not_odd_iff_even.mp
    intro h
    exact (Nat.not_lt.mpr (Nat.find_min' non ⟨y,v,rfl,h⟩)) small
  let v (i : Fin n) := w.getVert i.val
  have arcs (i j : Fin n) (lt : i<j) : ∃ a : L.Walk (v i) (v j),∃ b : L.Walk (v j) (v i),
      a.length=j.val-i.val ∧ b.length=n-(j.val-i.val) := by
    let a := (w.drop i.val).take (j.val-i.val)
    have last : (w.drop i.val).getVert (j.val-i.val)=v j := by rw [Walk.drop_getVert]; congr 1; omega
    let b := (w.drop j.val).append (w.take i.val)
    refine ⟨a.copy rfl last,b,?_,?_⟩
    · simp only [Walk.length_copy,a,Walk.take_length,Walk.drop_length,len,inf_eq_left.mpr (show j.val-i.val≤n-i.val by omega)]
    · simp only [b,Walk.length_append,Walk.drop_length,Walk.take_length,len,inf_eq_left.mpr i.isLt.le]
      omega
  have unequal (i j : Fin n) (lt : i<j) : v i≠v j := by
    intro eq
    obtain ⟨a,b,al,bl⟩ := arcs i j lt
    have ha := evenShort (a.copy rfl eq.symm) (by simpa only [Walk.length_copy,al] using (show j.val-i.val<n by omega))
    have hb := evenShort (b.copy eq.symm rfl) (by simpa only [Walk.length_copy,bl] using (show n-(j.val-i.val)<n by omega))
    simp only [Walk.length_copy,al,bl,Nat.even_iff] at ha hb
    rw [Nat.odd_iff] at odd; omega
  have inj : Function.Injective v := fun i j eq => (lt_trichotomy i j).resolve_left
    (fun lt => unequal i j lt eq) |>.resolve_right (fun gt => unequal j i gt eq.symm)
  refine ⟨n,odd,⟨v,inj⟩,?_,?_⟩
  · intro i j h
    have step := w.adj_getVert_succ (i:=i.val) (by omega)
    change L.Adj (w.getVert i.val) (w.getVert j.val)
    rcases h with h|⟨last,zero⟩
    · rw [←h]; exact step
    · rw [last.trans len.symm,Walk.getVert_length] at step
      simpa [zero] using step
  · intro i j lt adj
    obtain ⟨a,b,al,bl⟩ := arcs i j lt
    by_contra! h
    have smallA : a.length+1<n := by omega
    have smallB : b.length+1<n := by omega
    have pa := evenShort (a.concat adj.symm) (by simpa using smallA)
    have pb := evenShort (b.concat adj) (by simpa using smallB)
    simp only [Walk.length_concat,al,bl,Nat.even_iff] at pa pb
    rw [Nat.odd_iff] at odd; omega

-- Seven cycle vertices have at least 54 incident degrees in total. For
-- an induced heptagon, its own edges account for 14. The two roots see
-- none of it, and each of the thirteen other vertices sees at most three.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem adjacent_sevens_no_induced_heptagon_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ f : Fin 7 ↪ V,(∀ i,f i∈F) → (∀ i,G.Adj (f i) (f (i+1))) →
      (∀ i j : Fin 7,i<j → G.Adj (f i) (f j) → i.val+1=j.val ∨ (i.val=0 ∧ j.val+1=7)) → False := by
  classical
  intro F f inside cycle chordless
  let S := univ.map f
  let R : Finset V := {u,v}
  let C := (G.neighborFinset u∪G.neighborFinset v)\R
  have sc : S.card=7 := by simp [S]
  have sf : S⊆F := by intro x xm; obtain ⟨i,_,rfl⟩ := mem_map.mp xm; exact inside i
  have maskRows (x) : (univ.filter (fun i : Fin 7 => G.Adj x (f i))).map f=mask G S x := by
    ext y; constructor
    · intro ym; obtain ⟨i,im,rfl⟩ := mem_map.mp ym
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
    · intro ym; obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_inter.mp ym).2
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1⟩,rfl⟩
  have avoid (x) : (mask G S x).card≤3 := by
    let T := univ.filter (fun i : Fin 7 => G.Adj x (f i))
    have no (i) (im : i∈T) : i+1∉T := fun jm => neighbor_independent G ht x _ _
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) (cycle i)
    have bound : ∀ A : Finset (Fin 7),(∀ i∈A,i+1∉A) → A.card≤3 := by decide
    rw [←maskRows,card_map]; exact bound T no
  have atMostTwo (x) (xm : x∈S) : (mask G S x).card≤2 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp xm
    rw [←maskRows,card_map]
    have sub : univ.filter (fun j : Fin 7 => G.Adj (f i) (f j))⊆{i+1,i-1} := by
      intro j jm; have edge := (mem_filter.mp jm).2
      have rule : ∀ i j : Fin 7,i≠j →
        (i<j → i.val+1=j.val ∨ (i.val=0 ∧ j.val+1=7)) →
        (j < i → j.val+1=i.val ∨ (j.val=0 ∧ i.val+1=7)) → j∈({i+1,i-1}:Finset (Fin 7)) := by decide
      exact rule i j (fun e => edge.ne (congrArg f e)) (fun lt => chordless i j lt edge) (fun lt => chordless j i lt edge.symm)
    exact (card_le_card sub).trans (card_le_two)
  obtain ⟨fc,cc,_,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change F.card=8 at fc; change C.card=12 at cc
  have tally := sum_congr (s₁:=S) rfl (fun x xm => row x (sf xm))
  change (∑ x∈S,((mask G C x).card+((mask G F x).card+(8-G.degree x))))=_ at tally
  rw [sum_add_distrib,sum_add_distrib,sum_const,sc,Nat.nsmul_eq_mul] at tally
  have central := sum_le_sum (s:=C) (fun x _ => avoid x)
  rw [sum_const,cc,Nat.nsmul_eq_mul,←internal_sum G S C] at central
  have outside := sum_le_sum (s:=F\S) (fun x _ => avoid x)
  rw [sum_const,card_sdiff_of_subset sf,fc,sc,Nat.nsmul_eq_mul] at outside
  have internal := sum_le_sum (s:=S) atMostTwo
  rw [sum_const,sc,Nat.nsmul_eq_mul] at internal
  have split := sum_union (f:=fun x => (mask G S x).card) (show Disjoint (F\S) S from sdiff_disjoint)
  rw [sdiff_union_of_subset sf,←internal_sum G S F] at split
  let D (x : V) := 8-G.degree x
  have roots : Disjoint R S := Finset.disjoint_left.mpr (fun x xr xs => by
    rcases mem_insert.mp xr with e|e
    · exact mem_compl.mp (sf xs) (mem_union_right _ (e ▸ (G.mem_neighborFinset _ _).mpr uv.symm))
    · exact mem_compl.mp (sf xs) (mem_union_left _ ((mem_singleton.mp e) ▸ (G.mem_neighborFinset _ _).mpr uv)))
  have all := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at all
  have spend := sum_le_sum_of_subset (f:=D) (subset_univ (R∪S))
  rw [sum_union roots,show (∑ x∈R,D x)=2 by rw [show R=({u,v}:Finset V) from rfl,sum_pair uv.ne]; simp [D,du,dv]] at spend
  change 2+(∑ x∈S,(8-G.degree x))≤∑ x,(8-G.degree x) at spend
  omega

#print axioms adjacent_sevens_no_induced_heptagon_86

/-- Nonbipartiteness on the eight common nonneighbors always has a
five-cycle witness, even when that residual graph is dense. -/
theorem adjacent_sevens_residual_odd_witness_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ¬(G.induce (F : Set V)).IsBipartite →
    ∃ f : Fin 5 ↪ V,(∀ i,f i∈F) ∧ ∀ i,G.Adj (f i) (f (i+1)) := by
  classical
  intro F bad
  obtain ⟨n,odd,f,step,chord⟩ := shortest_odd_polygon (G.induce (F : Set V)) bad
  have card := Fintype.card_le_of_injective f f.injective
  have fc : F.card=8 := (residual_edge_frame G ht order cap uv du dv).1
  rw [Fintype.card_fin] at card
  change n≤Fintype.card (↥F) at card
  rw [Fintype.card_coe,fc] at card
  rw [Nat.odd_iff] at odd
  rcases (show n=1 ∨ n=3 ∨ n=5 ∨ n=7 by omega) with rfl|rfl|rfl|rfl
  · have loop := step 0 0 (Or.inr ⟨rfl,rfl⟩)
    exact False.elim (loop.ne rfl)
  · have a := step 0 1 (Or.inl rfl); have b := step 1 2 (Or.inl rfl); have c := step 2 0 (Or.inr ⟨rfl,rfl⟩)
    exact False.elim (neighbor_independent G ht (f 0).val (f 1).val (f 2).val
      ((G.mem_neighborFinset _ _).mpr a) ((G.mem_neighborFinset _ _).mpr c.symm) b)
  · refine ⟨f.trans ⟨Subtype.val,Subtype.val_injective⟩,fun i => (f i).property,?_⟩
    intro i; apply step
    exact (show ∀ j : Fin 5,j.val+1=(j+1:Fin 5).val ∨ (j.val+1=5 ∧ (j+1:Fin 5).val=0) by decide) i
  · apply False.elim
    apply adjacent_sevens_no_induced_heptagon_86 G ht order mass cap uv du dv
      (f.trans ⟨Subtype.val,Subtype.val_injective⟩) (fun i => (f i).property)
    · intro i; apply step
      exact (show ∀ j : Fin 7,j.val+1=(j+1:Fin 7).val ∨ (j.val+1=7 ∧ (j+1:Fin 7).val=0) by decide) i
    · exact chord

#print axioms adjacent_sevens_residual_odd_witness_86

/-- All residual graphs with at most eight edges are bipartite. -/
theorem adjacent_sevens_eight_edges_bipartite_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card≤8 → (G.induce (F : Set V)).IsBipartite := by
  classical
  intro F small
  by_contra bad
  obtain ⟨f,m,adj⟩ := adjacent_sevens_residual_odd_witness_86 G ht order mass cap uv du dv bad
  have lower := adjacent_sevens_residual_pentagon_86 G ht order mass cap uv du dv f m adj
  change 9≤(G.induce (F : Set V)).edgeFinset.card at lower
  omega

#print axioms adjacent_sevens_eight_edges_bipartite_86

/-- At nine residual edges a pentagon consumes the whole deficit and
meets every residual edge. Each central vertex has exactly two neighbors
on the cycle. -/
theorem adjacent_sevens_nine_pentagon_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ f : Fin 5 ↪ V,(∀ i,f i∈F) → (∀ i,G.Adj (f i) (f (i+1))) →
    let S := univ.map f
    (G.induce (F : Set V)).edgeFinset.card=9 →
    (∑ x∈S,(8-G.degree x))=2 ∧ (∀ x∈C,(G.neighborFinset x∩S).card=2) ∧
      (∀ x∈F\S,∀ y∈F\S,¬G.Adj x y) := by
  classical
  intro F C f inside cycle S nine
  let D (x : V) := 8-G.degree x
  have sc : S.card=5 := by simp [S]
  have sf : S⊆F := by intro x xm; obtain ⟨i,_,rfl⟩ := mem_map.mp xm; exact inside i
  have avoid (x) : (mask G S x).card≤2 := by
    let T : Finset (Fin 5) := univ.filter (fun i => G.Adj x (f i))
    have no : ∀ i∈T,i+1∉T := by
      intro i im next
      exact neighbor_independent G ht x (f i) (f (i+1))
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp next).2) (cycle i)
    have finite : ∀ A : Finset (Fin 5),(∀ i∈A,i+1∉A) → A.card≤2 := by decide
    have eq : T.map f=mask G S x := by
      ext y; constructor
      · intro ym; obtain ⟨i,im,rfl⟩ := mem_map.mp ym
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
      · intro ym; obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_inter.mp ym).2
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1⟩,rfl⟩
    rw [←eq,card_map]; exact finite T no
  obtain ⟨_,cc,_,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change C.card=12 at cc
  have fromC := sum_le_sum (s:=C) (fun x _ => avoid x)
  rw [sum_const,cc,Nat.nsmul_eq_mul,←internal_sum G S C] at fromC
  have fromS := sum_le_sum (s:=S) (fun x _ => avoid x)
  rw [sum_const,sc,Nat.nsmul_eq_mul] at fromS
  have peel := volume_peel G (F\S) S (disjoint_left.mpr fun x xm sm => (mem_sdiff.mp xm).2 sm)
  rw [sdiff_union_of_subset sf,show (∑ x∈F,(mask G F x).card)=2*(G.induce (F : Set V)).edgeFinset.card from FiveHighParts.induced_volume G F] at peel
  have roots : Disjoint ({u,v}:Finset V) S := by
    apply Finset.disjoint_left.mpr
    intro x xm sm
    rcases mem_insert.mp xm with h|h
    · exact mem_compl.mp (sf sm) (mem_union_right _ (h ▸ (G.mem_neighborFinset _ _).mpr uv.symm))
    · exact mem_compl.mp (sf sm) (mem_union_left _ (mem_singleton.mp h ▸ (G.mem_neighborFinset _ _).mpr uv))
  have all := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at all
  have subs : ({u,v}:Finset V)∪S⊆univ := subset_univ _
  have delta := sum_le_sum_of_subset (f:=D) subs
  rw [sum_union roots,sum_pair uv.ne,show D u=1 by simp [D,du],show D v=1 by simp [D,dv]] at delta
  change _≤∑ x,(8-G.degree x) at delta
  have tally := sum_congr (s₁:=S) rfl (fun x xm => row x (sf xm))
  change (∑ x∈S,((mask G C x).card+((mask G F x).card+D x)))=_ at tally
  rw [sum_add_distrib,sum_add_distrib,sum_const,sc,Nat.nsmul_eq_mul] at tally
  rw [nine] at peel
  have emptyVol : (∑ x∈F\S,(mask G (F\S) x).card)=0 := by omega
  refine ⟨show (∑ x∈S,D x)=2 by omega,?_,?_⟩
  · have sum : (∑ x∈C,(mask G S x).card)=∑ _∈C,2 := by
      rw [←internal_sum G S C,sum_const,cc,Nat.nsmul_eq_mul]; omega
    exact (sum_eq_sum_iff_of_le (fun x (_ : x∈C) => avoid x)).mp sum
  · intro x xm y ym xy
    have z := single_le_sum (s:=F\S) (f:=fun x => (mask G (F\S) x).card) (fun _ _ => Nat.zero_le _) xm
    have pos : 0<(mask G (F\S) x).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ym⟩⟩
    omega

#print axioms adjacent_sevens_nine_pentagon_86

/-- At most nine residual edges suffice for a homomorphism to the
five-cycle. A residual pentagon, when present, fixes its five labels. -/
theorem adjacent_sevens_nine_cycle_map_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card≤9 →
    ∃ label : V → Fin 5,∀ x∈F,∀ y∈F,G.Adj x y → label x+1=label y ∨ label y+1=label x := by
  classical
  intro F lim
  by_cases bip : (G.induce (F : Set V)).IsBipartite
  · obtain ⟨color⟩ := bip
    let label (x : V) : Fin 5 := if hx : x∈F then if color ⟨x,hx⟩=0 then 0 else 1 else 0
    refine ⟨label,?_⟩
    intro x xf y yf xy
    have e : color ⟨x,xf⟩≠color ⟨y,yf⟩ := color.valid (show (G.induce (F:Set V)).Adj ⟨x,xf⟩ ⟨y,yf⟩ from xy)
    simp only [label,dif_pos xf,dif_pos yf]
    let key (i : Fin 2) : Fin 5 := if i=0 then 0 else 1
    exact (show ∀ a b : Fin 2,a≠b → key a+1=key b ∨ key b+1=key a by decide) _ _ e
  obtain ⟨f,inside,cycle⟩ := adjacent_sevens_residual_odd_witness_86 G ht order mass cap uv du dv bip
  have min := adjacent_sevens_residual_pentagon_86 G ht order mass cap uv du dv f inside cycle
  have eq : (G.induce (F:Set V)).edgeFinset.card=9 := Nat.le_antisymm lim min
  let S := univ.map f
  have free := (adjacent_sevens_nine_pentagon_86 G ht order mass cap uv du dv f inside cycle eq).2.2
  let J (x : V) := univ.filter (fun i : Fin 5 => G.Adj x (f i))
  have choose (x : V) : ∃ k : Fin 5,∀ j∈J x,k+1=j ∨ j+1=k := by
    have selectPair : ∀ A : Finset (Fin 5),(∀ i∈A,i+1∉A) → ∃ k : Fin 5,∀ j∈A,k+1=j ∨ j+1=k := by decide
    exact selectPair (J x) (fun i im jm => neighbor_independent G ht x _ _
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) (cycle i))
  let label (x : V) := (choose x).choose
  have rule (x i) (h : G.Adj x (f i)) : label x+1=i ∨ i+1=label x :=
    (choose x).choose_spec i (mem_filter.mpr ⟨mem_univ _,h⟩)
  have fixed (i : Fin 5) : label (f i)=i := by
    have n := rule (f i) (i+1) (cycle i)
    have last := cycle (i-1)
    rw [sub_add_cancel] at last
    have p := rule (f i) (i-1) last.symm
    exact (show ∀ i k : Fin 5,(k+1=i+1 ∨ i+1+1=k) → (k+1=i-1 ∨ i-1+1=k) → k=i by decide) i _ n p
  refine ⟨label,?_⟩
  intro x xf y yf xy
  by_cases ys : y∈S
  · obtain ⟨j,_,rfl⟩ := mem_map.mp ys
    rw [fixed]; exact rule x j xy
  · by_cases xs : x∈S
    · obtain ⟨i,_,rfl⟩ := mem_map.mp xs
      rw [fixed]; exact (rule y i xy.symm).symm
    · exact False.elim (free x (mem_sdiff.mpr ⟨xf,xs⟩) y (mem_sdiff.mpr ⟨yf,ys⟩) xy)

#print axioms adjacent_sevens_nine_cycle_map_86

/-- For a subgraph mapping to the pentagon, one of the five translated
two-colorings loses at most one fifth of its edges, rounded down. -/
theorem pentagon_image_cut (S : Finset V) (label : V → Fin 5)
    (adj : ∀ x∈S,∀ y∈S,G.Adj x y → label x+1=label y ∨ label y+1=label x) :
    ∃ b : V → Bool,lossOn G S b≤2*((G.induce (S : Set V)).edgeFinset.card/5) := by
  classical
  let b (k : Fin 5) (x : V) := decide ((label x+k).val%2=0)
  have count : ∀ i j : Fin 5,i+1=j ∨ j+1=i →
      (∑ k : Fin 5, if ((i+k).val%2=0 ↔ (j+k).val%2=0) then (1:ℕ) else 0)=1 := by decide
  have one (x) (xm : x∈S) (y) (ym : y∈S) : (∑ k,mono G (b k) x y)=arc G x y := by
    by_cases e : G.Adj x y
    · simpa [mono,b,e,arc] using count (label x) (label y) (adj x xm y ym e)
    · simp [mono,arc,e]
  have swap (x) (xm : x∈S) :
      (∑ k : Fin 5,∑ y∈S,mono G (b k) x y)=(mask G S x).card := by
    rw [sum_comm,sum_congr rfl (one x xm),show mask G S x=S.filter (G.Adj x) by ext; simp [mask,and_comm]]
    change (∑ y∈S, if G.Adj x y then (1:ℕ) else 0) = _
    rw [sum_boole, Nat.cast_id]
  have total : (∑ k : Fin 5,lossOn G S (b k))=2*(G.induce (S:Set V)).edgeFinset.card := by
    unfold lossOn
    rw [sum_comm,sum_congr rfl swap]; exact FiveHighParts.induced_volume G S
  have evenLoss (c : V → Bool) (T : Finset V) : Even (lossOn G T c) := by
    induction T using Finset.induction_on with
    | empty => simp [lossOn]
    | @insert x T fresh ih =>
      obtain ⟨m,hm⟩ := ih
      have line := insert_loss G T c x fresh (c x)
      simp only [Function.update_eq_self] at line
      rw [line,hm]; exact ⟨m+hits G T c x (c x),by omega⟩
  by_contra! no
  let e := (G.induce (S : Set V)).edgeFinset.card
  have lower (k : Fin 5) : 2*(e/5)+2≤lossOn G S (b k) := by
    have l := no (b k); change 2*(e/5)<_ at l
    obtain ⟨m,hm⟩ := evenLoss (b k) S; omega
  have sum := sum_le_sum (s:=(univ:Finset (Fin 5))) (fun k _ => lower k)
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,total] at sum
  change 5*(2*(e/5)+2)≤2*e at sum
  omega

#print axioms pentagon_image_cut

/-- The subgraph on the eight common nonneighbors can be made bipartite
by deleting at most one of its own edges when it has at most nine. -/
theorem adjacent_sevens_nine_residual_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card≤9 → ∃ b : V → Bool,lossOn G F b≤2 := by
  classical
  intro F small
  obtain ⟨label,adj⟩ := adjacent_sevens_nine_cycle_map_86 G ht order mass cap uv du dv small
  obtain ⟨b,h⟩ := pentagon_image_cut G F label adj
  exact ⟨b,by omega⟩

#print axioms adjacent_sevens_nine_residual_cut_86
end Erdos23AdjacentNine
