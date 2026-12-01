import FiveResidual

/-! Cuts at a high-degree vertex in the eight common non-neighbors of adjacent sevens. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint mask_add Independent independent_zero neighbor_independent volume_peel volume_union internal_sum general_cut shift_into residual_edge_frame from AdjacentNine
open private FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem one_central_root (ht : G.CliqueFree 3) {u v w : V} (uv : G.Adj u v)
    (wc : w∈(G.neighborFinset u∪G.neighborFinset v)\({u,v}:Finset V)) :
    (mask G {u,v} w).card=1 := by
  classical
  let N (x : V) := G.neighborFinset x
  let R : Finset V := {u,v}
  have sep : Disjoint (N u) (N v) := by simpa [N,mask] using mask_disjoint G ht univ uv
  rcases mem_union.mp (mem_sdiff.mp wc).1 with m|m
  · have wu := ((G.mem_neighborFinset _ _).mp m).symm
    have wv : ¬G.Adj w v := fun h => disjoint_left.mp sep m ((G.mem_neighborFinset _ _).mpr h.symm)
    have eq : mask G R w={u} := by ext; simp [mask,R,wu,wv]
    rw [eq,card_singleton]
  · have wv := ((G.mem_neighborFinset _ _).mp m).symm
    have wu : ¬G.Adj w u := fun h => disjoint_left.mp sep ((G.mem_neighborFinset _ _).mpr h.symm) m
    have eq : mask G R w={v} := by ext; simp [mask,R,wu,wv]
    rw [eq,card_singleton]

private theorem omit_neighbors (ht : G.CliqueFree 3) {s w : V} (sw : G.Adj s w) (F K : Finset V) :
    mask G K w=mask G (K\(G.neighborFinset s∩F)) w := Subset.antisymm
    (fun i im => mem_inter.mpr ⟨(mem_inter.mp im).1,mem_sdiff.mpr ⟨(mem_inter.mp im).2,
      fun ij => neighbor_independent G ht s w i ((G.mem_neighborFinset _ _).mpr sw) (mem_inter.mp ij).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)⟩⟩)
    (inter_subset_inter (Subset.rfl) sdiff_subset)

/-- Move the central neighbors of s together. They are independent and each
misses every residual neighbor of s. Each additional missed vertex of I saves
two undirected edges in the final cut. -/
theorem adjacent_sevens_center_switch_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let R : Finset V := {u,v}
    let C := (G.neighborFinset u∪G.neighborFinset v)\R
    let e := (G.induce (F : Set V)).edgeFinset.card
    ∀ s∈F,let K := F.erase s
          let J := G.neighborFinset s∩F
          let I := K\J
          let W := G.neighborFinset s∩C
          let L := ∑ w∈W,(I\G.neighborFinset w).card
          8-G.degree s≤2 ∧ J.card≤e ∧ W.card+J.card+(8-G.degree s)=8 ∧ I.card+J.card=7 ∧
            lossOn G univ (fun x => decide (x∈(K∪R)∪W)) + 12*W.card + 4*L + 2*(8-G.degree s)
              ≤ 40+4*(e-J.card)+4*(W.card*I.card) := by
  classical
  intro F R C e s sf K J I W L
  let N (x : V) := G.neighborFinset x
  let δ (x : V) := 8-G.degree x
  obtain ⟨fc,_,_,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change F.card=8 at fc
  have srow := row s sf
  change W.card+(J.card+δ s)=8 at srow
  have sfK : s∉K := notMem_erase s F
  have ks : K⊆F := erase_subset ..
  have kc : K.card=7 := by change (F.erase s).card=7; rw [card_erase_of_mem sf,fc]
  have js : J⊆K := fun i im => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1).ne.symm,(mem_inter.mp im).2⟩
  have ic := card_sdiff_of_subset js
  change I.card=K.card-J.card at ic
  have kmax := card_le_card js
  have peel := volume_peel G K {s} (disjoint_singleton_right.mpr sfK)
  have unionK : K∪{s}=F := by ext i; simp [K]; grind
  have self : mask G {s} s=∅ := by ext; simp [mask]
  rw [unionK,sum_singleton,self,card_empty,sum_singleton] at peel
  have fvol : (∑ x∈F,(mask G F x).card)=2*e := FiveHighParts.induced_volume G F
  rw [fvol] at peel
  change 2*e+0=_+2*J.card at peel
  have je : J.card≤e := by omega
  have kv : (∑ x∈K,(mask G K x).card)=2*(e-J.card) := by omega
  have rw' : R⊆N u∪N v := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have kr : Disjoint K R := disjoint_left.mpr fun _ xm rm => mem_compl.mp (ks xm) (rw' rm)
  have fw : Disjoint F W := disjoint_left.mpr fun _ fm wm => mem_compl.mp fm (mem_sdiff.mp (mem_inter.mp wm).2).1
  have rW : Disjoint R W := disjoint_left.mpr fun _ rm wm => (mem_sdiff.mp (mem_inter.mp wm).2).2 rm
  have oneRoot (w) (wm : w∈W) : (mask G R w).card=1 := one_central_root G ht uv (mem_inter.mp wm).2
  have coverK (w) (wm : w∈W) : mask G K w=mask G I w :=
    omit_neighbors G ht ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1) F K
  let D := K∪R
  have zero (x) (sub : N x⊆N u∪N v) : (mask G K x).card=0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun i im => mem_compl.mp (ks (mem_inter.mp im).2) (sub (mem_inter.mp im).1)))
  have mr : mask G R u={v} := by ext; simp [mask,R,uv]
  have mv : mask G R v={u} := by ext; simp [mask,R,uv.symm]
  have volD := volume_union G K R kr
  rw [show (∑ x∈R,(mask G R x).card)=_ from sum_pair uv.ne,show (∑ x∈R,(mask G K x).card)=_ from sum_pair uv.ne,
    mr,mv,card_singleton,zero u subset_union_left,zero v subset_union_right,kv] at volD
  have tally (T : Finset V) : (∑ x∈T,δ x)+(∑ x∈T,G.degree x)=T.card*8 := by
    have h := sum_congr (s₁:=T) rfl (fun x _ => Nat.sub_add_cancel (cap x))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using h
  have kt := tally K; rw [kc] at kt
  have vD : (∑ x∈D,G.degree x)=(∑ x∈K,G.degree x)+14 := by
    change (∑ x∈K∪R,G.degree x)=_; rw [sum_union kr,show (∑ x∈R,G.degree x)=_ from sum_pair uv.ne,du,dv]
  have base := general_cut G D
  have digits := sum_congr (s₁:=D) rfl (fun x _ => card_sdiff_add_card_inter (N x) D)
  change (∑ x∈D,((N x\D).card+(mask G D x).card))=_ at digits
  rw [sum_add_distrib,sum_congr (s₁:=D) rfl (fun x _ => G.card_neighborFinset_eq_degree x),vD] at digits
  change (∑ x∈D,(mask G D x).card)=_ at volD
  change lossOn G univ _+2*(∑ x∈D,(N x\D).card)=_ at base
  rw [mass] at base
  simp only [card_singleton] at volD
  have baseCost : lossOn G univ (fun x => decide (x∈D))=36+4*(e-J.card)+2*∑ x∈K,δ x := by omega
  have dw : Disjoint D W := disjoint_union_left.mpr ⟨fw.mono_left ks,rW⟩
  have adjust := shift_into G D W dw (fun i im j jm => neighbor_independent G ht s i j (mem_inter.mp im).1 (mem_inter.mp jm).1)
  have inc (w) (wm : w∈W) : (I\N w).card+(mask G D w).card=I.card+1 := by
    have h := card_sdiff_add_card_inter I (N w)
    rw [inter_comm] at h
    change (I\N w).card+(mask G I w).card=I.card at h
    change _+(mask G (K∪R) w).card=_
    rw [mask_add G w K R kr,oneRoot w wm,coverK w wm]; omega
  have incs := sum_congr (s₁:=W) rfl inc
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,Nat.mul_add,Nat.mul_one] at incs
  change L+_=W.card*I.card+W.card at incs
  have deficit := tally univ
  rw [card_univ,order,G.sum_degrees_eq_twice_card_edges,mass] at deficit
  have rδ : (∑ r∈R,δ r)=2 := by change (∑ r∈({u,v}:Finset V),δ r)=2; rw [sum_pair uv.ne]; simp [δ,du,dv]
  have budget := sum_le_sum_of_subset (f:=δ) (subset_univ (R∪(F∪W)))
  rw [sum_union (show Disjoint R (F∪W) from disjoint_union_right.mpr ⟨disjoint_left.mpr (fun _ rm fm => mem_compl.mp fm (rw' rm)),rW⟩),
    rδ,sum_union fw,←unionK,sum_union (disjoint_singleton_right.mpr sfK),sum_singleton] at budget
  have wt := tally W
  rw [baseCost] at adjust
  change δ s≤2 ∧ _
  refine ⟨by omega,je,?_,?_,?_⟩
  · change W.card+J.card+δ s=8; omega
  · omega
  change lossOn G univ (fun x => decide (x∈D∪W))+12*W.card+4*L+2*δ s≤_
  omega

#print axioms adjacent_sevens_center_switch_86

private theorem central_neighbors_both (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {u v : V} (uv : G.Adj u v) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ s∈F,∃ x∈mask G C s,∃ y∈mask G C s,x≠y ∧ x∈(G.neighborFinset u).erase v ∧ y∈(G.neighborFinset v).erase u := by
  classical
  intro F C s sf
  have su : ¬G.Adj u s := fun e => mem_compl.mp sf (mem_union_left _ ((G.mem_neighborFinset _ _).mpr e))
  have sv : ¬G.Adj v s := fun e => mem_compl.mp sf (mem_union_right _ ((G.mem_neighborFinset _ _).mpr e))
  have shared (r) (ne : r≠s) (no : ¬G.Adj r s) : ∃ z,G.Adj r z ∧ G.Adj s z := by
    obtain ⟨L,ix,iy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
    have one : L.card=1 := by have k := cx.2; rw [card_insert_of_notMem ix] at k; omega
    obtain ⟨z,rfl⟩ := card_eq_one.mp one
    exact ⟨z,cx.1 (by simp) (by simp) (by simpa using ix),cy.1 (by simp) (by simp) (by simpa using iy)⟩
  obtain ⟨x,ux,sx⟩ := shared u (fun e => sv (e ▸ uv.symm)) su
  obtain ⟨y,vy,sy⟩ := shared v (fun e => su (e ▸ uv)) sv
  have xv : x≠v := fun e => sv (e ▸ sx.symm)
  have yu : y≠u := fun e => su (e ▸ sy.symm)
  have xu := (G.mem_neighborFinset _ _).mpr ux
  have yv := (G.mem_neighborFinset _ _).mpr vy
  have xc : x∈C := mem_sdiff.mpr ⟨mem_union_left _ xu,by simp [ux.ne.symm,xv]⟩
  have yc : y∈C := mem_sdiff.mpr ⟨mem_union_right _ yv,by simp [yu,vy.ne.symm]⟩
  exact ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sx,xc⟩,y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sy,yc⟩,
    fun e => disjoint_left.mp (mask_disjoint G sat.prop univ uv) (mem_inter.mpr ⟨e ▸ xu,mem_univ y⟩) (mem_inter.mpr ⟨yv,mem_univ y⟩),
    mem_erase.mpr ⟨xv,xu⟩,mem_erase.mpr ⟨yu,yv⟩⟩

/-- With five edges all incident to one residual vertex, the displayed cut
loses at most fourteen edges plus the degree deficit of the center. -/
theorem adjacent_sevens_five_star_bound_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F : Set V)).edgeFinset.card=5 → ∀ s∈F,(G.neighborFinset s∩F).card=5 →
      lossOn G univ (fun x => decide (x∈(F.erase s∪{u,v})∪(G.neighborFinset s∩C)))≤28+2*(8-G.degree s) := by
  classical
  intro F C size s sf five
  obtain ⟨small,_,sz,ic,k⟩ := adjacent_sevens_center_switch_86 G ht order mass cap uv du dv s sf
  let W := G.neighborFinset s∩C
  let I := F.erase s\(G.neighborFinset s∩F)
  change W.card+(G.neighborFinset s∩F).card+(8-G.degree s)=8 at sz
  change I.card+(G.neighborFinset s∩F).card=7 at ic
  have two : I.card=2 := by omega
  change lossOn G univ _+12*W.card+4*_+2*(8-G.degree s)≤40+4*((G.induce (F : Set V)).edgeFinset.card-(G.neighborFinset s∩F).card)+4*(W.card*I.card) at k
  change lossOn G univ (fun x => decide (x∈(F.erase s∪{u,v})∪W))+12*W.card+4*_+2*(8-G.degree s)≤_ at k
  rw [size,five,Nat.sub_self,two] at k
  change lossOn G univ (fun x => decide (x∈(F.erase s∪{u,v})∪W))≤28+2*(8-G.degree s)
  omega

/-- With five edges all incident to one residual vertex, the displayed cut
loses at most sixteen edges, without a maximality assumption. -/
theorem adjacent_sevens_five_star_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F : Set V)).edgeFinset.card=5 → ∀ s∈F,(G.neighborFinset s∩F).card=5 →
      lossOn G univ (fun x => decide (x∈(F.erase s∪{u,v})∪(G.neighborFinset s∩C)))≤32 := by
  classical
  intro F C size s sf five
  let color (x : V) := decide (x∈(F.erase s∪{u,v})∪(G.neighborFinset s∩C))
  have h := adjacent_sevens_five_star_bound_86 G ht order mass cap uv du dv size s sf five
  change lossOn G univ color≤28+2*(8-G.degree s) at h
  have small := (adjacent_sevens_center_switch_86 G ht order mass cap uv du dv s sf).1
  exact h.trans (by omega)

/-- Maximality guarantees a central neighbor on each side, giving fifteen
deletions in the five-leaf star case. -/
theorem adjacent_sevens_five_star_maximal_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F : Set V)).edgeFinset.card=5 → ∀ s∈F,(G.neighborFinset s∩F).card=5 →
      lossOn G univ (fun x => decide (x∈(F.erase s∪{u,v})∪(G.neighborFinset s∩C)))≤30 := by
  classical
  intro F C size s sf five
  let color (x : V) := decide (x∈(F.erase s∪{u,v})∪(G.neighborFinset s∩C))
  have h := adjacent_sevens_five_star_bound_86 G sat.prop order mass cap uv du dv size s sf five
  change lossOn G univ color≤28+2*(8-G.degree s) at h
  obtain ⟨x,xw,y,yw,ne,_⟩ := central_neighbors_both G sat uv s sf
  let W := G.neighborFinset s∩C
  have ws : 2≤W.card := one_lt_card_iff.mpr ⟨x,y,xw,yw,ne⟩
  have sz := (adjacent_sevens_center_switch_86 G sat.prop order mass cap uv du dv s sf).2.2.1
  change W.card+(G.neighborFinset s∩F).card+(8-G.degree s)=8 at sz
  exact h.trans (by omega)

/-- In a maximal graph, a residual vertex incident to five of at most six
edges, or six of at most eight, suffices for the seventeen-deletion cut. -/
theorem adjacent_sevens_large_residual_hub_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F : Set V)).edgeFinset.card
    ∀ s∈F,let k := (G.neighborFinset s∩F).card
          (5≤k ∧ e≤6) ∨ (6≤k ∧ e≤8) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F e s sf k big
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let W := G.neighborFinset s∩C
  let I := F.erase s\(G.neighborFinset s∩F)
  obtain ⟨_,lo,sz,ic,bound⟩ := adjacent_sevens_center_switch_86 G sat.prop order mass cap uv du dv s sf
  obtain ⟨x,xw,y,yw,ne,_⟩ := central_neighbors_both G sat uv s sf
  have wmin : 2≤W.card := one_lt_card_iff.mpr ⟨x,y,xw,yw,ne⟩
  change k≤e at lo; change W.card+k+(8-G.degree s)=8 at sz; change I.card+k=7 at ic
  let color (x : V) := decide (x∈(F.erase s∪{u,v})∪W)
  change lossOn G univ color+12*W.card+4*_+2*(8-G.degree s)≤40+4*(e-k)+4*(W.card*I.card) at bound
  refine ⟨color,?_⟩
  rcases (show k=5 ∨ k=6 by omega) with h|h
  · rw [show I.card=2 by omega] at bound; omega
  · rw [show I.card=1 by omega] at bound; omega

#print axioms adjacent_sevens_five_star_bound_86
#print axioms adjacent_sevens_five_star_cut_86
#print axioms adjacent_sevens_five_star_maximal_86
#print axioms adjacent_sevens_large_residual_hub_86

-- A two-unit sum of degrees leaves only the two endpoints of one edge.
private theorem unique_pair (K : Finset V) (vol : (∑ x∈K,(mask G K x).card)=2) :
    ∃ a∈K,∃ b∈K,G.Adj a b ∧ (mask G K a).card=1 ∧ (mask G K b).card=1 ∧
      ∀ i∈K,i≠a → i≠b → mask G K i=∅ := by
  classical
  obtain ⟨a,ak,pos⟩ : ∃ a∈K,0<(mask G K a).card := by
    by_contra! h
    have z := sum_eq_zero (s:=K) (fun x xm => Nat.eq_zero_of_le_zero (h x xm))
    omega
  obtain ⟨b,bm⟩ := card_pos.mp pos
  have ab := (G.mem_neighborFinset _ _).mp (mem_inter.mp bm).1
  have bk := (mem_inter.mp bm).2
  have bp : 0<(mask G K b).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,ak⟩⟩
  have lim := sum_le_sum_of_subset (f:=fun x => (mask G K x).card) (insert_subset ak (singleton_subset_iff.mpr bk))
  rw [sum_pair ab.ne,vol] at lim
  refine ⟨a,ak,b,bk,ab,by omega,by omega,?_⟩
  intro i im ia ib
  have h := sum_le_sum_of_subset (f:=fun x => (mask G K x).card) (insert_subset im (insert_subset ak (singleton_subset_iff.mpr bk)))
  rw [sum_insert (by simp [ia,ib]),sum_pair ab.ne,vol] at h
  exact card_eq_zero.mp (by omega)

private theorem two_sides (C U B W I T : Finset V) (d : V → ℕ) (ds : ℕ)
    (core : U∪B=C) (u6 : U.card=6) (b6 : B.card=6)
    (iu : Independent G U) (ib : Independent G B) (iw : Independent G W)
    (wc : W.card+ds=4) (ws : W⊆C) (dw : ∀ w∈W,d w+ds≤1)
    (hits : ∃ x∈W,∃ y∈W,x∈U ∧ y∈B)
    (tc : T.card=2) (ti : T⊆I)
    (row : ∀ w∈W,(mask G C w).card+d w=3+(I\G.neighborFinset w).card)
    (apart : ∀ x∈W,∀ y∈W,x∈U → y∈B → ∀ i∈T,i∈G.neighborFinset x → i∉G.neighborFinset y)
    (low : (∑ w∈W,(I\G.neighborFinset w).card)≤2) : False := by
  classical
  let l (w : V) := (I\G.neighborFinset w).card
  change (∑ w∈W,l w)≤2 at low
  obtain ⟨x,xw,y,yw,xu,yb⟩ := hits
  have dl := dw x xw
  obtain ⟨z,zw,zl⟩ : ∃ z∈W,l z=0 := by
    by_contra! no
    have h := sum_le_sum (s:=W) (fun i im => show 1≤l i by have := no i im; omega)
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at h; omega
  have full (w : V) (lw : l w=0) : I⊆G.neighborFinset w := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp lw)
  have go (A D : Finset V) (split : A∪D=C) (ac : A.card=6) (ind : Independent G D)
      (v : V) (vw : v∈W) (vd : v∈D)
      (no : ∀ w∈W,w∈D → ∀ i∈T,i∉G.neighborFinset w) : False := by
    have twice (w) (wm : w∈W) (wd : w∈D) : 2≤l w := tc ▸ card_le_card (show T⊆I\G.neighborFinset w from
      fun i im => mem_sdiff.mpr ⟨ti im,no w wm wd i im⟩)
    have v2 := twice v vw vd
    have rest : W.erase v⊆A := by
      intro w wm
      obtain ⟨ne,ww⟩ := mem_erase.mp wm
      apply (mem_union.mp (split.symm ▸ ws ww)).resolve_right
      intro wd
      have budget := sum_le_sum_of_subset (f:=l) (insert_subset ww (singleton_subset_iff.mpr vw))
      rw [sum_pair ne] at budget
      have := twice w ww wd
      omega
    have toA : mask G C v⊆A\W.erase v := by
      intro w wm
      obtain ⟨adj,cw⟩ := mem_inter.mp wm
      have edge := (G.mem_neighborFinset _ _).mp adj
      exact mem_sdiff.mpr ⟨(mem_union.mp (split.symm ▸ cw)).resolve_right (fun wd => ind v vd w wd edge),
        fun ww => iw v vw w (mem_erase.mp ww).2 edge⟩
    have line := card_le_card toA
    rw [card_sdiff_of_subset rest,ac,card_erase_of_mem vw] at line
    have vrow := row v vw; change (mask G C v).card+d v=3+l v at vrow
    have cap := dw v vw
    omega
  rcases mem_union.mp (core.symm ▸ ws zw) with zu|zb
  · apply go U B core u6 ib y yw yb
    exact fun w wm wb i im => apart z zw w wm zu wb i im (full z zl (ti im))
  · apply go B U ((union_comm ..).trans core) b6 iu x xw xu
    exact fun w wm wu i im ni => apart w wm z zw wu zb i im ni (full z zl (ti im))

/-- If four of the five residual edges meet at one vertex, the entire
maximal graph has a cut losing at most seventeen edges. -/
theorem adjacent_sevens_four_of_five_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 → ∀ s∈F,(G.neighborFinset s∩F).card=4 →
      ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size s sf four
  by_contra bad
  let ht := sat.prop
  let N (x : V) := G.neighborFinset x
  let δ (x : V) := 8-G.degree x
  let R : Finset V := {u,v}
  let C := (N u∪N v)\R
  let J := mask G F s
  let K := F.erase s
  let I := K\J
  let W := mask G C s
  let U := (N u).erase v
  let B := (N v).erase u
  let l (w : V) := (I\N w).card
  let c (x : V) := decide (x∈(K∪R)∪W)
  have far : 34<lossOn G univ c := Nat.lt_of_not_ge (fun h => bad ⟨c,h⟩)
  obtain ⟨small,_,wc,ic,sw⟩ := adjacent_sevens_center_switch_86 G ht order mass cap uv du dv s sf
  change δ s≤2 at small
  change W.card+J.card+δ s=8 at wc; change I.card+J.card=7 at ic
  change J.card=4 at four
  change lossOn G univ c+12*W.card+4*(∑ w∈W,l w)+2*δ s≤40+4*(_-J.card)+4*(W.card*I.card) at sw
  rw [size,four,show I.card=3 by omega] at sw
  have bound : 2*(∑ w∈W,l w)+δ s≤4 := by omega
  have free : Independent G I := by
    intro i im j jm ij
    have miss (w : V) : 1≤l w := by
      by_contra! h
      have inc : I⊆N w := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show l w=0 by omega))
      exact neighbor_independent G ht w i j (inc im) (inc jm) ij
    have total := sum_le_sum (s:=W) (fun w _ => miss w)
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total; omega
  have kf : K⊆F := erase_subset ..
  have sfK : s∉K := notMem_erase s F
  have unionK : K∪{s}=F := by ext i; simp [K]; grind
  have sepK : Disjoint K {s} := disjoint_singleton_right.mpr sfK
  have vol : (∑ x∈F,(mask G F x).card)=2*(G.induce (F : Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  have peel := volume_peel G K {s} sepK
  rw [unionK,sum_singleton,show mask G {s} s=∅ by ext; simp [mask],card_empty,sum_singleton,vol,size] at peel
  change 2*5+0=_+2*J.card at peel
  obtain ⟨a,ak,b,bk,ab,da,db,others⟩ := unique_pair G K (by omega)
  have jfree : Independent G J := fun x xm y ym => neighbor_independent G ht s x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have oriented : ∃ a∈J,∃ b∈I,G.Adj a b ∧ (mask G K a).card=1 ∧ (mask G K b).card=1 ∧
      ∀ i∈K,i≠a → i≠b → mask G K i=∅ := by
    by_cases aj : a∈J
    · exact ⟨a,aj,b,mem_sdiff.mpr ⟨bk,fun bj => jfree a aj b bj ab⟩,ab,da,db,others⟩
    · have ai : a∈I := mem_sdiff.mpr ⟨ak,aj⟩
      have bj : b∈J := by by_contra h; exact free a ai b (mem_sdiff.mpr ⟨bk,h⟩) ab
      exact ⟨b,bj,a,ai,ab.symm,db,da,fun i im nb na => others i im na nb⟩
  clear a b ak bk ab da db others
  obtain ⟨a,aj,b,bi,ab,da,db,others⟩ := oriented
  let T := I.erase b
  have af : a∈F := (mem_inter.mp aj).2
  have bf : b∈F := kf (mem_sdiff.mp bi).1
  have as' : a≠s := ((G.mem_neighborFinset _ _).mp (mem_inter.mp aj).1).ne.symm
  have bs' : b≠s := (mem_erase.mp (mem_sdiff.mp bi).1).1
  have off (i) (im : i∈I) : ¬G.Adj i s := fun h => (mem_sdiff.mp im).2
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,kf (mem_sdiff.mp im).1⟩)
  have notA (i) (im : i∈I) : i≠a := fun h => (mem_sdiff.mp im).2 (h ▸ aj)
  have emptyS (i) (im : i∈I) : mask G {s} i=∅ := by ext; simp [mask,off i im]
  have aS : mask G {s} a={s} := inter_eq_right.mpr (singleton_subset_iff.mpr
    ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp aj).1).symm))
  have fa := mask_add G a K {s} sepK; rw [unionK,da,aS,card_singleton] at fa
  have fb := mask_add G b K {s} sepK; rw [unionK,db,emptyS b bi,card_empty] at fb
  obtain ⟨_,cc,parts,_,frEdge⟩ := residual_edge_frame G ht order cap uv du dv
  have edgeCost := frEdge a af b bf ab
  change 4≤(mask G F a).card+δ a+((mask G F b).card+δ b) at edgeCost
  rw [fa,fb] at edgeCost
  have isolate (i) (im : i∈T) : N i⊆C := by
    obtain ⟨ne,ii⟩ := mem_erase.mp im
    have ik := (mem_sdiff.mp ii).1
    have h := mask_add G i K {s} sepK
    rw [unionK,others i ik (notA i ii) ne,emptyS i ii] at h
    have z : mask G F i=∅ := card_eq_zero.mp (by simpa using h)
    have p := parts i (kf ik)
    change mask G C i∪mask G F i=N i at p; rw [z,union_empty] at p
    exact p ▸ (show mask G C i⊆C from inter_subset_right)
  have rw' : R⊆N u∪N v := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have whole : R∪C=N u∪N v := union_sdiff_of_subset rw'
  have rC : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have cF : Disjoint C F := disjoint_left.mpr fun _ cm fm => mem_compl.mp fm (mem_sdiff.mp cm).1
  let E := C∪F
  let P : Finset V := {a,b}
  let S := E\P
  have cfsub : P⊆E := insert_subset (mem_union_right _ af) (singleton_subset_iff.mpr (mem_union_right _ bf))
  have total := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  change (∑ x : V,(δ x+G.degree x))=_ at total
  rw [sum_add_distrib,sum_const,card_univ,order,G.sum_degrees_eq_twice_card_edges,mass] at total
  have split := sum_add_sum_compl (N u∪N v) δ
  change (∑ x∈N u∪N v,δ x)+(∑ x∈F,δ x)=_ at split
  rw [←whole,sum_union rC,show (∑ x∈R,δ x)=2 by
    change (∑ x∈({u,v}:Finset V),δ x)=2; rw [sum_pair uv.ne]; simp [δ,du,dv]] at split
  have spare := sum_sdiff cfsub (f:=δ)
  change (∑ x∈S,δ x)+(∑ x∈P,δ x)=(∑ x∈C∪F,δ x) at spare
  rw [show (∑ x∈P,δ x)=_ from sum_pair ab.ne,sum_union cF] at spare
  have budget : (∑ x∈S,δ x)≤1 := by norm_num at total; omega
  have wS (w) (wm : w∈W) : w∈S := by
    have cm := (mem_inter.mp wm).2
    have nf : w∉F := disjoint_left.mp cF cm
    exact mem_sdiff.mpr ⟨mem_union_left _ cm,by simp [P,show w≠a from fun h => nf (h ▸ af),show w≠b from fun h => nf (h ▸ bf)]⟩
  have sS : s∈S := mem_sdiff.mpr ⟨mem_union_right _ sf,by simp [P,as'.symm,bs'.symm]⟩
  have dws (w) (wm : w∈W) : δ w+δ s≤1 := by
    have h := sum_le_sum_of_subset (f:=δ) (insert_subset (wS w wm) (singleton_subset_iff.mpr sS))
    rw [sum_pair ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1).ne.symm] at h; omega
  have core : U∪B=C := by
    ext x
    by_cases xu : x=u
    · subst x; simp [C,R,U,B,N]
    by_cases xv : x=v
    · subst x; simp [C,R,U,B,N]
    simp [C,R,U,B,N,xu,xv]
  have ub : Disjoint (N u) (N v) := by simpa [N,mask] using mask_disjoint G ht univ uv
  have sides : Disjoint U B := ub.mono (erase_subset ..) (erase_subset ..)
  have oi (z t : V) : Independent G ((N z).erase t) :=
    fun x xm y ym => neighbor_independent G ht z x y (mem_erase.mp xm).2 (mem_erase.mp ym).2
  have oneRoot (w) (wm : w∈W) : (mask G R w).card=1 := one_central_root G ht uv (mem_inter.mp wm).2
  have coverK (w) (wm : w∈W) : mask G K w=mask G I w :=
    omit_neighbors G ht ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1) F K
  have rows (w) (wm : w∈W) : (mask G C w).card+δ w=3+l w := by
    have row : (mask G R w).card+(mask G C w).card+(mask G F w).card=G.degree w := by
      rw [←mask_add G w R C rC,whole,←mask_add G w (N u∪N v) F (show Disjoint (N u∪N v) F from disjoint_compl_right),
        show (N u∪N v)∪F=univ from union_compl _]; simp [mask]
    have single : mask G {s} w={s} := inter_eq_right.mpr (singleton_subset_iff.mpr
      ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1).symm))
    have degree := mask_add G w K {s} sepK
    rw [unionK,single,card_singleton,coverK w wm] at degree
    rw [oneRoot w wm,degree] at row
    have misses := card_sdiff_add_card_inter I (N w)
    rw [inter_comm] at misses
    change l w+(mask G I w).card=I.card at misses
    have d : δ w+G.degree w=8 := Nat.sub_add_cancel (cap w)
    omega
  obtain ⟨x,xw,y,yw,_,xu,yb⟩ := central_neighbors_both G sat uv s sf
  have tc : T.card=2 := by change (I.erase b).card=2; rw [card_erase_of_mem bi]; omega
  have sixU : U.card=6 := by change ((G.neighborFinset u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have sixB : B.card=6 := by change ((G.neighborFinset v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  apply two_sides G C U B W I T δ (δ s) core sixU sixB (oi u v) (oi v u)
    (fun i im j jm => neighbor_independent G ht s i j (mem_inter.mp im).1 (mem_inter.mp jm).1)
    (by omega) inter_subset_right dws ⟨x,xw,y,yw,xu,yb⟩ tc (erase_subset ..) rows _ (by change (∑ w∈W,l w)≤2; omega)
  intro x xw y yw xu yb i im ix iy
  have ii := (mem_erase.mp im).2
  have iF := kf (mem_sdiff.mp ii).1
  have iS : i∈S := mem_sdiff.mpr ⟨mem_union_right _ iF,by simp [P,notA i ii,(mem_erase.mp im).1]⟩
  have nx : x≠i := fun eq => disjoint_left.mp cF (mem_inter.mp xw).2 (eq ▸ iF)
  have ny : y≠i := fun eq => disjoint_left.mp cF (mem_inter.mp yw).2 (eq ▸ iF)
  have xy : x≠y := fun e => disjoint_left.mp sides (e ▸ xu) yb
  have pay := sum_le_sum_of_subset (f:=δ) (insert_subset (wS x xw) (insert_subset (wS y yw) (singleton_subset_iff.mpr iS)))
  rw [sum_insert (by simp [xy,nx]),sum_pair ny] at pay
  have avoid (w) (iw : i∈N w) : mask G C w⊆C\N i := fun z zm => mem_sdiff.mpr ⟨(mem_inter.mp zm).2,fun zi =>
    neighbor_independent G ht w i z iw (mem_inter.mp zm).1 ((G.mem_neighborFinset _ _).mp zi)⟩
  have opp (A D : Finset V) (all : A∪D=C) (ind : Independent G A) (w) (wm : w∈A) : mask G C w⊆D :=
    fun z zm => (mem_union.mp (all.symm ▸ (mem_inter.mp zm).2)).resolve_left (fun am => ind w wm z am ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1))
  have count := card_le_card (union_subset (avoid x ix) (avoid y iy))
  change C.card=12 at cc
  rw [card_union_of_disjoint (sides.symm.mono (opp U B core (oi u v) x xu) (opp B U ((union_comm ..).trans core) (oi v u) y yb)),
    card_sdiff_of_subset (isolate i im),cc,show (N i).card=G.degree i from G.card_neighborFinset_eq_degree _] at count
  have dx := rows x xw; have dy := rows y yw
  have di : δ i+G.degree i=8 := Nat.sub_add_cancel (cap i)
  omega

#print axioms adjacent_sevens_four_of_five_86

/-- In a putative five-edge obstruction, the residual maximum degree is
three. Adjacent covering vertices both have degree three. Nonadjacent
covering vertices have residual degrees three and two, in either order. -/
theorem adjacent_sevens_five_cover_degrees_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let d := fun x => (G.neighborFinset x∩F).card
    (G.induce (F : Set V)).edgeFinset.card=5 → (∀ x∈F,d x≤3) ∧
      ∃ s∈F,∃ t∈F,s≠t ∧ (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) ∧
        ((G.Adj s t ∧ d s=3 ∧ d t=3) ∨ (¬G.Adj s t ∧ ((d s=3 ∧ d t=2) ∨ (d s=2 ∧ d t=3)))) := by
  classical
  intro F d size
  have low (x) (xm : x∈F) : d x≤3 := by
    by_contra! many
    by_cases four : d x=4
    · exact bad (adjacent_sevens_four_of_five_86 G sat order mass cap uv du dv size x xm four)
    · exact bad (adjacent_sevens_large_residual_hub_86 G sat order mass cap uv du dv x xm (Or.inl ⟨by change 5≤d x; omega,by change (G.induce (F : Set V)).edgeFinset.card≤6; omega⟩))
  obtain ⟨s,sf,t,tf,ne,covers⟩ := adjacent_sevens_five_vertex_cover_86 G sat.prop order mass cap uv du dv bad size
  refine ⟨low,s,sf,t,tf,ne,covers,?_⟩
  let P : Finset V := {s,t}
  let K := F\P
  have pf : P⊆F := insert_subset sf (singleton_subset_iff.mpr tf)
  have free : Independent G K := by
    intro i im j jm ij
    have ii := (mem_sdiff.mp im).2
    have jj := (mem_sdiff.mp jm).2
    simp only [P,mem_insert,mem_singleton] at ii jj
    rcases covers i (mem_sdiff.mp im).1 j (mem_sdiff.mp jm).1 ij with e|e|e|e
    · exact ii (Or.inl e)
    · exact ii (Or.inr e)
    · exact jj (Or.inl e)
    · exact jj (Or.inr e)
  have p := volume_peel G K P (disjoint_left.mpr fun _ km pm => (mem_sdiff.mp km).2 pm)
  have whole : K∪P=F := sdiff_union_of_subset pf
  have vol : (∑ x∈F,(mask G F x).card)=2*(G.induce (F : Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  rw [whole,vol,size,independent_zero G K free,show (∑ x∈P,(mask G P x).card)=_ from sum_pair ne,
    show (∑ x∈P,(mask G F x).card)=_ from sum_pair ne] at p
  change 2*5+((mask G P s).card+(mask G P t).card)=0+2*(d s+d t) at p
  have ls := low s sf; have lt := low t tf
  by_cases st : G.Adj s t
  · have a : mask G P s={t} := by ext; simp [mask,P,st]
    have b : mask G P t={s} := by ext; simp [mask,P,st.symm]
    rw [a,b,card_singleton,card_singleton] at p
    exact Or.inl ⟨st,by omega,by omega⟩
  · have ts : ¬G.Adj t s := fun e => st e.symm
    have a : mask G P s=∅ := by ext; simp [mask,P,st]
    have b : mask G P t=∅ := by ext; simp [mask,P,ts]
    simp only [a,b,card_empty] at p
    exact Or.inr ⟨st,by omega⟩

#print axioms adjacent_sevens_five_cover_degrees_86
end Erdos23AdjacentNine
