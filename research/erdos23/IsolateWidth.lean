import ThreeMatching

/-! An isolate in a six-vertex residual charges every residual edge the
smaller of its two attachment counts. Apply the charge to the path of
length two and the separate edge when there is only one isolate. -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.IsolateWidth
open private mask mask_add mask_disjoint neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private IsolateBoxes.triple IsolateBoxes.overlap from IsolateBoxes
open private Broom.pieces from Broom
open private SixCycleCut.nonedge_common from SixCycleCut
open private SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
open private ComponentCut.orientation_lower from ComponentCut
open private ResidualTree.vol ResidualTree.three_vertices from ResidualTree
open private FourBlocks.vertex from FourBlocks
open Broom (Counts)
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- In an a-by-b box, two blocks disjoint on both coordinates leave a
-- whole row or column's worth of cells uncovered if both are touched.
private theorem missing (a b x y s t : ℕ) (left : x+s≤a) (right : y+t≤b)
    (hit : 0<x+y) (other : 0<s+t) : x*y+s*t+min a b≤a*b := by
  have ma := Nat.min_le_left a b
  have mb := Nat.min_le_right a b
  by_cases hx : x=0
  · subst x
    have h := Nat.mul_le_mul (show s≤a by omega) (show t+1≤b by omega)
    nlinarith only [h,ma,Nat.mul_le_mul_right t (show s≤a by omega),Nat.mul_le_mul_left a (show t+1≤b by omega)]
  by_cases hs : s=0
  · subst s
    have h := Nat.mul_le_mul_right y (show x≤a by omega)
    have h' := Nat.mul_le_mul_left a (show y+1≤b by omega)
    nlinarith only [h,h',ma]
  have ly : y≤b := by omega
  have lt : t≤b := by omega
  have f := Nat.mul_le_mul_right (b-y) (show 1≤x by omega)
  have g := Nat.mul_le_mul_right (b-t) (show 1≤s by omega)
  have l := Nat.mul_le_mul_right b left
  have ey := Nat.sub_add_cancel ly
  have et := Nat.sub_add_cancel lt
  nlinarith only [f,g,l,mb,right,congrArg (fun n => x*n) ey,congrArg (fun n => s*n) et,ey,et]

/-- An isolate removes at least its smaller attachment width from the missing
cross pairs available to the endpoints of any residual edge. -/
theorem isolate_width_budget (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8) {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let a (i : V) := (G.neighborFinset i∩A).card
    let b (i : V) := (G.neighborFinset i∩B).card
    R.card=6 → ∀ z∈R,G.neighborFinset z∩R=∅ → ∀ p∈R,∀ q∈R,G.Adj p q →
    a p*b p+a q*b q+min (a z) (b z)+(∑ i∈R,(8-G.degree i))+(G.induce (R:Set V)).edgeFinset.card≤26 := by
  classical
  intro A B R a b six z zr iso p pr q qr pq
  let L (i : V) := mask G A i
  let T (i : V) := mask G B i
  let x (i : V) := (L i∩L z).card
  let y (i : V) := (T i∩T z).card
  have touch (i : V) (ir : i∈R) (ne : i≠z) : 0<x i+y i := by
    have no (k : V) (kr : k∈R) : ¬G.Adj z k := fun e => notMem_empty _ (iso ▸
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,kr⟩ : k∈G.neighborFinset z∩R))
    obtain ⟨w,iw,zw⟩ := SixCycleCut.nonedge_common G sat ne (fun e => no i ir e.symm)
    have out : w∈A∪B := by by_contra h; exact no w (mem_compl.mpr h) zw
    have pos (K : Finset V) (m : w∈K) : 0<(mask G K i∩mask G K z).card := card_pos.mpr ⟨w,mem_inter.mpr
      ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iw,m⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zw,m⟩⟩⟩
    exact (mem_union.mp out).elim (fun h => Nat.add_pos_left (pos A h) _) (fun h => Nat.add_pos_right _ (pos B h))
  have ne (i j : V) (jr : j∈R) (e : G.Adj i j) : i≠z := fun h => notMem_empty _ (iso ▸
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (h ▸ e),jr⟩ : j∈G.neighborFinset z∩R))
  have dis := missing (a z) (b z) (x p) (y p) (x q) (y q)
    (Broom.pieces (J:=L z) (mask_disjoint G sat.prop A pq)) (Broom.pieces (J:=T z) (mask_disjoint G sat.prop B pq))
    (touch p pr (ne p q qr pq)) (touch q qr (ne q p pr pq.symm))
  have geo := IsolateBoxes.triple G sat.prop A B z p q
  simp only [if_pos pq,Nat.add_zero,IsolateBoxes.overlap,inter_comm (mask G A z),inter_comm (mask G B z)] at geo
  change a z*b z+a p*b p+a q*b q≤(DenseThirteen.holes G A B).card+x p*y p+x q*y q at geo
  have eq := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ i∈A,(B\G.neighborFinset i).card)+_+_+_=A.card*B.card+8*R.card at eq
  rw [←SixIsolateCut.holes_sum,six] at eq
  have bound := Nat.mul_le_mul (show A.card≤8 by simpa [A] using cap u) (show B.card≤8 by simpa [B] using cap v)
  change (DenseThirteen.holes G A B).card+(∑ i∈R,(8-G.degree i))+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=_ at eq
  omega

#print axioms isolate_width_budget

private def rows (D n : ℕ) : List Counts := do
  let d ← List.range (D+1)
  let a ← List.range (n-d+1)
  pure ⟨a,n-d-a,d⟩

private theorem row_mem (D n : ℕ) (r : Counts) (lim : r.d≤D) (sz : r.a+r.b+r.d=n) : r∈rows D n := by
  rcases r with ⟨a,b,d⟩
  change d≤D at lim
  change a+b+d=n at sz
  unfold rows
  change _∈List.flatMap _ _
  apply List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  simp [show n-d-a=b by omega]

private def fits (K : ℕ) (p q : Counts) : Prop :=
  p.a+q.a≤7 ∧ p.b+q.b≤7 ∧ p.a*p.b+q.a*q.b≤K
private instance (K : ℕ) (p q : Counts) : Decidable (fits K p q) := by unfold fits; infer_instance

private def edgeCost (p q : Counts) := min (p.a+q.b) (p.b+q.a)
private def pathCost (l c r : Counts) := min (l.a+c.b+r.a) (l.b+c.a+r.b)

-- Retain just the total degree deficit and the cheaper of the two orientations.
private def edgeScores (D K : ℕ) : List (ℕ×ℕ) := do
  let p ← rows D 7
  let q ← rows (D-p.d) 7
  guard (fits K p q)
  pure (p.d+q.d,edgeCost p q)

private def pathScores (D K : ℕ) : List (ℕ×ℕ) := do
  let c ← rows D 6
  let l ← (rows (D-c.d) 7).filter fun l => decide (fits K l c)
  let r ← (rows (D-c.d-l.d) 7).filter fun r => decide (fits K r c)
  pure (l.d+c.d+r.d,pathCost l c r)

private theorem edge_mem (D K : ℕ) (p q : Counts) (dp : p.d+q.d≤D)
    (sp : p.a+p.b+p.d=7) (sq : q.a+q.b+q.d=7) (ok : fits K p q) :
    (p.d+q.d,edgeCost p q)∈edgeScores D K := by
  unfold edgeScores
  apply List.mem_flatMap.mpr ⟨p,row_mem _ _ _ (by omega) sp,?_⟩
  apply List.mem_flatMap.mpr ⟨q,row_mem _ _ _ (by omega) sq,?_⟩
  simp [ok]

private theorem path_mem (D K : ℕ) (l c r : Counts) (dp : l.d+c.d+r.d≤D)
    (sl : l.a+l.b+l.d=7) (sc : c.a+c.b+c.d=6) (sr : r.a+r.b+r.d=7)
    (lc : fits K l c) (rc : fits K r c) : (l.d+c.d+r.d,pathCost l c r)∈pathScores D K := by
  unfold pathScores
  apply List.mem_flatMap.mpr ⟨c,row_mem _ _ _ (by omega) sc,?_⟩
  apply List.mem_flatMap.mpr ⟨l,List.mem_filter.mpr ⟨row_mem _ _ _ (by omega) sl,decide_eq_true lc⟩,?_⟩
  apply List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨row_mem _ _ _ (by omega) sr,decide_eq_true rc⟩,?_⟩
  simp

private def audit (D w : ℕ) : Bool :=
  let K := 23-D-w
  let paths := (pathScores D K).eraseDups
  (edgeScores D K).eraseDups.all fun e => paths.all fun p =>
    decide (e.1+p.1≤D → 2*w+(D-e.1-p.1)≤8 → w+e.2+p.2≤17)

set_option maxHeartbeats 2500000 in
private theorem checked : ∀ D w : Fin 5,audit D.val w.val=true := by
  intro D w
  fin_cases D <;> fin_cases w <;> decide +kernel

private theorem combine (D w : ℕ) (small : D≤4) (width : w≤4)
    (p q l c r : Counts) (defects : p.d+q.d+(l.d+c.d+r.d)≤D)
    (zw : 2*w+(D-(p.d+q.d)-(l.d+c.d+r.d))≤8)
    (sp : p.a+p.b+p.d=7) (sq : q.a+q.b+q.d=7) (sl : l.a+l.b+l.d=7)
    (sc : c.a+c.b+c.d=6) (sr : r.a+r.b+r.d=7)
    (ep : fits (23-D-w) p q) (lp : fits (23-D-w) l c) (rp : fits (23-D-w) r c) :
    w+edgeCost p q+pathCost l c r≤17 := by
  have auditOK := checked ⟨D,by omega⟩ ⟨w,by omega⟩
  change audit D w=true at auditOK
  unfold audit at auditOK
  have e := List.all_eq_true.mp auditOK _ (List.mem_eraseDups.mpr (edge_mem D (23-D-w) p q (by omega) sp sq ep))
  have s := List.all_eq_true.mp e _ (List.mem_eraseDups.mpr (path_mem D (23-D-w) l c r (by omega) sl sc sr lp rp))
  exact of_decide_eq_true s defects zw

private def neighbors (i : Fin 6) : Finset (Fin 6) := ![∅,{2},{1},{4},{3,5},{4}] i
private def degrees : Fin 6 → ℕ := ![0,1,1,1,2,1]
private def tint (z e t : Bool) : Fin 6 → Bool := ![z,e,!e,t,!t,t]

-- The five nonisolates have total degree at most six. Parity forces
-- one vertex of degree two and four of degree one.
private theorem label (R : Finset V) (six : R.card=6) (sparse : (G.induce (R:Set V)).edgeFinset.card≤3)
    (z : V) (zr : z∈R) (iso : G.neighborFinset z∩R=∅)
    (unique : ∀ i∈R,G.neighborFinset i∩R=∅ → i=z) :
    ∃ f : Fin 6 → V, Function.Injective f ∧ R=univ.image f ∧
      ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors i := by
  classical
  let S := R.erase z
  let N (i : V) := G.neighborFinset i∩R
  let k (i : V) := (N i).card
  have ks : S.card=5 := by rw [show S=R.erase z from rfl,card_erase_of_mem zr,six]
  have pos (x) (xs : x∈S) : 1≤k x := by
    by_contra! no
    exact (mem_erase.mp xs).1 (unique x (mem_erase.mp xs).2 (card_eq_zero.mp (show k x=0 by omega)))
  have total := FiveHighParts.induced_volume G R
  change (∑ i∈R,k i)=2*(G.induce (R:Set V)).edgeFinset.card at total
  have strip := sum_erase_add (s:=R) k zr
  change (∑ i∈S,k i)+k z=_ at strip
  have zero : k z=0 := by simp [k,N,iso]
  obtain ⟨c,cs,high⟩ : ∃ c∈S,2≤k c := by
    by_contra! all
    have h := sum_congr (s₁:=S) rfl fun i im => show k i=1 by have := pos i im; have := all i im; omega
    simp only [sum_const,ks,Nat.nsmul_eq_mul] at h
    change (∑ i∈S,k i)=5 at h
    have parity : 5=2*(G.induce (R:Set V)).edgeFinset.card := by omega
    omega
  let T := S.erase c
  have sz : T.card=4 := by rw [show T=S.erase c from rfl,card_erase_of_mem cs,ks]
  have tally := sum_erase_add (s:=S) k cs
  change (∑ i∈T,k i)+k c=_ at tally
  have minsum := sum_le_sum (s:=T) fun i im => pos i (mem_erase.mp im).2
  rw [sum_const,sz] at minsum
  change 4≤∑ i∈T,k i at minsum
  have kc : k c=2 := by omega
  have rest (i) (it : i∈T) : k i=1 := by
    have mins := sum_le_sum (s:=T.erase i) fun j jm => pos j (mem_erase.mp (mem_erase.mp jm).2).2
    rw [sum_const,card_erase_of_mem it,sz] at mins
    change 3≤∑ j∈T.erase i,k j at mins
    have := sum_erase_add (s:=T) k it
    have := pos i (mem_erase.mp it).2
    omega
  obtain ⟨l,r,lr,nc⟩ := card_eq_two.mp kc
  have cr := (mem_erase.mp cs).2
  have ct (i) (im : i∈N c) : i∈T := by
    obtain ⟨e,ir⟩ := mem_inter.mp im
    have ci := (G.mem_neighborFinset _ _).mp e
    apply mem_erase.mpr ⟨ci.ne.symm,mem_erase.mpr ⟨?_,ir⟩⟩
    intro iz
    exact notMem_empty _ (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (iz ▸ ci.symm),cr⟩ : c∈G.neighborFinset z∩R))
  have lc : l∈N c := nc ▸ mem_insert_self _ _
  have rc : r∈N c := nc ▸ mem_insert_of_mem (mem_singleton_self _)
  have inc := fun i (it : i∈T) => (mem_erase.mp (mem_erase.mp it).2).2
  let F := T\N c
  have fs : F.card=2 := by rw [show F=T\N c from rfl,card_sdiff_of_subset ct,sz,show (N c).card=2 from kc]
  obtain ⟨p,q,pq,fset⟩ := card_eq_two.mp fs
  have pf : p∈F := fset ▸ mem_insert_self _ _
  have qf : q∈F := fset ▸ mem_insert_of_mem (mem_singleton_self _)
  have near (i j) (it : i∈T) (jr : j∈R) (e : G.Adj i j) : N i={j} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,jr⟩))
      (by rw [card_singleton]; exact (rest i it).le)).symm
  have cl := (G.mem_neighborFinset _ _).mp (mem_inter.mp lc).1
  have cx := (G.mem_neighborFinset _ _).mp (mem_inter.mp rc).1
  have nl := near l c (ct _ lc) cr cl.symm
  have nr := near r c (ct _ rc) cr cx.symm
  have pm := (mem_sdiff.mp pf).1
  have qm := (mem_sdiff.mp qf).1
  obtain ⟨j,jm⟩ := card_pos.mp (show 0<(N p).card by change 0<k p; rw [rest p pm]; decide)
  have jp := ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm
  have jr := (mem_inter.mp jm).2
  have pn : p∈N j := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr jp,inc _ pm⟩
  have jf : j∈F := by
    have jc : j≠c := fun eq => (mem_sdiff.mp pf).2 (eq ▸ pn)
    have jz : j≠z := fun eq => notMem_empty _ (iso ▸ (eq ▸ pn : p∈G.neighborFinset z∩R))
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨jc,mem_erase.mpr ⟨jz,jr⟩⟩,?_⟩
    intro hn
    rw [nc,mem_insert,mem_singleton] at hn
    rcases hn with rfl|rfl
    · exact (mem_erase.mp pm).1 (mem_singleton.mp (nl ▸ pn))
    · exact (mem_erase.mp pm).1 (mem_singleton.mp (nr ▸ pn))
  have jq : j=q := by rw [fset,mem_insert,mem_singleton] at jf; exact jf.resolve_left jp.ne
  have edge : G.Adj p q := jq ▸ jp.symm
  have np := near p q pm (inc _ qm) edge
  have nq := near q p qm (inc _ pm) edge.symm
  let f : Fin 6 → V := ![z,p,q,l,c,r]
  have labels : univ.image f={z,p,q,l,c,r} := by
    ext x
    simp only [mem_image,mem_univ,true_and,Fin.exists_fin_succ,mem_insert,mem_singleton]
    change (z=x ∨ p=x ∨ q=x ∨ l=x ∨ c=x ∨ _) ↔ _
    simp [f,eq_comm]
  have partition : F∪N c=T := sdiff_union_of_subset ct
  have cover : R=univ.image f := by
    rw [labels,←insert_erase zr,show R.erase z=S from rfl,←insert_erase cs,show S.erase c=T from rfl,←partition,fset,nc]
    ext; simp only [mem_insert,mem_union,mem_singleton]; tauto
  have inj : Function.Injective f := by
    have eq : (univ.image f).card=(univ : Finset (Fin 6)).card := by rw [←cover,six,card_univ,Fintype.card_fin]
    exact fun _ _ e => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) e
  have masks (i : Fin 6) : N (f i)=(neighbors i).image f := by
    fin_cases i
    · simpa [neighbors,f,N] using iso
    · simpa [neighbors,f] using np
    · simpa [neighbors,f] using nq
    · simpa [neighbors,f] using nl
    · simpa [neighbors,f] using nc
    · simpa [neighbors,f] using nr
  refine ⟨f,inj,cover,?_⟩
  intro i j
  have inside : f j∈R := cover ▸ mem_image_of_mem f (mem_univ _)
  have h := congrArg (fun s : Finset V => f j∈s) (masks i)
  simpa [N,inside,inj.eq_iff] using Iff.of_eq h

/-- If exactly one of the six residual vertices is isolated, deleting
at most seventeen edges makes the whole graph bipartite. -/
theorem unique_isolate_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (∃! z,z∈R ∧ G.neighborFinset z∩R=∅) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six unique
  by_contra bad
  obtain ⟨z,⟨zm,iso⟩,only⟩ := unique
  have sparse := TreeOverlap.at_most_three_residual_edges G sat order mass cap uv six bad
  obtain ⟨f,inj,cover,shape⟩ := label G R six sparse z zm iso (fun i im hi => only i ⟨im,hi⟩)
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let D := ∑ i∈R,(8-G.degree i)
  let r (i : Fin 6) := FourBlocks.vertex G A B (f i)
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have pull (F : V → ℕ) : (∑ i∈R,F i)=∑ j,F (f j) := by rw [cover,sum_image fun _ _ _ _ eq => inj eq]
  have count (i : Fin 6) : (mask G R (f i)).card=degrees i := by
    have eq : mask G R (f i)=(neighbors i).image f := by
      ext w
      constructor
      · intro m
        obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ (mem_inter.mp m).2)
        exact mem_image_of_mem f ((shape i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
      · intro m
        obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((shape i j).mpr jm),inside j⟩
    rw [eq,card_image_of_injective _ inj]
    exact (by decide : ∀ j : Fin 6,(neighbors j).card=degrees j) i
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
  let w := min (r 0).a (r 0).b
  have condition (i j : Fin 6) (ij : j∈neighbors i) : fits (23-D-w) (r i) (r j) := by
    have e := (shape i j).mpr ij
    have empty : G.neighborFinset (f 0)∩R=∅ := card_eq_zero.mp ((count 0).trans (by decide))
    have price := isolate_width_budget G sat mass.ge cap uv six (f 0) (inside 0) empty (f i) (inside i) (f j) (inside j) e
    change (r i).a*(r i).b+(r j).a*(r j).b+w+D+(G.induce (R:Set V)).edgeFinset.card≤26 at price
    rw [e3] at price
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
  have s1 := split 1
  have s2 := split 2
  have s3 := split 3
  have s4 := split 4
  have s5 := split 5
  change (r 0).a+(r 0).b+(r 0).d+0=8 at s0
  change (r 1).a+(r 1).b+(r 1).d+1=8 at s1
  change (r 2).a+(r 2).b+(r 2).d+1=8 at s2
  change (r 3).a+(r 3).b+(r 3).d+1=8 at s3
  change (r 4).a+(r 4).b+(r 4).d+2=8 at s4
  change (r 5).a+(r 5).b+(r 5).d+1=8 at s5
  have wa : w≤(r 0).a := Nat.min_le_left ..
  have wb : w≤(r 0).b := Nat.min_le_right ..
  have cheap := combine D w small (by omega) (r 1) (r 2) (r 3) (r 4) (r 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (condition 1 2 (by decide)) (condition 3 4 (by decide)) (condition 5 4 (by decide))
  have choose (a b : ℕ) : ∃ t : Bool,(if t then a else b)=min a b := by
    by_cases h : a≤b
    · exact ⟨true,by simp [h]⟩
    · exact ⟨false,by simp [Nat.min_def,h]⟩
  obtain ⟨s,sw⟩ := choose (r 0).a (r 0).b
  obtain ⟨e,ew⟩ := choose ((r 1).a+(r 2).b) ((r 1).b+(r 2).a)
  obtain ⟨t,tw⟩ := choose ((r 3).a+(r 4).b+(r 5).a) ((r 3).b+(r 4).a+(r 5).b)
  let g (v : V) := decide (v∈(univ.filter fun i => tint s e t i=true).image f)
  have gf (i : Fin 6) : g (f i)=tint s e t i := by simp [g,inj.eq_iff]
  have ok (i) (im : i∈R) (j) (jm : j∈R) (edge : G.Adj i j) : g i≠g j := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp (cover ▸ im)
    obtain ⟨b,_,rfl⟩ := mem_image.mp (cover ▸ jm)
    rw [gf,gf]
    exact (by decide : ∀ s e t : Bool,∀ a b : Fin 6,b∈neighbors a → tint s e t a≠tint s e t b) s e t a b ((shape a b).mp edge)
  have lo := ComponentCut.orientation_lower G sat.prop uv bad g ok
  change 18≤∑ i∈R,if g i then (mask G A i).card else (mask G B i).card at lo
  rw [pull] at lo
  change 18≤∑ i,if g (f i) then (r i).a else (r i).b at lo
  simp only [gf,Fin.sum_univ_succ] at lo
  change (if s then (r 0).a else (r 0).b)=w at sw
  unfold edgeCost pathCost at cheap
  rw [←sw,←ew,←tw] at cheap
  cases s <;> cases e <;> cases t <;> simp [tint] at lo cheap <;> omega

#print axioms unique_isolate_cut

/-- In any remaining counterexample at least two of the six common
nonneighbours of adjacent vertices have all their neighbours outside those six. -/
theorem two_isolates_necessary (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ z∈R,∃ w∈R,z≠w ∧ G.neighborFinset z∩R=∅ ∧ G.neighborFinset w∩R=∅ := by
  intro R six bad
  obtain ⟨z,zr,iso⟩ := ThreeMatching.residual_has_isolate G sat order mass cap uv six bad
  by_contra no
  apply bad (unique_isolate_cut G sat order mass cap uv six ⟨z,⟨zr,iso⟩,?_⟩)
  intro w wm
  by_contra ne
  exact no ⟨z,zr,w,wm.1,Ne.symm ne,iso,wm.2⟩

#print axioms two_isolates_necessary

/-- If exactly three edges remain, precisely two of the six vertices are isolated. -/
theorem three_edges_two_isolates (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=3 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (R.filter fun z => G.neighborFinset z∩R=∅).card=2 := by
  classical
  intro R six three bad
  let I := R.filter fun z => G.neighborFinset z∩R=∅
  obtain ⟨z,zr,w,wr,ne,zi,wi⟩ := two_isolates_necessary G sat order mass cap uv six bad
  have lb : 2≤I.card := by
    have h : ({z,w} : Finset V)⊆I := insert_subset (mem_filter.mpr ⟨zr,zi⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨wr,wi⟩))
    simpa [card_pair ne] using card_le_card h
  change I.card=2
  by_contra! many
  obtain ⟨J,ji,js⟩ := exists_subset_card_eq (show 3≤I.card by omega)
  have jr : J⊆R := ji.trans (filter_subset ..)
  let S := R\J
  have sz : S.card=3 := by rw [show S=R\J from rfl,card_sdiff_of_subset jr,six,js]
  have empty (i) (im : i∈J) : mask G R i=∅ := (mem_filter.mp (ji im)).2
  have eq (i) (im : i∈S) : mask G S i=mask G R i := by
    ext j
    constructor
    · exact fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
    · intro h
      refine mem_inter.mpr ⟨(mem_inter.mp h).1,mem_sdiff.mpr ⟨(mem_inter.mp h).2,?_⟩⟩
      intro jm
      have hit : i∈mask G R j := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm,(mem_sdiff.mp im).1⟩
      rw [empty j jm] at hit
      exact notMem_empty _ hit
  have v := FiveHighParts.induced_volume G R
  change (∑ i∈R,(mask G R i).card)=_ at v
  rw [three,←sum_sdiff jr] at v
  have zero := sum_eq_zero (s:=J) (f:=fun i => (mask G R i).card) fun i im => by rw [empty i im,card_empty]
  obtain ⟨g,ok⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
  have bound := ResidualTree.three_vertices G S sz g fun i im j jm =>
    ok i (mem_sdiff.mp im).1 j (mem_sdiff.mp jm).1
  change (∑ i∈S,(mask G S i).card)≤4 at bound
  rw [sum_congr rfl (fun i im => congrArg card (eq i im))] at bound
  change (∑ i∈S,(mask G R i).card)+_=2*3 at v
  omega

#print axioms three_edges_two_isolates
end Erdos23AdjacentNine.IsolateWidth
