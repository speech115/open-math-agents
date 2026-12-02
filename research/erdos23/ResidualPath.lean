import PathDeficit

/-! A four-vertex path and two isolates in the six common nonneighbours
of adjacent roots. Compare the attachment rectangles of the two end edges
with the four-by-four rectangle of a balanced isolate. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ResidualPath
open PathDeficit (pathNeighbors)
open Broom (Counts)
open private mask mask_add mask_disjoint mono neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private PathDeficit.capacity PathDeficit.degrees PathDeficit.tint PathDeficit.extend from PathDeficit
open private FourBlocks.vertex from FourBlocks
open private IsolateWidth.rows IsolateWidth.row_mem IsolateWidth.edgeCost from IsolateWidth
open private IsolateBoxes.triple IsolateBoxes.overlap from IsolateBoxes
open private Broom.pieces from Broom
open private DenseThirteen.holes from Thirteen
open private SixIsolateCut.holes_sum from SixIsolateCut
open private SixCycleCut.nonedge_common from SixCycleCut

-- x and y count attachments shared with the balanced isolate on the two sides.
private structure Profile where
  r : Counts
  x : ℕ
  y : ℕ

private def allowed (D : ℕ) (r : Counts) (x y : ℕ) : Prop :=
  0<x+y ∧ (D=3 → (0<x → r.b≤y+1) ∧ (0<y → r.a≤x+1))
private instance (D : ℕ) (r : Counts) (x y : ℕ) : Decidable (allowed D r x y) := by
  unfold allowed; infer_instance

private def options (D n : ℕ) : List Profile := do
  let r ← IsolateWidth.rows D n
  let x ← List.range (min 4 r.a+1)
  let y ← List.range (min 4 r.b+1)
  guard (allowed D r x y)
  pure ⟨r,x,y⟩

private theorem option_mem (D n : ℕ) (P : Profile) (d : P.r.d≤D)
    (sum : P.r.a+P.r.b+P.r.d=n) (x : P.x≤min 4 P.r.a) (y : P.y≤min 4 P.r.b)
    (h : allowed D P.r P.x P.y) : P∈options D n := by
  unfold options
  apply List.mem_flatMap.mpr ⟨P.r,IsolateWidth.row_mem _ _ _ d sum,?_⟩
  apply List.mem_flatMap.mpr ⟨P.x,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr ⟨P.y,List.mem_range.mpr (by omega),?_⟩
  simp [h]

private def compatible (D : ℕ) (P Q : Profile) : Prop :=
  P.r.d+Q.r.d≤D ∧ P.r.a+Q.r.a≤7 ∧ P.r.b+Q.r.b≤7 ∧ P.x+Q.x≤4 ∧ P.y+Q.y≤4 ∧
    P.r.a*P.r.b+Q.r.a*Q.r.b+D≤7+P.x*P.y+Q.x*Q.y
private instance (D : ℕ) (P Q : Profile) : Decidable (compatible D P Q) := by unfold compatible; infer_instance

private def ceiling (D t : ℕ) := if t=0 then 2 else if t=D then 6 else 4
private def audit (D : ℕ) :=
  let inner := options D 6
  (options D 7).all fun p => inner.all fun q =>
    decide (compatible D p q → IsolateWidth.edgeCost p.r q.r≤ceiling D (p.r.d+q.r.d))

set_option maxHeartbeats 2000000 in
private theorem checked (D : ℕ) (lo : 1≤D) (hi : D≤3) : audit D=true := by
  interval_cases D <;> decide +kernel

private theorem score (D : ℕ) (lo : 1≤D) (hi : D≤3) (P Q : Profile)
    (pm : P∈options D 7) (qm : Q∈options D 6) (ok : compatible D P Q) :
    IsolateWidth.edgeCost P.r Q.r≤ceiling D (P.r.d+Q.r.d) := by
  have h := checked D lo hi
  unfold audit at h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h _ pm) _ qm) ok

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- If two vertices share a neighbour on one side, the union of their
-- opposite-side neighbours lies among the missing neighbours of that vertex.
private theorem spill (ht : G.CliqueFree 3) (S T : Finset V) (z i : V)
    (four : (mask G T z).card=4) (bound : ∀ n∈S,(T\G.neighborFinset n).card≤5)
    (meet : 0<(mask G S i∩mask G S z).card) :
    (mask G T i).card≤(mask G T i∩mask G T z).card+1 := by
  classical
  obtain ⟨n,nm⟩ := card_pos.mp meet
  have ns := (mem_inter.mp (mem_inter.mp nm).1).2
  have away (j) (hn : n∈mask G S j) : mask G T j⊆T\G.neighborFinset n := by
    intro y ym
    exact mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun e => neighbor_independent G ht j n y
      (mem_inter.mp hn).1 (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp e)⟩
  have h := card_le_card (union_subset (away i (mem_inter.mp nm).1) (away z (mem_inter.mp nm).2))
  have eq := card_union_add_card_inter (mask G T i) (mask G T z)
  have := bound n ns
  omega

/-- If the six common nonneighbours of adjacent roots induce a four-vertex
path and two isolated vertices, seventeen deletions suffice. -/
theorem path_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    ∀ f : Fin 6 → V, Function.Injective f → R=univ.image f →
    (∀ i j,G.Adj (f i) (f j) ↔ j∈PathDeficit.pathNeighbors i) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R f inj cover shape
  by_contra bad
  let D := ∑ i∈R,(8-G.degree i)
  let width (i : Fin 6) := min (mask G A (f i)).card (mask G B (f i)).card
  obtain ⟨z0,z1,low,high,one,_,_⟩ := PathDeficit.path_obstruction G sat order mass cap uv f inj cover shape bad
  change 1≤D at low
  change D≤3 at high
  have six : R.card=6 := by rw [cover,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let r (i : Fin 6) := FourBlocks.vertex G A B (f i)
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have pull (F : V → ℕ) : (∑ i∈R,F i)=∑ j,F (f j) := by rw [cover,sum_image fun _ _ _ _ eq => inj eq]
  have count (i : Fin 6) : (mask G R (f i)).card=PathDeficit.degrees i := by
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
    exact (by decide : ∀ j : Fin 6,(pathNeighbors j).card=PathDeficit.degrees j) i
  have e3 : (G.induce (R:Set V)).edgeFinset.card=3 := by
    have vol := FiveHighParts.induced_volume G R
    change (∑ i∈R,(mask G R i).card)=_ at vol
    rw [pull] at vol
    simp only [count] at vol
    rw [show (∑ j,PathDeficit.degrees j)=6 by decide] at vol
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
  have split (i) : (r i).a+(r i).b+(r i).d+PathDeficit.degrees i=8 := by
    have h := mask_add G (f i) (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G (f i) A B sep,count] at h
    change (G.neighborFinset (f i)∩univ).card=(r i).a+(r i).b+PathDeficit.degrees i at h
    rw [inter_univ,G.card_neighborFinset_eq_degree] at h
    have d : (r i).d+G.degree (f i)=8 := Nat.sub_add_cancel (cap _)
    omega
  have chooseZ : ∃ z : Fin 6,(z=0 ∨ z=1) ∧ (r z).a=4 ∧ (r z).b=4 := by
    by_cases eq : D=1
    · have hh := (one eq).2
      change max (width 0) (width 1)=4 at hh
      have sums (j : Fin 6) (hj : j=0 ∨ j=1) : (r j).a+(r j).b≤8 := by have := split j; omega
      have bal (j : Fin 6) (hj : j=0 ∨ j=1) (hw : 4≤width j) : (r j).a=4 ∧ (r j).b=4 := by
        change 4≤min (r j).a (r j).b at hw
        have := sums j hj; omega
      by_cases h : 4≤width 0
      · exact ⟨0,Or.inl rfl,bal 0 (Or.inl rfl) h⟩
      · exact ⟨1,Or.inr rfl,bal 1 (Or.inr rfl) (by omega)⟩
    · obtain ⟨_,a,b⟩ := PathDeficit.path_twin_isolates G sat order mass cap uv f inj cover shape (show 2≤D by omega) bad
      exact ⟨0,Or.inl rfl,a,b⟩
  obtain ⟨z,zlabel,az,bz⟩ := chooseZ
  have iz : mask G R (f z)=∅ := card_eq_zero.mp ((count z).trans (by rcases zlabel with rfl|rfl <;> decide))
  change G.neighborFinset (f z)∩R=∅ at iz
  let L (i : Fin 6) := mask G A (f i)
  let T (i : Fin 6) := mask G B (f i)
  let P (i : Fin 6) : Profile := ⟨r i,(L i∩L z).card,(T i∩T z).card⟩
  change (L z).card=4 at az
  change (T z).card=4 at bz
  have account := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ i∈A,(B\G.neighborFinset i).card)+_+_+_=A.card*B.card+8*R.card at account
  rw [←SixIsolateCut.holes_sum,six,e3,mass] at account
  have ac : A.card≤8 := by simpa [A] using cap u
  have bc : B.card≤8 := by simpa [B] using cap v
  have hh := Nat.mul_le_mul ac bc
  change (DenseThirteen.holes G A B).card+D+86+3=_ at account
  have holes : (DenseThirteen.holes G A B).card+D≤23 := by omega
  have limit (x : V) : (mask G R x).card≤4 := by
    have h := PathDeficit.capacity G R f inj cover sat.prop shape x
    change (G.neighborFinset x∩R).card≤4; omega
  have atMostFive (root : V) (S U : Finset V) (side : S=G.neighborFinset root) (us : U.card≤8)
      (wu : S∪U=A∪B) (ss : Disjoint S U) (three : D=3) (x : V) (xs : x∈S) : (U\G.neighborFinset x).card≤5 := by
    have xw : x∈A∪B := wu ▸ mem_union_left U xs
    have xr : x∉R := fun h => (mem_compl.mp h) xw
    have bill := sum_le_sum_of_subset (f:=fun i => 8-G.degree i) (subset_univ (insert x R))
    rw [sum_insert xr] at bill
    change (8-G.degree x)+D≤_ at bill
    have onside : mask G S x=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y ym
      exact neighbor_independent G sat.prop root x y (side ▸ xs) (side ▸ (mem_inter.mp ym).2) ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    have parts := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,←wu,mask_add G x S U ss,onside,card_empty,zero_add] at parts
    change (G.neighborFinset x∩univ).card=(mask G U x).card+(mask G R x).card at parts
    rw [inter_univ,G.card_neighborFinset_eq_degree] at parts
    have h := card_sdiff_add_card_inter U (G.neighborFinset x)
    rw [inter_comm] at h
    change _+(mask G U x).card=U.card at h
    have := limit x; omega
  have member (i : Fin 6) (ne : i≠z) (n : ℕ) (size : (r i).a+(r i).b+(r i).d=n) : P i∈options D n := by
    have xlim := le_min ((card_le_card (inter_subset_right (s₁:=L i) (s₂:=L z))).trans az.le) (card_le_card (inter_subset_left (s₁:=L i) (s₂:=L z)))
    have ylim := le_min ((card_le_card (inter_subset_right (s₁:=T i) (s₂:=T z))).trans bz.le) (card_le_card (inter_subset_left (s₁:=T i) (s₂:=T z)))
    have d := single_le_sum (s:=R) (f:=fun i => 8-G.degree i) (fun _ _ => Nat.zero_le _) (inside i)
    apply option_mem _ _ _ d size xlim ylim
    obtain ⟨x,ix,zx⟩ := SixCycleCut.nonedge_common G sat (fun e => ne (inj e))
      (fun e => notMem_empty _ (iz ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,inside i⟩ : f i∈G.neighborFinset (f z)∩R)))
    have out : x∈A∪B := by by_contra h; exact notMem_empty _ (iz ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zx,mem_compl.mpr h⟩ : x∈G.neighborFinset (f z)∩R))
    have pos (S : Finset V) (xs : x∈S) : 0<(mask G S (f i)∩mask G S (f z)).card := card_pos.mpr ⟨x,mem_inter.mpr
      ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ix,xs⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zx,xs⟩⟩⟩
    refine ⟨(mem_union.mp out).elim (fun h => Nat.add_pos_left (pos A h) _) (fun h => Nat.add_pos_right _ (pos B h)),?_⟩
    intro three
    exact ⟨spill G sat.prop A B (f z) (f i) bz (atMostFive u A B rfl bc rfl sep three),
      spill G sat.prop B A (f z) (f i) az (atMostFive v B A rfl ac (union_comm _ _) sep.symm three)⟩
  have pair (i j : Fin 6) (ij : j∈pathNeighbors i) (dij : (r i).d+(r j).d≤D) : compatible D (P i) (P j) := by
    have e := (shape i j).mpr ij
    have geo := IsolateBoxes.triple G sat.prop A B (f z) (f i) (f j)
    simp only [if_pos e,Nat.add_zero,IsolateBoxes.overlap,inter_comm (mask G A (f z)),inter_comm (mask G B (f z))] at geo
    change (L z).card*(T z).card+(r i).a*(r i).b+(r j).a*(r j).b≤(DenseThirteen.holes G A B).card+(P i).x*(P i).y+(P j).x*(P j).y at geo
    rw [az,bz] at geo
    have a := Broom.pieces (J:=L z) (mask_disjoint G sat.prop A e)
    have b := Broom.pieces (J:=T z) (mask_disjoint G sat.prop B e)
    change (P i).x+(P j).x≤(L z).card at a
    change (P i).y+(P j).y≤(T z).card at b
    have side (K : Finset V) (t : V) (tm : t∈K) (kc : K.card≤8) (no : ∀ s : Fin 6,¬G.Adj (f s) t) :
        (mask G K (f i)).card+(mask G K (f j)).card≤7 := by
      have inc (s) : mask G K (f s)⊆K.erase t := fun x m =>
        mem_erase.mpr ⟨fun eq => no s (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1),(mem_inter.mp m).2⟩
      have le := card_le_card (union_subset (inc i) (inc j))
      rw [card_union_of_disjoint (mask_disjoint G sat.prop K e),card_erase_of_mem tm] at le; omega
    refine ⟨dij,side A v ((G.mem_neighborFinset _ _).mpr uv) (by simpa [A] using cap u) ?_,
      side B u ((G.mem_neighborFinset _ _).mpr uv.symm) (by simpa [B] using cap v) ?_,a.trans az.le,b.trans bz.le,?_⟩
    · exact fun s h => (mem_compl.mp (inside s)) (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm))
    · exact fun s h => (mem_compl.mp (inside s)) (mem_union_left _ ((G.mem_neighborFinset _ _).mpr h.symm))
    · change (r i).a*(r i).b+(r j).a*(r j).b+D≤7+(P i).x*(P i).y+(P j).x*(P j).y
      omega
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
  have w0 : width 0≤4 := by change min (r 0).a (r 0).b≤4; omega
  have w1 : width 1≤4 := by change min (r 1).a (r 1).b≤4; omega
  have zero0 : (r 0).d=0 := by change 8-G.degree (f 0)=0; omega
  have zero1 : (r 1).d=0 := by change 8-G.degree (f 1)=0; omega
  have fresh (i : Fin 6) (h : 2 ≤ i.val) : i≠z := by rcases zlabel with rfl|rfl <;> intro eq <;> subst i <;> norm_num at h
  have e := score D low high (P 2) (P 3) (member 2 (fresh 2 (by decide)) 7 (by omega))
    (member 3 (fresh 3 (by decide)) 6 (by omega)) (pair 2 3 (by decide) (by omega))
  have h := score D low high (P 5) (P 4) (member 5 (fresh 5 (by decide)) 7 (by omega))
    (member 4 (fresh 4 (by decide)) 6 (by omega)) (pair 5 4 (by decide) (by omega))
  change IsolateWidth.edgeCost (r 2) (r 3)≤ceiling D ((r 2).d+(r 3).d) at e
  change IsolateWidth.edgeCost (r 5) (r 4)≤ceiling D ((r 5).d+(r 4).d) at h
  have totalCost : width 0+width 1+IsolateWidth.edgeCost (r 2) (r 3)+IsolateWidth.edgeCost (r 5) (r 4)+1≤17 := by
    unfold ceiling at e h; split_ifs at e h <;> omega
  have choose (a b : ℕ) : ∃ t : Bool,(if t then a else b)=min a b := by
    by_cases h : a≤b
    · exact ⟨true,by simp [h]⟩
    · exact ⟨false,by simp [Nat.min_def,h]⟩
  obtain ⟨z,zw⟩ := choose (r 0).a (r 0).b
  obtain ⟨w,ww⟩ := choose (r 1).a (r 1).b
  obtain ⟨e,ew⟩ := choose ((r 2).a+(r 3).b) ((r 2).b+(r 3).a)
  obtain ⟨h,hw⟩ := choose ((r 5).a+(r 4).b) ((r 5).b+(r 4).a)
  let g (v : V) := decide (v∈(univ.filter fun i => PathDeficit.tint z w e h i=true).image f)
  have gf (i : Fin 6) : g (f i)=PathDeficit.tint z w e h i := by simp [g,inj.eq_iff]
  obtain ⟨c,hc⟩ := PathDeficit.extend G sat.prop uv g
  change lossOn G univ c=lossOn G R g+2*(∑ i∈R,if g i then (mask G A i).card else (mask G B i).card) at hc
  have localCost : lossOn G R g≤2 := by
    unfold lossOn
    rw [pull]
    simp_rw [pull]
    simp only [mono,shape,gf]
    exact (by decide : ∀ z w e h : Bool,(∑ i,∑ j,if j∈pathNeighbors i ∧ PathDeficit.tint z w e h i=PathDeficit.tint z w e h j then (1:ℕ) else 0)≤2) z w e h
  rw [pull] at hc
  change lossOn G univ c=lossOn G R g+2*(∑ i,if g (f i) then (r i).a else (r i).b) at hc
  simp only [gf,Fin.sum_univ_succ] at hc
  change (if z then (r 0).a else (r 0).b)=width 0 at zw
  change (if w then (r 1).a else (r 1).b)=width 1 at ww
  have bound : lossOn G univ c≤2*(width 0+width 1+IsolateWidth.edgeCost (r 2) (r 3)+IsolateWidth.edgeCost (r 5) (r 4)+1) := by
    rw [←zw,←ww]
    unfold IsolateWidth.edgeCost
    rw [←ew,←hw]
    cases e <;> cases h <;> simp [PathDeficit.tint] at hc ⊢ <;> omega
  exact bad ⟨c,by omega⟩

#print axioms path_cut


-- Six bits encode the unordered pairs on the four vertices other than the isolates.
private def diagram (a b c d e f : Bool) (i j : Fin 6) : Bool :=
  (![![false,false,false,false,false,false],![false,false,false,false,false,false],
     ![false,false,false,a,b,c],![false,false,a,false,d,e],
     ![false,false,b,d,false,f],![false,false,c,e,f,false]] : Fin 6 → Fin 6 → Bool) i j

-- The twelve orders of a four-vertex path up to reversal.
private def orders : List (Fin 6 → Fin 6) := [
  ![0,1,2,3,4,5],
  ![0,1,2,3,5,4],
  ![0,1,2,4,3,5],
  ![0,1,2,4,5,3],
  ![0,1,2,5,3,4],
  ![0,1,2,5,4,3],
  ![0,1,3,2,4,5],
  ![0,1,3,2,5,4],
  ![0,1,3,4,2,5],
  ![0,1,3,5,2,4],
  ![0,1,4,2,3,5],
  ![0,1,4,3,2,5]]

private theorem four_vertices : ∀ a b c d e f : Bool,
    let E := diagram a b c d e f
    (∑ i,∑ j,if E i j then 1 else 0)= (6:ℕ) →
    (∃ t : Fin 6,∀ i j,E i j=true → i=t ∨ j=t) ∨
    (∃ i j k : Fin 6,E i j=true ∧ E i k=true ∧ E j k=true) ∨
    orders.any (fun p => decide (Function.Bijective p ∧ ∀ i j,E (p i) (p j)=true ↔ j∈pathNeighbors i))=true := by
  decide +kernel

set_option maxHeartbeats 1100000 in
/-- In a counterexample, if the six common nonneighbours span three edges,
one of the six is incident to all three. -/
theorem three_edges_force_star (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=3 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ t∈R,∀ x∈R,∀ y∈R,G.Adj x y → x=t ∨ y=t := by
  classical
  intro R six three bad
  obtain ⟨z,zr,w,wr,zw,iz,iw⟩ := IsolateWidth.two_isolates_necessary G sat order mass cap uv six bad
  let C := R\{z,w}
  have ir : {z,w}⊆R := insert_subset zr (singleton_subset_iff.mpr wr)
  have cs : C.card=4 := by rw [show C=R\{z,w} from rfl,card_sdiff_of_subset ir,card_pair zw,six]
  obtain ⟨a,b,c,d,_,_,_,_,_,_,Ceq⟩ := card_eq_four.mp cs
  let h : Fin 6 → V := ![z,w,a,b,c,d]
  have base : univ.image h={z,w,a,b,c,d} := by
    ext x
    simp only [mem_image,mem_univ,true_and,Fin.exists_fin_succ,mem_insert,mem_singleton]
    change (z=x ∨ w=x ∨ a=x ∨ b=x ∨ c=x ∨ _) ↔ _
    simp [h,eq_comm]
  have cover : R=univ.image h := by
    have eq : C∪{z,w}=R := sdiff_union_of_subset ir
    rw [base,←eq,union_comm,Ceq,insert_union,singleton_union]
  have inj : Function.Injective h := by
    have eq : (univ.image h).card=(univ : Finset (Fin 6)).card := by rw [←cover,six,card_univ,Fintype.card_fin]
    exact fun _ _ e => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) e
  have inside (i : Fin 6) : h i∈R := cover ▸ mem_image_of_mem h (mem_univ _)
  let E := diagram (decide (G.Adj a b)) (decide (G.Adj a c)) (decide (G.Adj a d))
    (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj c d))
  have off {t : V} (iso : G.neighborFinset t∩R=∅) (i : Fin 6) : ¬G.Adj t (h i) := fun e =>
    notMem_empty _ (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,inside i⟩ : h i∈G.neighborFinset t∩R))
  have pull (i j : Fin 6) : G.Adj (h i) (h j) ↔ E i j=true := by
    by_cases q : i=0 ∨ i=1
    · rcases q with rfl|rfl
      · rw [show E 0 j=false by fin_cases j <;> rfl]
        exact ⟨fun edge => ((off iz j) edge).elim,fun no => (Bool.noConfusion no)⟩
      · rw [show E 1 j=false by fin_cases j <;> rfl]
        exact ⟨fun edge => ((off iw j) edge).elim,fun no => (Bool.noConfusion no)⟩
    by_cases r : j=0 ∨ j=1
    · rcases r with rfl|rfl
      · rw [show E i 0=false by fin_cases i <;> rfl]
        exact ⟨fun edge => ((off iz i) edge.symm).elim,fun no => (Bool.noConfusion no)⟩
      · rw [show E i 1=false by fin_cases i <;> rfl]
        exact ⟨fun edge => ((off iw i) edge.symm).elim,fun no => (Bool.noConfusion no)⟩
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (q (by decide))
      | exact False.elim (r (by decide))
      | exact ⟨fun edge => decide_eq_true edge,of_decide_eq_true⟩
      | exact ⟨fun edge => decide_eq_true edge.symm,fun edge => (of_decide_eq_true edge).symm⟩
      | exact ⟨fun edge => (edge.ne rfl).elim,fun no => Bool.noConfusion no⟩
  have vol := FiveHighParts.induced_volume G R
  have sums (F : V → ℕ) : (∑ v∈R,F v)=∑ i,F (h i) := by rw [cover,sum_image fun _ _ _ _ eq => inj eq]
  have row (i : Fin 6) : (mask G R (h i)).card=∑ j,if E i j then 1 else 0 := by
    have eq : mask G R (h i)=R.filter (fun x => G.Adj (h i) x) := by ext; simp [mask,and_comm]
    rw [eq,card_filter,sums]
    apply sum_congr rfl
    intro j _
    by_cases yes : E i j=true
    · simp [if_pos ((pull i j).mpr yes),yes]
    · simp [if_neg (fun e => yes ((pull i j).mp e)),yes]
  change (∑ v∈R,(mask G R v).card)=_ at vol
  rw [sums,three] at vol
  simp_rw [row] at vol
  rcases four_vertices (decide (G.Adj a b)) (decide (G.Adj a c)) (decide (G.Adj a d))
    (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj c d)) vol with star|triangle|path
  · obtain ⟨t,ht⟩ := star
    refine ⟨h t,inside t,?_⟩
    intro x xm y ym xy
    obtain ⟨i,_,rfl⟩ := mem_image.mp (cover ▸ xm)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ ym)
    exact (ht i j ((pull i j).mp xy)).imp (congrArg h) (congrArg h)
  · obtain ⟨i,j,k,ij,ik,jk⟩ := triangle
    exact (neighbor_independent G sat.prop (h i) _ _ ((G.mem_neighborFinset _ _).mpr ((pull i j).mpr ij))
      ((G.mem_neighborFinset _ _).mpr ((pull i k).mpr ik)) ((pull j k).mpr jk)).elim
  · obtain ⟨p,_,hp⟩ := List.any_eq_true.mp path
    obtain ⟨bij,adj⟩ := of_decide_eq_true hp
    have onto : univ.image (h ∘ p)=univ.image h := by
      ext x; simp only [mem_image,mem_univ,true_and,Function.comp_apply]
      exact ⟨fun ⟨i,eq⟩ => ⟨p i,eq⟩,fun ⟨j,eq⟩ => by obtain ⟨i,rfl⟩ := bij.2 j; exact ⟨i,eq⟩⟩
    exact (bad (path_cut G sat order mass cap uv (h ∘ p) (inj.comp bij.1) (cover.trans onto.symm)
      (fun i j => (pull (p i) (p j)).trans (adj i j)))).elim

#print axioms three_edges_force_star

end Erdos23AdjacentNine.ResidualPath
