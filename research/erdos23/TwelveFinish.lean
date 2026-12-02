import SquareCut

/-! Classifying the remaining twelve-edge residuals by numbering their
eight vertices, and testing their attachments to the two root sides. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace TwelveFinish

open private SquareCut.Count SquareCut.bits SquareCut.weights SquareCut.holes SquareCut.rows SquareCut.inRows
  SquareCut.dot SquareCut.dot_eq SquareCut.weight_sum SquareCut.holes_sum SquareCut.coll SquareCut.counts
  SquareCut.sum_types SquareCut.classify SquareCut.image4 SquareCut.PathEdges from SquareCut
open private mask mask_add neighbor_independent residual_edge_frame Independent from AdjacentNine
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor ResidualSupports.row_card from Support13

private def template (a b p q : ℕ) (i j : Fin 8) : Bool :=
  let meet (t : Fin 8) := decide (t.val<a ∨ (3≤t.val ∧ t.val<3+b))
  let cross (r s : Fin 8) := decide (r.val<3 ∧ 3≤s.val ∧ s.val<7 ∧
    ¬(r.val<a ∧ s.val<3+b) ∧ ¬(r.val=p ∧ s.val=q))
  if i=7 then meet j else if j=7 then meet i else cross i j || cross j i

/-- The first four numbered graphs are the nonbipartite residual candidates. -/
def model : Fin 6 → Fin 8 → Fin 8 → Bool :=
  ![template 1 1 0 4,template 1 1 1 3,template 1 1 1 4,template 1 2 1 3,template 1 3 0 6,template 2 1 2 3]
private def pin : Fin 4 → Fin 4 → Fin 8 := ![![0,3,1,7],![0,3,2,7],![0,3,1,7],![0,4,1,7]]
private def room : Fin 4 → Fin 4 → ℕ := ![![5,5,4,6],![4,6,4,6],![4,5,5,6],![5,5,5,5]]
private def width : Fin 4 → SquareCut.Count := ![![3,2,4,3,2,3,4,3],![3,2,4,3,2,3,4,3],![3,2,4,2,2,3,4,3],![3,2,4,3,2,3,3,3]]
private def idx (m : Fin 4) : Fin 6 := ⟨m.val,by omega⟩
private abbrev Row := Finset (Fin 8)
private theorem markerEdges : ∀ m,model (idx m) (pin m 0) (pin m 3)=true ∧
    model (idx m) (pin m 1) (pin m 2)=true ∧ model (idx m) (pin m 1) (pin m 3)=true := by decide
private theorem pinInj : ∀ m,Function.Injective (pin m) := by decide
private theorem room_eq : ∀ m i,(univ.filter (fun j => model (idx m) (pin m i) j)).card+room m i=8 := by decide
private theorem row_bound : ∀ (m : Fin 4) (S : Row) (k : Fin 8),
    (∀ i∈S,∀ j∈S,model (idx m) i j=false) →
    (∀ i,SquareCut.bits k i=true ↔ pin m i∈S) → S.card≤width m k := by
  intro m S k
  fin_cases m <;> fin_cases k <;> revert S <;> decide +kernel
private def fee (m : Fin 4) (a b : SquareCut.Count) := SquareCut.dot a (fun i => SquareCut.holes b i+1-width m i)
private def wide (m : Fin 4) (a : SquareCut.Count) := decide (19≤SquareCut.dot a (width m))
private def deltas := List.Nat.antidiagonalTuple 5 2
private def passes (m : Fin 4) (a : SquareCut.Count) := deltas.all fun d =>
  let need (i : Fin 4) := room m i-SquareCut.weights a i-d ⟨i.val,by omega⟩
  (SquareCut.rows (need 0) (need 1) (need 2) (need 3)).all fun b =>
    !wide m b || decide (2<fee m a b+fee m b a+d 0+d 1+d 2+d 3)
private def audit (m : Fin 4) (x y : ℕ) := (List.range (room m 2-1)).all fun z =>
  (List.range (room m 3-1)).all fun w => (SquareCut.rows x y (z+1) (w+1)).all fun a =>
    !wide m a || passes m a
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan0 : ∀ i j : Fin 5,audit 0 (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan1 : ∀ i j : Fin 5,audit 1 (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan2 : ∀ i j : Fin 5,audit 2 (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan3 : ∀ i j : Fin 5,audit 3 (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private theorem scan : ∀ m : Fin 4,∀ i j : Fin 5,audit m (i.val+1) (j.val+1)=true := by
  intro m
  fin_cases m
  · exact scan0
  · exact scan1
  · exact scan2
  · exact scan3

-- The extra missing pair is numbered (0,3). The seven flags record the
-- neighbors of vertex 7. Local permutations below are isomorphism witnesses.
private def li : Fin 3 → Fin 8 := ![0,1,2]
private def ri : Fin 4 → Fin 8 := ![3,4,5,6]
private def raw (f : Fin 8 → Bool) (i j : Fin 8) : Bool :=
  if i=7 then f j else if j=7 then f i else
    decide (((i.val<3 ∧ 3 ≤ j.val) ∨ (j.val<3 ∧ 3 ≤ i.val)) ∧ ¬(f i=true ∧ f j=true) ∧
      ¬(i=0 ∧ j=3) ∧ ¬(i=3 ∧ j=0))
private def valid (f : Fin 8 → Bool) :=
  let a := (univ.filter (fun i => f (li i))).card
  let b := (univ.filter (fun j => f (ri j))).card
  decide (f 7=false ∧ ¬(f 0=true ∧ f 3=true) ∧ 0<a ∧ a<3 ∧ 0<b ∧ b<4 ∧ (a=1 ∨ b=1))
private def code (f : Fin 8 → Bool) : ℕ :=
  (if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0)+(if f 3 then 8 else 0)+(if f 4 then 16 else 0)+(if f 5 then 32 else 0)+(if f 6 then 64 else 0)
private def witness : ℕ → Fin 6 × (Fin 8 → Fin 8)
  | 10 => (1,![1,0,2,3,4,5,6,7])
  | 12 => (1,![2,0,1,3,4,5,6,7])
  | 14 => (5,![1,2,0,3,4,5,6,7])
  | 17 => (0,![0,1,2,4,3,5,6,7])
  | 18 => (2,![1,0,2,4,3,5,6,7])
  | 19 => (2,![2,0,1,7,3,5,6,4])
  | 20 => (2,![2,0,1,4,3,5,6,7])
  | 21 => (2,![1,0,2,7,3,5,6,4])
  | 22 => (0,![0,1,2,7,3,5,6,4])
  | 26 => (3,![1,0,2,3,4,5,6,7])
  | 28 => (3,![2,0,1,3,4,5,6,7])
  | 33 => (0,![0,1,2,5,3,4,6,7])
  | 34 => (2,![1,0,2,5,3,4,6,7])
  | 35 => (2,![2,0,1,7,3,4,6,5])
  | 36 => (2,![2,0,1,5,3,4,6,7])
  | 37 => (2,![1,0,2,7,3,4,6,5])
  | 38 => (0,![0,1,2,7,3,4,6,5])
  | 42 => (3,![1,0,2,3,5,4,6,7])
  | 44 => (3,![2,0,1,3,5,4,6,7])
  | 49 => (0,![7,1,2,6,3,4,5,0])
  | 50 => (3,![7,0,2,3,6,4,5,1])
  | 52 => (3,![7,0,1,3,6,4,5,2])
  | 58 => (2,![7,0,2,6,3,4,5,1])
  | 60 => (2,![7,0,1,6,3,4,5,2])
  | 65 => (0,![0,1,2,6,3,4,5,7])
  | 66 => (2,![1,0,2,6,3,4,5,7])
  | 67 => (2,![2,0,1,7,3,4,5,6])
  | 68 => (2,![2,0,1,6,3,4,5,7])
  | 69 => (2,![1,0,2,7,3,4,5,6])
  | 70 => (0,![0,1,2,7,3,4,5,6])
  | 74 => (3,![1,0,2,3,6,4,5,7])
  | 76 => (3,![2,0,1,3,6,4,5,7])
  | 81 => (0,![7,1,2,5,3,4,6,0])
  | 82 => (3,![7,0,2,3,5,4,6,1])
  | 84 => (3,![7,0,1,3,5,4,6,2])
  | 90 => (2,![7,0,2,5,3,4,6,1])
  | 92 => (2,![7,0,1,5,3,4,6,2])
  | 97 => (0,![7,1,2,4,3,5,6,0])
  | 98 => (3,![7,0,2,3,4,5,6,1])
  | 100 => (3,![7,0,1,3,4,5,6,2])
  | 106 => (2,![7,0,2,4,3,5,6,1])
  | 108 => (2,![7,0,1,4,3,5,6,2])
  | 113 => (4,![0,1,2,4,5,6,3,7])
  | 114 => (1,![2,0,7,1,4,5,6,3])
  | 116 => (1,![1,0,7,2,4,5,6,3])
  | _ => (0,id)
private theorem atlas : ∀ f : Fin 8 → Bool,valid f=true →
    let w := witness (code f)
    Function.Injective w.2 ∧ ∀ i j,model w.1 i j=raw f (w.2 i) (w.2 j) := by decide +kernel
private def color : Fin 6 → Fin 8 → Bool := ![![false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false],![false,false,false,false,false,false,false,false],![true,false,false,true,true,true,true,false],![true,true,true,true,false,false,false,false]]
private theorem bip : ∀ m : Fin 6,4≤m.val → ∀ i j,model m i j=true → color m i≠color m j := by decide
private theorem labels : ∀ k : Fin 8,(∃ i,k=li i) ∨ (∃ j,k=ri j) ∨ k=7 := by decide
private theorem formulas : ∀ f : Fin 8 → Bool,f 7=false →
    (∀ i j,raw f (li i) (li j)=false) ∧ (∀ i j,raw f (ri i) (ri j)=false) ∧
    (∀ i j,raw f i j=raw f j i) ∧ (∀ i,raw f 7 i=f i) ∧
    (∀ i j,raw f (li i) (ri j)=true ↔ ¬(f (li i)=true ∧ f (ri j)=true) ∧ ¬(i=0 ∧ j=0)) := by decide +kernel

open scoped Classical
open SquareCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- None of the four numbered nonbipartite fringe models can occur in
a twelve-edge residual at two adjacent degree-seven roots. -/
theorem adjacent_sevens_no_four_fringe_models_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∀ m : Fin 4,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ model ⟨m.val,by omega⟩ i j=true := by
  classical
  intro F size m ⟨e,adj⟩
  change ∀ i j,G.Adj (e i).1 (e j).1 ↔ model (idx m) i j=true at adj
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let d (x : V) := 8-G.degree x
  let J := mask G F
  let row (x : V) := univ.filter (fun i => G.Adj x (e i).1)
  let mark (i : Fin 4) := (e (pin m i)).1
  have inj : Function.Injective mark := fun _ _ h => pinInj m (e.injective (Subtype.ext h))
  have imageF : SquareCut.image4 mark⊆F := by
    intro x xm
    obtain ⟨i,_,rfl⟩ := mem_image.mp xm
    exact (e (pin m i)).2
  obtain ⟨ex,ey,ez⟩ := markerEdges m
  obtain ⟨tag,marks,_⟩ := SquareCut.classify G sat.prop mark inj ⟨(adj ..).mpr ex,(adj ..).mpr ey,(adj ..).mpr ez⟩
  have bound (x : V) : (J x).card≤width m (tag x) := by
    have rowSize := ResidualSupports.row_card G e x
    change (row x).card=(J x).card at rowSize
    rw [←rowSize]
    apply row_bound m (row x) (tag x)
    · intro i im j jm
      exact Bool.eq_false_iff.mpr (fun ad => neighbor_independent G sat.prop x _ _
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) ((adj i j).mpr ad))
    · intro i; simpa [row,mark] using marks x i
  have deg (i : Fin 4) : (J (mark i)).card+room m i=8 := by
    have h := ResidualSupports.row_card G e (mark i)
    have eq := congrArg card (filter_congr (s:=univ) (fun j _ => adj (pin m i) j))
    change (row (mark i)).card=(J (mark i)).card at h
    change (row (mark i)).card=_ at eq
    rw [←h,eq]
    exact room_eq m i
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  have inF (i : Fin 4) : mark i∈F := (e (pin m i)).2
  let f (X : Finset V) := SquareCut.counts tag X
  have wt (X : Finset V) (i : Fin 4) : SquareCut.weights (f X) i=(mask G X (mark i)).card := by
    rw [SquareCut.weight_sum,SquareCut.sum_types]
    rw [show mask G X (mark i)=X.filter (fun x => G.Adj x (mark i)) by ext x; simp [mask,G.adj_comm,and_comm],card_filter]
    exact sum_congr rfl (fun x _ => if_congr (marks x i) rfl rfl)
  have vol (i : Fin 4) : SquareCut.weights (f U) i+SquareCut.weights (f D) i+d (mark i)=room m i := by
    rw [wt,wt]
    have h := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1 _ (inF i)
    change (mask G C (mark i)).card+((J (mark i)).card+d (mark i))=8 at h
    rw [←join,mask_add G _ U D sep] at h
    have target := deg i
    change (J (mark i)).card+room m i=8 at target
    omega
  have touch (s t : V) (st : G.Adj s t) (x : V) (sx : ¬G.Adj s x) (tx : ¬G.Adj t x) :
      0<(mask G ((G.neighborFinset s).erase t) x).card := by
    obtain ⟨w,sw,xw⟩ := ResidualSupports.common_neighbor G sat (show s≠x from fun eq => tx (eq ▸ st.symm)) sx
    exact card_pos.mpr ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,
      mem_erase.mpr ⟨fun eq => tx (eq ▸ xw.symm),(G.mem_neighborFinset _ _).mpr sw⟩⟩⟩
  have hit (i : Fin 4) : 0<SquareCut.weights (f U) i ∧ 0<SquareCut.weights (f D) i := by
    have n : ¬G.Adj u (mark i) ∧ ¬G.Adj v (mark i) := by simpa [F] using inF i
    rw [wt,wt]; exact ⟨touch u v uv _ n.1 n.2,touch v u uv.symm _ n.2 n.1⟩

  have fees (L R : Finset V) (row : ∀ x∈L,(R\G.neighborFinset x).card+1=(J x).card+d x) :
      fee m (f L) (f R)≤∑ x∈L,d x := by
    unfold fee
    rw [SquareCut.dot_eq,SquareCut.sum_types]
    apply sum_le_sum
    intro x xm
    have same : SquareCut.holes (f R) (tag x)=(R.filter (fun y => SquareCut.coll (tag x) (tag y))).card := by
      rw [SquareCut.holes_sum,SquareCut.sum_types,card_filter]
    have subset : R.filter (fun y => SquareCut.coll (tag x) (tag y))⊆R\G.neighborFinset x := by
      intro y ym
      obtain ⟨yr,shared⟩ := mem_filter.mp ym
      obtain ⟨i,xi,yi⟩ := of_decide_eq_true shared
      exact mem_sdiff.mpr ⟨yr,fun xy => neighbor_independent G sat.prop (mark i) x y ((G.mem_neighborFinset _ _).mpr ((marks x i).mp xi).symm) ((G.mem_neighborFinset _ _).mpr ((marks y i).mp yi).symm) ((G.mem_neighborFinset _ _).mp xy)⟩
    have small := card_le_card subset
    have h := row x xm
    have w := bound x
    rw [same]
    omega
  obtain ⟨ur,dr⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have fU := fees U D ur
  have fD := fees D U dr

  have apart : Disjoint C (SquareCut.image4 mark) := Finset.disjoint_left.mpr (by
    intro x xm hit
    have xf : x∈F := imageF hit
    exact (mem_compl.mp xf) (mem_sdiff.mp xm).1)
  have inK : Disjoint ({u,v}:Finset V) (C∪SquareCut.image4 mark) := by
    apply Finset.disjoint_left.mpr
    intro x xm both
    rcases mem_union.mp both with c|s
    · exact (mem_sdiff.mp c).2 xm
    · have off : x∈F := imageF s
      have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using off
      simp only [mem_insert,mem_singleton] at xm
      rcases xm with rfl|rfl
      · exact n.2 uv.symm
      · exact n.1 uv
  have total := FullCycle.nonroot_budget G order mass cap uv du dv _ inK
  change (∑ z∈C∪SquareCut.image4 mark,d z)≤2 at total
  rw [sum_union apart,←join,sum_union sep] at total
  have tally : (∑ z∈SquareCut.image4 mark,d z)=d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3) := by
    unfold SquareCut.image4
    rw [sum_image (fun _ _ _ _ e => inj e)]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]; rfl

  rw [tally] at total
  have wideSide (X : Finset V) (xm : X∈({U,D}:Finset (Finset V))) : wide m (f X)=true := by
    have big := (TwelveResidual.adjacent_sevens_wide_rows_86 G sat order mass cap uv du dv X xm).1
    change 31≤(G.induce (F:Set V)).edgeFinset.card+∑ z∈X,(J z).card at big
    rw [size] at big
    have larger := sum_le_sum (fun z (_ : z∈X) => bound z)
    apply decide_eq_true
    rw [SquareCut.dot_eq,SquareCut.sum_types]
    omega
  have v0 := vol 0
  have v1 := vol 1
  have v2 := vol 2
  have v3 := vol 3
  have h0 := hit 0
  have h1 := hit 1
  have h2 := hit 2
  have h3 := hit 3
  have roomBoundAll : ∀ t j : Fin 4,room t j≤6 := by decide
  have roomBound := roomBoundAll m
  have r0 := roomBound 0
  have r1 := roomBound 1
  have gen (X : Finset V) (sz : X.card=6) (pos : ∀ i,0<SquareCut.weights (f X) i) :=
    SquareCut.inRows (f X) (by simpa [f,sz] using SquareCut.sum_types tag X (fun _ => 1)) pos
  have left := gen U uc (fun i => (hit i).1)
  have right := gen D dc (fun i => (hit i).2)
  let i : Fin 5 := ⟨SquareCut.weights (f U) 0-1,by omega⟩
  let j : Fin 5 := ⟨SquareCut.weights (f U) 1-1,by omega⟩
  have ix : i.val+1=SquareCut.weights (f U) 0 := by dsimp [i]; omega
  have jx : j.val+1=SquareCut.weights (f U) 1 := by dsimp [j]; omega
  have all := scan m i j
  rw [ix,jx] at all
  have c := List.all_eq_true.mp all (SquareCut.weights (f U) 2-1) (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp c (SquareCut.weights (f U) 3-1) (List.mem_range.mpr (by omega))
  rw [show SquareCut.weights (f U) 2-1+1=SquareCut.weights (f U) 2 by omega,
    show SquareCut.weights (f U) 3-1+1=SquareCut.weights (f U) 3 by omega] at g
  have ok := List.all_eq_true.mp g _ left
  rw [wideSide U (by simp)] at ok
  have pass : passes m (f U)=true := ok
  let deficit : Fin 5 → ℕ := ![d (mark 0),d (mark 1),d (mark 2),d (mark 3),
    2-(d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3))]
  have dm : deficit∈deltas := by
    apply List.Nat.mem_antidiagonalTuple.mpr
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
    change d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3)+(2-_) = 2
    omega
  have onDelta := List.all_eq_true.mp pass _ dm
  have calcNeed (i : Fin 4) : room m i-SquareCut.weights (f U) i-d (mark i)=SquareCut.weights (f D) i := by
    have h := vol i; omega
  change (SquareCut.rows (room m 0-SquareCut.weights (f U) 0-d (mark 0)) (room m 1-SquareCut.weights (f U) 1-d (mark 1))
      (room m 2-SquareCut.weights (f U) 2-d (mark 2)) (room m 3-SquareCut.weights (f U) 3-d (mark 3))).all _=true at onDelta
  simp only [calcNeed] at onDelta
  have impossible := List.all_eq_true.mp onDelta (f D) right
  rw [wideSide D (by simp)] at impossible
  have high := of_decide_eq_true (show decide (2<fee m (f U) (f D)+fee m (f D) (f U)+d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3))=true from impossible)
  omega

#print axioms adjacent_sevens_no_four_fringe_models_86

private noncomputable def indexFirst {n : ℕ} [NeZero n] (S : Finset V) (card : S.card=n) (t : ↥S) : Fin n ≃ ↥S :=
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans card)).symm
  (Equiv.swap 0 (e.symm t)).trans e

omit [Fintype V] in
private theorem first_zero {n : ℕ} [NeZero n] (S : Finset V) (s : S.card=n) (t : ↥S) :
    indexFirst S s t 0=t := by simp [indexFirst]

private theorem number (F : Finset V) {z : V} (zf : z∈F) (P Q : Finset V)
    (join : P∪Q=F.erase z) (sep : Disjoint P Q) (pc : P.card=3) (qc : Q.card=4)
    (ip : Independent G P) (iq : Independent G Q)
    (A B : Finset V) (defA : A=G.neighborFinset z∩P) (defB : B=G.neighborFinset z∩Q)
    (rect : A ×ˢ B⊆(P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2)
    (ap : 0<A.card) (al : A.card<3) (bp : 0<B.card) (bl : B.card<4)
    (one : A.card=1 ∨ B.card=1)
    (extra : (((P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2) \ (A ×ˢ B)).card=1) :
    ∃ m : Fin 6,∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ model m i j=true := by
  classical
  let H := (P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2
  obtain ⟨⟨p,q⟩,single⟩ := card_eq_one.mp extra
  change H \ (A ×ˢ B)={(p,q)} at single
  have loc : (p,q)∈H \ (A ×ˢ B) := single.symm ▸ mem_singleton_self _
  have hm := mem_sdiff.mp loc
  obtain ⟨pair,gap⟩ := mem_filter.mp hm.1
  obtain ⟨pP,qQ⟩ := mem_product.mp pair
  have missing (x) (xm : x∈P) (y) (ym : y∈Q) : ¬G.Adj x y ↔ (x∈A ∧ y∈B) ∨ (x=p ∧ y=q) := by
    constructor
    · intro no
      by_cases m : (x,y)∈A ×ˢ B
      · exact Or.inl (mem_product.mp m)
      · have only : (x,y)∈H \ (A ×ˢ B) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨xm,ym⟩,no⟩,m⟩
        exact Or.inr (Prod.mk.inj (mem_singleton.mp (single ▸ only)))
    · rintro (m|⟨rfl,rfl⟩)
      · exact (mem_filter.mp (rect (show (x,y)∈A ×ˢ B from mem_product.mpr m))).2
      · exact gap
  let l := indexFirst P pc ⟨p,pP⟩
  let r := indexFirst Q qc ⟨q,qQ⟩
  have lp : (l 0).1=p := congrArg Subtype.val (first_zero P pc ⟨p,pP⟩)
  have rq : (r 0).1=q := congrArg Subtype.val (first_zero Q qc ⟨q,qQ⟩)
  have left0 (i : Fin 3) : (l i).1=p ↔ i=0 :=
    ⟨fun h => l.injective (Subtype.ext (h.trans lp.symm)),fun h => h ▸ lp⟩
  have right0 (i : Fin 4) : (r i).1=q ↔ i=0 :=
    ⟨fun h => r.injective (Subtype.ext (h.trans rq.symm)),fun h => h ▸ rq⟩
  let v : Fin 8 → V := ![(l 0).1,(l 1).1,(l 2).1,(r 0).1,(r 1).1,(r 2).1,(r 3).1,z]
  have vl (i) : v (li i)=(l i).1 := by fin_cases i <;> rfl
  have vr (i) : v (ri i)=(r i).1 := by fin_cases i <;> rfl
  have vz : v 7=z := rfl
  have subP : P⊆F.erase z := join ▸ subset_union_left
  have subQ : Q⊆F.erase z := join ▸ subset_union_right
  have vf (i) : v i∈F := by
    rcases labels i with ⟨t,rfl⟩|⟨t,rfl⟩|rfl
    · exact vl t ▸ (mem_erase.mp (subP (l t).2)).2
    · exact vr t ▸ (mem_erase.mp (subQ (r t).2)).2
    · exact zf
  let f (i) : ↥F := ⟨v i,vf i⟩
  have sur : Function.Surjective f := by
    intro x
    by_cases eq : x.1=z
    · exact ⟨7,Subtype.ext (vz.trans eq.symm)⟩
    have both := mem_union.mp (join.symm ▸ (mem_erase.mpr ⟨eq,x.2⟩ : x.1∈F.erase z))
    rcases both with m|m
    · obtain ⟨i,h⟩ := l.surjective ⟨x.1,m⟩
      exact ⟨li i,Subtype.ext ((vl i).trans (congrArg Subtype.val h))⟩
    · obtain ⟨i,h⟩ := r.surjective ⟨x.1,m⟩
      exact ⟨ri i,Subtype.ext ((vr i).trans (congrArg Subtype.val h))⟩
  have fc := congrArg card join
  rw [card_union_of_disjoint sep,pc,qc,card_erase_of_mem zf] at fc
  have same : Fintype.card (Fin 8)=Fintype.card ↥F := by rw [Fintype.card_fin,Fintype.card_coe]; omega
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,same⟩)
  let flags (i : Fin 8) := decide (G.Adj z (v i))
  have onL (i) : flags (li i)=true ↔ (l i).1∈A := by simp [flags,vl,defA,(l i).2]
  have onR (i) : flags (ri i)=true ↔ (r i).1∈B := by simp [flags,vr,defB,(r i).2]
  have at7 : flags 7=false := by simp [flags,vz]
  have cardS {n : ℕ} (S T : Finset V) (sub : T⊆S) (perm : Fin n ≃ ↥S)
      (t : Fin n → Bool) (spec : ∀ i,t i=true ↔ (perm i).1∈T) :
      (univ.filter (fun i => t i)).card=T.card := by
    let X := univ.filter (fun i => t i)
    have eq : X.image (fun i => (perm i).1)=T := by
      ext x
      constructor
      · rintro m
        obtain ⟨i,im,rfl⟩ := mem_image.mp m; exact (spec i).mp (mem_filter.mp im).2
      · intro m
        obtain ⟨i,h⟩ := perm.surjective ⟨x,sub m⟩
        have hv : (perm i).1=x := congrArg Subtype.val h
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(spec i).mpr (hv.symm ▸ m)⟩,hv⟩
    rw [←eq,card_image_of_injective _ (fun i j h => perm.injective (Subtype.ext h))]
  have lcard := cardS P A (defA ▸ inter_subset_right) l _ onL
  have rcard := cardS Q B (defB ▸ inter_subset_right) r _ onR
  have out : ¬(flags 0=true ∧ flags 3=true) := by
    rintro ⟨a,b⟩
    exact hm.2 (mem_product.mpr ⟨lp ▸ (onL 0).mp a,rq ▸ (onR 0).mp b⟩)
  have validF : valid flags=true := by
    apply decide_eq_true
    change flags 7=false ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [lcard,rcard]
    exact ⟨at7,out,ap,al,bp,bl,one⟩
  obtain ⟨ll,rr,comm,zz,lr⟩ := formulas flags at7
  have across (i j) : G.Adj (v (li i)) (v (ri j)) ↔ raw flags (li i) (ri j)=true := by
    rw [lr,vl,vr,onL,onR,←left0,←right0]
    have h := missing _ (l i).2 _ (r j).2
    tauto
  have adj (i j) : G.Adj (v i) (v j) ↔ raw flags i j=true := by
    rcases labels i with ⟨t,rfl⟩|⟨t,rfl⟩|rfl <;> rcases labels j with ⟨s,rfl⟩|⟨s,rfl⟩|rfl
    · rw [ll,vl,vl]; simp [ip _ (l t).2 _ (l s).2]
    · exact across ..
    · rw [comm,zz,vz,G.adj_comm]; exact decide_eq_true_iff.symm
    · rw [comm,G.adj_comm]; exact across ..
    · rw [rr,vr,vr]; simp [iq _ (r t).2 _ (r s).2]
    · rw [comm,zz,vz,G.adj_comm]; exact decide_eq_true_iff.symm
    all_goals rw [zz,vz]; exact decide_eq_true_iff.symm
  let w := witness (code flags)
  obtain ⟨inj,check⟩ := atlas flags validF
  let perm := Equiv.ofBijective w.2 ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨w.1,perm.trans e,fun i j => ?_⟩
  change G.Adj (v (w.2 i)) (v (w.2 j)) ↔ model w.1 i j=true
  rw [check]; exact adj ..

/-- At twelve residual edges, at most seventeen edge deletions make
the full graph bipartite, for every choice of the residual shape. -/
theorem adjacent_sevens_twelve_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size
  by_contra bad
  obtain ⟨z,zf,P,Q,join,sep,pc,qc,ip,iq,rect,ap,al,bp,bl,one,extra⟩ :=
    SquareCut.adjacent_sevens_twelve_remaining_fringe_86 G sat order mass cap uv du dv bad size
  obtain ⟨m,e,edges⟩ := number G F zf P Q join sep pc qc ip iq _ _ rfl rfl rect ap al bp bl one extra
  by_cases small : m.val<4
  · have h := adjacent_sevens_no_four_fringe_models_86 G sat order mass cap uv du dv size ⟨m.val,small⟩
    exact h ⟨e,edges⟩
  let col (x : V) := if xm : x∈F then color m (e.symm ⟨x,xm⟩) else false
  let X := F.filter (fun x => col x=true)
  let Y := F\X
  have proper (x) (xm : x∈F) (y) (ym : y∈F) (xy : G.Adj x y) : col x≠col y := by
    have c := bip m (by omega) (e.symm ⟨x,xm⟩) (e.symm ⟨y,ym⟩)
    have hit := edges (e.symm ⟨x,xm⟩) (e.symm ⟨y,ym⟩)
    simp only [Equiv.apply_symm_apply] at hit
    simpa [col,xm,ym] using c (hit.mp xy)
  have ix : Independent G X := fun x xm y ym xy => proper x (mem_filter.mp xm).1 y (mem_filter.mp ym).1 xy
    ((mem_filter.mp xm).2.trans (mem_filter.mp ym).2.symm)
  have off (x) (m : x∈Y) : col x=false := Bool.eq_false_iff.mpr fun h => (mem_sdiff.mp m).2
      (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  have iy : Independent G Y := fun x xm y ym xy => proper x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1 xy
    ((off x xm).trans (off y ym).symm)
  exact bad (SquareCut.adjacent_sevens_twelve_bipartite_cut_86 G sat order mass cap uv du dv size X Y
    (union_sdiff_of_subset (filter_subset ..)) disjoint_sdiff ix iy)

#print axioms adjacent_sevens_twelve_cut_86
end TwelveFinish
end Erdos23AdjacentNine
