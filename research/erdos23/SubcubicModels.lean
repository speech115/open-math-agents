import ElevenPartition
/-! The eleven-edge residual of maximum degree three is bipartite. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenCubic

open private SquareCut.Count SquareCut.bits SquareCut.weights SquareCut.holes SquareCut.rows SquareCut.inRows
  SquareCut.dot SquareCut.dot_eq SquareCut.weight_sum SquareCut.holes_sum SquareCut.coll SquareCut.counts
  SquareCut.sum_types SquareCut.classify SquareCut.image4 SquareCut.PathEdges from SquareCut
open private mask mask_add neighbor_independent residual_edge_frame Independent from AdjacentNine
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor ResidualSupports.row_card from Support13

private def graph (core : Bool) (r : Fin 4 → ℕ) (i j : Fin 8) : Bool :=
  let cross (i j : Fin 8) := if h : i.val<4 then decide (4≤j.val) && (r ⟨i.val,h⟩).testBit (j.val-4) else false
  (core && decide ((i=4 ∧ j=5) ∨ (i=5 ∧ j=4))) || cross i j || cross j i

/-- Five numbered candidates for an eleven-edge residual of maximum degree three.
The last two have independent sides of four vertices. -/
def model (m : Fin 5) := graph (decide (m.val<3)) (![![1,13,14,14],![5,9,14,14],![5,10,13,14],![3,7,13,14],![3,13,13,14]] m)
private def pin : Fin 5 → Fin 4 → Fin 8 := ![![0,1,6,4],![0,5,2,4],![0,5,1,4],![2,0,5,4],![3,0,4,5]]
private def room : Fin 5 → Fin 4 → ℕ := ![![7,5,5,5],![6,5,5,5],![6,5,6,5],![5,6,5,5],![5,6,5,6]]
private def width : Fin 5 → SquareCut.Count := ![![2,3,3,4,3,4,3,3],![2,3,3,3,3,4,3,3],![2,3,3,3,3,4,3,3],![2,3,3,4,3,2,3,4],![2,3,3,4,3,2,3,4]]
private abbrev Row := Finset (Fin 8)
private theorem markerEdges : ∀ m,model m (pin m 0) (pin m 3)=true ∧
    model m (pin m 1) (pin m 2)=true ∧ model m (pin m 1) (pin m 3)=true := by decide
private theorem pinInj : ∀ m,Function.Injective (pin m) := by decide
private theorem room_eq : ∀ m i,(univ.filter (fun j => model m (pin m i) j)).card+room m i=8 := by decide
set_option maxHeartbeats 2500000 in
private theorem row_bound : ∀ (m : Fin 5) (S : Row) (k : Fin 8),
    (∀ i∈S,∀ j∈S,model m i j=false) →
    (∀ i,SquareCut.bits k i=true ↔ pin m i∈S) → S.card≤width m k := by
  intro m S k
  fin_cases m <;> fin_cases k <;> revert S <;> decide +kernel
private def fee (m : Fin 5) (a b : SquareCut.Count) := SquareCut.dot a (fun i => SquareCut.holes b i+1-width m i)
private def wide (m : Fin 5) (a : SquareCut.Count) := decide (20≤SquareCut.dot a (width m))
private def deltas := List.Nat.antidiagonalTuple 5 2
private def passes (m : Fin 5) (a : SquareCut.Count) := deltas.all fun d =>
  let need (i : Fin 4) := room m i-SquareCut.weights a i-d ⟨i.val,by omega⟩
  (SquareCut.rows (need 0) (need 1) (need 2) (need 3)).all fun b =>
    !wide m b || decide ((3≤m.val → 0<a 5+b 5) → 2<fee m a b+fee m b a+d 0+d 1+d 2+d 3)
private def audit (m : Fin 5) (x y : ℕ) := (List.range (room m 2-1)).all fun z =>
  (List.range (room m 3-1)).all fun w => (SquareCut.rows x y (z+1) (w+1)).all fun a =>
    !wide m a || passes m a
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan0 : ∀ i j : Fin 6,audit 0 (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan1 : ∀ i j : Fin 6,audit 1 (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan2 : ∀ i j : Fin 6,audit 2 (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan3 : ∀ i j : Fin 6,audit 3 (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan4 : ∀ i j : Fin 6,audit 4 (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private theorem scan : ∀ m : Fin 5,∀ i j : Fin 6,audit m (i.val+1) (j.val+1)=true := by
  intro m
  fin_cases m
  · exact scan0
  · exact scan1
  · exact scan2
  · exact scan3
  · exact scan4

-- The extra missing pair is numbered (0,3). The seven flags record the
-- neighbors of vertex 7. Local permutations below are isomorphism witnesses.
open scoped Classical
open SquareCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- None of these candidates satisfies the degree, saturation and attachment bounds. -/
theorem adjacent_sevens_no_subcubic_models_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ m : Fin 5,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ model m i j=true := by
  classical
  intro F size m ⟨e,adj⟩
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
  have roomBoundAll : ∀ (t : Fin 5) (j : Fin 4),room t j≤7 := by decide
  have roomBound := roomBoundAll m
  have r0 := roomBound 0
  have r1 := roomBound 1
  have gen (X : Finset V) (sz : X.card=6) (pos : ∀ i,0<SquareCut.weights (f X) i) :=
    SquareCut.inRows (f X) (by simpa [f,sz] using SquareCut.sum_types tag X (fun _ => 1)) pos
  have left := gen U uc (fun i => (hit i).1)
  have right := gen D dc (fun i => (hit i).2)
  let i : Fin 6 := ⟨SquareCut.weights (f U) 0-1,by omega⟩
  let j : Fin 6 := ⟨SquareCut.weights (f U) 1-1,by omega⟩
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
  have occupied : 3≤m.val → 0<f U 5+f D 5 := by
    intro last
    have props : ∀ k : Fin 5,3≤k.val → model k (pin k 0) (pin k 2)=false ∧
        ∀ j,¬(model k (pin k 0) j=true ∧ model k (pin k 2) j=true) := by decide
    obtain ⟨gap,absent⟩ := props m last
    have off : ¬G.Adj (mark 0) (mark 2) := fun h => Bool.noConfusion (gap.symm.trans ((adj ..).mp h))
    obtain ⟨z,az,bz⟩ := ResidualSupports.common_neighbor G sat (fun h => (by decide : (0:Fin 4)≠2) (inj h)) off
    have zf : z∉F := by
      intro hm
      obtain ⟨j,h⟩ := e.surjective ⟨z,hm⟩
      have hz := congrArg Subtype.val h
      exact absent j ⟨(adj ..).mp (hz.symm ▸ az),(adj ..).mp (hz.symm ▸ bz)⟩
    have root : z∉({u,v}:Finset V) := by
      have no : ¬G.Adj u (mark 0) ∧ ¬G.Adj v (mark 0) := by simpa [F] using inF 0
      simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
      · exact no.1 az.symm
      · exact no.2 az.symm
    have inside : z∈C := mem_sdiff.mpr ⟨of_not_not (fun h => zf (mem_compl.mpr h)),root⟩
    have which : ∀ t : Fin 8,SquareCut.bits t 0=true → SquareCut.bits t 2=true → t=5 := by decide
    have typ := which (tag z) ((marks z 0).mpr az.symm) ((marks z 2).mpr bz.symm)
    have yes (X : Finset V) (hm : z∈X) : 0<f X 5 := card_pos.mpr ⟨z,mem_filter.mpr ⟨hm,typ⟩⟩
    rcases mem_union.mp (join.symm ▸ inside) with hm|hm
    · have pos := yes U hm; omega
    · have pos := yes D hm; omega
  have high := of_decide_eq_true (show decide ((3≤m.val → 0<f U 5+f D 5) → 2<fee m (f U) (f D)+fee m (f D) (f U)+d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3))=true from impossible)
  have payment := high occupied
  omega

#print axioms adjacent_sevens_no_subcubic_models_86

end ElevenCubic
end Erdos23AdjacentNine
