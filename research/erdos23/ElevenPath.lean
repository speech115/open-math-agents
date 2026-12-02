import TwelveFinish
/-! Excluding the eleven-edge pentagon blow-up with one missing edge between its two adjacent double classes. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenPath

open private SquareCut.Count SquareCut.bits SquareCut.weights SquareCut.holes SquareCut.rows SquareCut.inRows
  SquareCut.dot SquareCut.dot_eq SquareCut.weight_sum SquareCut.holes_sum SquareCut.coll SquareCut.counts
  SquareCut.sum_types SquareCut.classify SquareCut.image4 SquareCut.PathEdges from SquareCut
open private mask mask_add neighbor_independent residual_edge_frame Independent from AdjacentNine
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor ResidualSupports.row_card from Support13

open private TwelveFinish.template from TwelveFinish

/-- Five independent classes on a cycle, of sizes 1,2,2,1,2 in cyclic order,
with one edge removed between the adjacent size-two classes. -/
def fringe : Fin 8 → Fin 8 → Bool := TwelveFinish.template 2 2 0 5
private def pin : Fin 4 → Fin 8 := ![0,1,5,7]
private def room : Fin 4 → ℕ := ![6,5,6,4]
private def width : SquareCut.Count := ![3,3,3,4,4,4,2,3]
private abbrev Row := Finset (Fin 8)
private theorem markerEdges : fringe (pin 0) (pin 3)=true ∧
    fringe (pin 1) (pin 2)=true ∧ fringe (pin 1) (pin 3)=true := by decide
private theorem pinInj : Function.Injective pin := by decide
private theorem room_eq : ∀ i,(univ.filter (fun j => fringe (pin i) j)).card+room i=8 := by decide
private theorem row_bound : ∀ (S : Row) (k : Fin 8),
    (∀ i∈S,∀ j∈S,fringe i j=false) →
    (∀ i,SquareCut.bits k i=true ↔ pin i∈S) → S.card≤width k := by
  intro S k
  fin_cases k <;> revert S <;> decide +kernel
private def fee (a b : SquareCut.Count) := SquareCut.dot a (fun i => SquareCut.holes b i+1-width i)
private def wide (a : SquareCut.Count) := decide (20≤SquareCut.dot a width)
private def deltas := List.Nat.antidiagonalTuple 5 2
private def passes (a : SquareCut.Count) := deltas.all fun d =>
  let need (i : Fin 4) := room i-SquareCut.weights a i-d ⟨i.val,by omega⟩
  (SquareCut.rows (need 0) (need 1) (need 2) (need 3)).all fun b =>
    !wide b || decide (2<fee a b+fee b a+d 0+d 1+d 2+d 3)
private def audit (x y : ℕ) := (List.range (room 2-1)).all fun z =>
  (List.range (room 3-1)).all fun w => (SquareCut.rows x y (z+1) (w+1)).all fun a =>
    !wide a || passes a
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan : ∀ i j : Fin 5,audit (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

open scoped Classical
open SquareCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The exceptional eleven-edge residual cannot attach to a pair of adjacent
degree-seven roots under the global degree and edge budgets. -/
theorem adjacent_sevens_no_eleven_fringe_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ fringe i j=true := by
  classical
  intro F size ⟨e,adj⟩
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let d (x : V) := 8-G.degree x
  let J := mask G F
  let row (x : V) := univ.filter (fun i => G.Adj x (e i).1)
  let mark (i : Fin 4) := (e (pin i)).1
  have inj : Function.Injective mark := fun _ _ h => pinInj (e.injective (Subtype.ext h))
  have imageF : SquareCut.image4 mark⊆F := by
    intro x xm
    obtain ⟨i,_,rfl⟩ := mem_image.mp xm
    exact (e (pin i)).2
  obtain ⟨ex,ey,ez⟩ := markerEdges
  obtain ⟨tag,marks,_⟩ := SquareCut.classify G sat.prop mark inj ⟨(adj ..).mpr ex,(adj ..).mpr ey,(adj ..).mpr ez⟩
  have bound (x : V) : (J x).card≤width (tag x) := by
    have rowSize := ResidualSupports.row_card G e x
    change (row x).card=(J x).card at rowSize
    rw [←rowSize]
    apply row_bound (row x) (tag x)
    · intro i im j jm
      exact Bool.eq_false_iff.mpr (fun ad => neighbor_independent G sat.prop x _ _
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) ((adj i j).mpr ad))
    · intro i; simpa [row,mark] using marks x i
  have deg (i : Fin 4) : (J (mark i)).card+room i=8 := by
    have h := ResidualSupports.row_card G e (mark i)
    have eq := congrArg card (filter_congr (s:=univ) (fun j _ => adj (pin i) j))
    change (row (mark i)).card=(J (mark i)).card at h
    change (row (mark i)).card=_ at eq
    rw [←h,eq]
    exact room_eq i
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  have inF (i : Fin 4) : mark i∈F := (e (pin i)).2
  let f (X : Finset V) := SquareCut.counts tag X
  have wt (X : Finset V) (i : Fin 4) : SquareCut.weights (f X) i=(mask G X (mark i)).card := by
    rw [SquareCut.weight_sum,SquareCut.sum_types]
    rw [show mask G X (mark i)=X.filter (fun x => G.Adj x (mark i)) by ext x; simp [mask,G.adj_comm,and_comm],card_filter]
    exact sum_congr rfl (fun x _ => if_congr (marks x i) rfl rfl)
  have vol (i : Fin 4) : SquareCut.weights (f U) i+SquareCut.weights (f D) i+d (mark i)=room i := by
    rw [wt,wt]
    have h := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1 _ (inF i)
    change (mask G C (mark i)).card+((J (mark i)).card+d (mark i))=8 at h
    rw [←join,mask_add G _ U D sep] at h
    have target := deg i
    change (J (mark i)).card+room i=8 at target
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
      fee (f L) (f R)≤∑ x∈L,d x := by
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
  have wideSide (X : Finset V) (xm : X∈({U,D}:Finset (Finset V))) : wide (f X)=true := by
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
  have roomBound : ∀ j : Fin 4,room j≤6 := by decide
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
  have all := scan i j
  rw [ix,jx] at all
  have c := List.all_eq_true.mp all (SquareCut.weights (f U) 2-1) (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp c (SquareCut.weights (f U) 3-1) (List.mem_range.mpr (by omega))
  rw [show SquareCut.weights (f U) 2-1+1=SquareCut.weights (f U) 2 by omega,
    show SquareCut.weights (f U) 3-1+1=SquareCut.weights (f U) 3 by omega] at g
  have ok := List.all_eq_true.mp g _ left
  rw [wideSide U (by simp)] at ok
  have pass : passes (f U)=true := ok
  let deficit : Fin 5 → ℕ := ![d (mark 0),d (mark 1),d (mark 2),d (mark 3),
    2-(d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3))]
  have dm : deficit∈deltas := by
    apply List.Nat.mem_antidiagonalTuple.mpr
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
    change d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3)+(2-_) = 2
    omega
  have onDelta := List.all_eq_true.mp pass _ dm
  have calcNeed (i : Fin 4) : room i-SquareCut.weights (f U) i-d (mark i)=SquareCut.weights (f D) i := by
    have h := vol i; omega
  change (SquareCut.rows (room 0-SquareCut.weights (f U) 0-d (mark 0)) (room 1-SquareCut.weights (f U) 1-d (mark 1))
      (room 2-SquareCut.weights (f U) 2-d (mark 2)) (room 3-SquareCut.weights (f U) 3-d (mark 3))).all _=true at onDelta
  simp only [calcNeed] at onDelta
  have impossible := List.all_eq_true.mp onDelta (f D) right
  rw [wideSide D (by simp)] at impossible
  have high := of_decide_eq_true (show decide (2<fee (f U) (f D)+fee (f D) (f U)+d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3))=true from impossible)
  omega

#print axioms adjacent_sevens_no_eleven_fringe_86

end ElevenPath
end Erdos23AdjacentNine
