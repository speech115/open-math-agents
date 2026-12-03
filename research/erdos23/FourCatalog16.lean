import LowPairs16

/-! Finite obstruction on four repeated classes of sizes 3, 3, 2 and 2.
A side is the family of distinct traces of active vertices with one fixed
low pair. Two opposite sides form a block. Up to three blocks can occur. -/
open Finset
namespace Erdos23AdjacentNine.FourCatalog16
abbrev Label := Fin 4
abbrev Trace := Finset Label
abbrev Side := Finset Trace
abbrev Block := Side × Side
def triples : Trace := {0,1}
def size (j : Label) := if j∈triples then 3 else 2
def weight (t : Trace) := 2*t.card+(t∩triples).card
def demand (t : Trace) := 6-weight t
def possibleEdges : Side := univ.powersetCard 2
def allOn {α : Type*} (s : Finset α) (p : α → Bool) : Bool :=
  @decide (∀ x∈s,p x=true) (Finset.decidableDforallFinset)

def allowed (C : Side) (t : Trace) : Bool := allOn C (fun e => decide (¬e⊆t))
def triangleFree (C : Side) : Bool :=
  allOn (univ.powersetCard 3 : Finset Trace) (fun t => decide (¬t.powersetCard 2⊆C))
def edgeMass (C : Side) := ∑ edge∈C, ∏ j∈edge,size j
def active (C : Side) : Side := univ.filter fun t => allowed C t && decide (weight t<6)
def oppositeCount (X : Side) (t : Trace) := (X.filter fun u => Disjoint t u).card
def sideEdges (X : Side) := ∑ t∈X,demand t
def exactDegrees (X Y : Side) : Bool :=
  allOn X fun t => demand t == oppositeCount Y t
def partners (X P : Side) := P.filter fun t => demand t≤oppositeCount X t
def blocks (C : Side) : Finset Block := Id.run do
  let P := active C
  let r := edgeMass C
  let first := P.powerset.filter fun X => 0<X.card ∧ X.card≤4 ∧ sideEdges X+11≤r
  let real := first.biUnion fun X =>
    (((partners X P).powerset.filter fun Y => X.card≤Y.card ∧ X.card+Y.card≤8 ∧
      exactDegrees X Y ∧ exactDegrees Y X).image fun Y => (X,Y))
  return insert (∅,∅) real

/-- Each label counts its neighbours in the repeated classes and the eight
singletons. Subtracting this from eight gives its number of low neighbours. -/
def classLoad (C : Side) (sides : List Side) (isolated : ℕ) (j : Label) : ℕ :=
  (if j∈triples then isolated else 0) +
  (sides.map fun X => (X.filter fun t => j∈t).card).sum +
  ∑ i : Label,if ({i,j} : Trace)∈C then size i else 0

def feasible (C : Side) (a b c : Block) : Bool := Id.run do
  let sides := [a.1,a.2,b.1,b.2,c.1,c.2]
  let k := (sides.map Finset.card).sum
  let s := sideEdges a.1+sideEdges b.1+sideEdges c.1
  let r := edgeMass C
  if k>8 || (k<8 && !allowed C triples) || r<s+11 || r>s+15 then return false
  let e := r-(s+11)
  let isolated := 8-k
  let load := classLoad C sides isolated
  if !allOn (univ : Finset Label) (fun j => decide (load j≤8 ∧ 8≤load j+4)) then return false
  return allOn (univ : Side) fun t =>
    let copies := (if t=triples then isolated else 0)+(sides.filter fun X => t∈X).length
    decide (copies+e≤6) && (!decide (e>0 ∧ demand t>0 ∧ copies>2) || allOn t (fun j => decide (8≤load j)))

def checked (C : Side) : Bool := Id.run do
  if !triangleFree C || decide (edgeMass C≤11) then return true
  let options := blocks C
  return allOn options fun a => allOn options fun b => allOn options fun c => !feasible C a b c


private theorem allOn_iff {α : Type*} {s : Finset α} {p : α → Bool} :
    allOn s p=true ↔ ∀ x∈s,p x=true := by unfold allOn; exact decide_eq_true_iff

/-- Orient a nonempty pair of opposite sides by putting the smaller one
first. The table also contains the empty block for an unused partition. -/
def admissible (C : Side) (b : Block) : Prop :=
  b=(∅,∅) ∨ (b.1⊆active C ∧ b.2⊆active C ∧ b.1.Nonempty ∧
    b.1.card≤b.2.card ∧ b.1.card+b.2.card≤8 ∧ 11+sideEdges b.1≤edgeMass C ∧
    exactDegrees b.1 b.2=true ∧ exactDegrees b.2 b.1=true)

private theorem mem_blocks (C : Side) (b : Block) (hb : admissible C b) : b∈blocks C := by
  rcases b with ⟨X,Y⟩
  change (X,Y)∈insert _ _
  rcases hb with eq | ⟨xp,yp,xpos,xy,bound,edges,dx,dy⟩
  · exact mem_insert.mpr (.inl eq)
  change X.card≤Y.card at xy
  change X.card+Y.card≤8 at bound
  change 11+sideEdges X≤edgeMass C at edges
  apply mem_insert_of_mem
  apply mem_biUnion.mpr
  refine ⟨X,mem_filter.mpr ⟨mem_powerset.mpr xp,card_pos.mpr xpos,by omega,by omega⟩,?_⟩
  apply mem_image.mpr
  refine ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr ?_,xy,bound,dx,dy⟩,rfl⟩
  intro t tm
  have h := allOn_iff.mp dy t tm
  exact mem_filter.mpr ⟨yp tm,(beq_iff_eq.mp h).le⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
private def graphs : List Side := [
  ∅,
  {{0,1}},
  {{0,2}},
  {{0,1},{0,2}},
  {{0,3}},
  {{0,1},{0,3}},
  {{0,2},{0,3}},
  {{0,1},{0,2},{0,3}},
  {{1,2}},
  {{0,1},{1,2}},
  {{0,2},{1,2}},
  {{0,1},{0,2},{1,2}},
  {{0,3},{1,2}},
  {{0,1},{0,3},{1,2}},
  {{0,2},{0,3},{1,2}},
  {{0,1},{0,2},{0,3},{1,2}},
  {{1,3}},
  {{0,1},{1,3}},
  {{0,2},{1,3}},
  {{0,1},{0,2},{1,3}},
  {{0,3},{1,3}},
  {{0,1},{0,3},{1,3}},
  {{0,2},{0,3},{1,3}},
  {{0,1},{0,2},{0,3},{1,3}},
  {{1,2},{1,3}},
  {{0,1},{1,2},{1,3}},
  {{0,2},{1,2},{1,3}},
  {{0,1},{0,2},{1,2},{1,3}},
  {{0,3},{1,2},{1,3}},
  {{0,1},{0,3},{1,2},{1,3}},
  {{0,2},{0,3},{1,2},{1,3}},
  {{0,1},{0,2},{0,3},{1,2},{1,3}},
  {{2,3}},
  {{0,1},{2,3}},
  {{0,2},{2,3}},
  {{0,1},{0,2},{2,3}},
  {{0,3},{2,3}},
  {{0,1},{0,3},{2,3}},
  {{0,2},{0,3},{2,3}},
  {{0,1},{0,2},{0,3},{2,3}},
  {{1,2},{2,3}},
  {{0,1},{1,2},{2,3}},
  {{0,2},{1,2},{2,3}},
  {{0,1},{0,2},{1,2},{2,3}},
  {{0,3},{1,2},{2,3}},
  {{0,1},{0,3},{1,2},{2,3}},
  {{0,2},{0,3},{1,2},{2,3}},
  {{0,1},{0,2},{0,3},{1,2},{2,3}},
  {{1,3},{2,3}},
  {{0,1},{1,3},{2,3}},
  {{0,2},{1,3},{2,3}},
  {{0,1},{0,2},{1,3},{2,3}},
  {{0,3},{1,3},{2,3}},
  {{0,1},{0,3},{1,3},{2,3}},
  {{0,2},{0,3},{1,3},{2,3}},
  {{0,1},{0,2},{0,3},{1,3},{2,3}},
  {{1,2},{1,3},{2,3}},
  {{0,1},{1,2},{1,3},{2,3}},
  {{0,2},{1,2},{1,3},{2,3}},
  {{0,1},{0,2},{1,2},{1,3},{2,3}},
  {{0,3},{1,2},{1,3},{2,3}},
  {{0,1},{0,3},{1,2},{1,3},{2,3}},
  {{0,2},{0,3},{1,2},{1,3},{2,3}},
  {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}]

private theorem graph_cover : graphs.toFinset=possibleEdges.powerset := by decide +kernel

private theorem table : graphs.all checked=true := by
  unfold graphs
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- No three admissible blocks on the four class labels meet the degree,
edge balance and row multiplicity conditions simultaneously. -/
theorem no_four_label_configuration (C : Side) (edges : C⊆possibleEdges)
    (tri : triangleFree C=true) (mass : 11<edgeMass C) (a b c : Block)
    (ha : admissible C a) (hb : admissible C b) (hc : admissible C c) : feasible C a b c=false := by
  have cg : C∈graphs := List.mem_toFinset.mp (graph_cover ▸ mem_powerset.mpr edges)
  have h := List.all_eq_true.mp table C cg
  have small : ¬edgeMass C≤11 := by omega
  simp only [checked,tri,Bool.not_true,small,decide_false,Bool.or_self,Bool.false_eq_true,if_false,Id.run] at h
  have ha' := allOn_iff.mp h a (mem_blocks C a ha)
  have hb' := allOn_iff.mp ha' b (mem_blocks C b hb)
  simpa using allOn_iff.mp hb' c (mem_blocks C c hc)

#print axioms no_four_label_configuration
end Erdos23AdjacentNine.FourCatalog16
