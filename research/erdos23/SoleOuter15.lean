import OuterFive15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SoleOuter15
open TripleWing15 TwinRegion85 OuterRows15
open RepeatedLayout15 (repeated)
open private N from Deficit85
open private mask mask_add mask_disjoint equal_of_neighbor_subset from AdjacentNine
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
include K

/-- A sole residual neighbour of the five must have degree seven.
A degree-eight neighbour would have a second residual neighbour whose
open neighbourhood contains that of the five. Maximality excludes this. -/
theorem sole_seven {x : V} (single : mask G (outer G a b) p={x}) : G.degree x=7 := by
  classical
  let D := outer G a b
  let W := wings G a b
  let row := mask G W
  let tail := mask G D
  have swap : outer G b a=D := by simp only [D,outer,union_comm (N G b) (N G a)]
  have part (v) (vd : v∈D) : G.degree v=(row v).card+(tail v).card := by
    have h := (left G K).outerDegree v vd
    rw [←mask_add G v _ _ (separated G K)] at h
    exact h
  have rowEq (v) (vd : v∈D) : N G v=row v∪tail v := by
    have sep : Disjoint (row v) (tail v) := (wings_disjoint (a:=a) (b:=b) G).mono inter_subset_right inter_subset_right
    symm
    apply eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left)
    change (G.neighborFinset v).card ≤ (row v∪tail v).card
    rw [card_union_of_disjoint sep,G.card_neighborFinset_eq_degree,part v vd]
  have minWing (v) (vd : v∈D) : 2*G.degree v≤10+(row v).card := by
    have l := (left G K).overlap v vd
    have r := (right G K).overlap v (swap.symm ▸ vd)
    change _≤10+(mask G (wing G a b∪wing G b a) v).card
    rw [mask_add G v _ _ (separated G K)]
    omega
  have one : tail p={x} := single
  have xm : x∈tail p := one.symm ▸ mem_singleton_self x
  have xd : x∈D := (mem_inter.mp xm).2
  have px := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
  have c1 := (congrArg card one).trans (card_singleton x)
  have dp := K.dp
  have pc := part p (remote G K)
  have four : (row p).card=4 := by omega
  apply (degrees G K px.ne.symm).resolve_right
  intro full
  let M := W\row x
  have mc : M.card=10-(row x).card := by rw [show M=W\row x from rfl,card_sdiff_of_subset (show row x⊆W from inter_subset_right),ten G K]
  have contained {v} (vx : G.Adj v x) : row v⊆M := fun i m =>
    mem_sdiff.mpr ⟨(mem_inter.mp m).2,Finset.disjoint_left.mp (mask_disjoint G K.sat.prop W vx) m⟩
  have pwm := contained px
  have bound := card_le_card pwm
  have lower := minWing x xd
  have sizeX := part x xd
  have two : (tail x).card=2 := by omega
  have m4 : M.card=4 := by omega
  have eqP := eq_of_subset_of_card_le pwm (m4.trans four.symm).le
  have notOne : ¬tail x⊆{p} := fun sub => by have h := (card_le_card sub).trans_eq (card_singleton p); omega
  obtain ⟨t,tm,other⟩ := not_subset.mp notOne
  have tp : t≠p := fun e => other (mem_singleton.mpr e)
  obtain ⟨tx,td⟩ := mem_inter.mp tm
  have xt := (G.mem_neighborFinset _ _).mp tx
  have high : 7≤G.degree t := by rcases degrees G K tp with d|d <;> omega
  have tw := contained xt.symm
  have lowerT := minWing t td
  have eqT := eq_of_subset_of_card_le tw (by omega)
  have sub : N G p⊆N G t := by
    rw [rowEq p (remote G K),one,eqP,←eqT]
    exact union_subset inter_subset_left (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr xt.symm))
  have eq := equal_of_neighbor_subset G K.sat sub
  have same := congrArg card eq
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at same
  omega

omit K in
theorem residual_frontier_85 (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (five : ((repeated G).image (N G)).card=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ a b,(twins G a).card=3 ∧ (twins G b).card=3 ∧ G.Adj a b ∧ p∈outer G a b ∧
      ((∃ s,G.degree s=7 ∧ mask G (outer G a b) p={s}) ∨
        (mask G (outer G a b) p).card=2 ∨ (mask G (outer G a b) p).card=3) := by
  classical
  obtain ⟨a,b,ta,tb,adj,pd,lo,hi⟩ := OuterFive15.positive_residual_85 G sat order mass cap types p dp five bad
  refine ⟨a,b,ta,tb,adj,pd,?_⟩
  by_cases one : (mask G (outer G a b) p).card=1
  · obtain ⟨s,eq⟩ := card_eq_one.mp one
    have ht : 14≤(univ.image (N G)).card := by omega
    have full (v) (c : (twins G v).card=3) : G.degree v=8 := by
      apply full_repeat G sat order mass cap ht p dp bad
      apply mem_compl.mpr; intro single
      have sub : twins G v⊆{v} := fun y m => mem_singleton.mpr ((mem_filter.mp single).2 y (mem_filter.mp m).2)
      have := (card_le_card sub).trans_eq (card_singleton v); omega
    let K : Config G a b p := ⟨sat,cap,bad,order,mass,ht,dp,adj,full _ ta,full _ tb,ta,tb⟩
    exact .inl ⟨s,sole_seven G K eq,eq⟩
  · exact .inr (by omega)

#print axioms sole_seven
#print axioms residual_frontier_85
end Erdos23AdjacentNine.SoleOuter15
