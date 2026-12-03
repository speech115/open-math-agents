import TwoOmissions15
import OuterLow15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OuterFive15
open TripleWing15 TwinRegion85 OuterRows15
open RepeatedLayout15 (repeated)
open private N S symN from Deficit85
open private mask neighbor_independent from AdjacentNine
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
include K

/-- If the five had no residual neighbour, the two residual eights would
be twins. A singleton omitted by their row meets exactly two low vertices
and exactly three vertices in the two wings. -/
theorem isolated_cut (ip : mask G (outer G a b) p=∅) : False := by
  classical
  let D := outer G a b
  let L := wing G a b
  let R := wing G b a
  let W := wings G a b
  let B := OuterLow15.low G
  have ld : B⊆D := OuterLow15.all_low G K ip
  obtain ⟨h,hd,d8,iso,pair⟩ := OuterLow15.high_pair G K ip
  obtain ⟨hw,_⟩ := isolated_row G K hd iso
  obtain ⟨pw,dom⟩ := isolated_row G K (remote G K) ip
  obtain ⟨lh,rh,_⟩ := WingFive15.five_contacts G K.sat K.adj (left G K) (remote G K) K.dp
  have stable {i j x y : V} (xm : x∈wing G i j) (eq : N G y=N G x) : y∈wing G i j :=
    mem_sdiff.mpr ⟨symN G (eq.symm ▸ symN G (mem_sdiff.mp xm).1 : i∈N G y),
      fun m => (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨mem_univ _,eq.symm.trans (mem_filter.mp m).2⟩)⟩
  have il (x) (xl : x∈L) (y) (yl : y∈L) := neighbor_independent G K.sat.prop a x y (mem_sdiff.mp xl).1 (mem_sdiff.mp yl).1
  have ir (x) (xr : x∈R) (y) (yr : y∈R) := neighbor_independent G K.sat.prop b x y (mem_sdiff.mp xr).1 (mem_sdiff.mp yr).1
  apply TwoOmissions15.incompatible G K.sat.prop L R il ir (separated G K) (left G K).size (right G K).size h p
    hw pw d8 K.dp dom lh rh (fun _ m _ eq => stable m eq) (fun _ m _ eq => stable m eq)
  intro x xm unique
  have xw := (mem_sdiff.mp xm).1
  have xh := (mem_sdiff.mp xm).2
  have d : G.degree x=8 := by
    have cap := K.cap x
    have no : ¬G.degree x<8 := fun small => Finset.disjoint_left.mp (wings_disjoint G) xw (ld (mem_filter.mpr ⟨mem_univ _,small⟩))
    omega
  have row : mask G D x=(N G x).filter (fun i => G.degree i<8) := by
    ext y; constructor
    · intro m
      obtain ⟨yx,yd⟩ := mem_inter.mp m
      apply mem_filter.mpr ⟨yx,?_⟩
      by_contra no
      have inPair : y∈twins G h := pair ▸ (mem_sdiff.mpr ⟨yd,fun yb => no (mem_filter.mp yb).2⟩ : y∈outer G a b\OuterLow15.low G)
      exact xh ((mem_filter.mp inPair).2 ▸ symN G yx)
    · intro m
      exact mem_inter.mpr ⟨(mem_filter.mp m).1,ld (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)⟩
  obtain ⟨one,maxTwo,force⟩ := TripleContact85.one_or_two_contacts_at_five_85 G K.sat K.order K.mass K.cap K.types p K.dp x d unique K.bad
  have notOne : ((N G x).filter (fun i => G.degree i<8)).card≠1 := by
    intro eq
    obtain ⟨v,pv,seven⟩ := force eq
    have vd := ld (mem_filter.mpr ⟨mem_univ _,show G.degree v<8 by omega⟩)
    exact notMem_empty v (ip ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pv,vd⟩ : v∈mask G (outer G a b) p))
  change 1≤((N G x).filter (fun i => G.degree i<8)).card at one
  change ((N G x).filter (fun i => G.degree i<8)).card≤2 at maxTwo
  have two : (mask G D x).card=2 := by rw [row]; omega
  have swap : outer G b a=D := by simp only [D,outer,union_comm (N G b) (N G a)]
  rcases mem_union.mp xw with xl|xr
  · have wd := (left G K).wingDegree x xl
    have eq : mask G (L∪R) x=mask G R x := by
      ext y; exact ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_union.mp (mem_inter.mp m).2).resolve_left
        (fun yl => il x xl y yl ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))⟩,
        fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_right _ (mem_inter.mp m).2⟩⟩
    change G.degree x=3+(mask G R x).card+(mask G D x).card at wd
    rw [eq]; omega
  · have wd := (right G K).wingDegree x xr
    rw [swap] at wd
    have eq : mask G (L∪R) x=mask G L x := by
      ext y; exact ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_union.mp (mem_inter.mp m).2).resolve_right
        (fun yr => ir x xr y yr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))⟩,
        fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_left _ (mem_inter.mp m).2⟩⟩
    change G.degree x=3+(mask G L x).card+(mask G D x).card at wd
    rw [eq]; omega

omit K in
/-- In the five-repeated-type case the degree-five vertex is outside the
two endpoint neighbourhoods and meets one, two or three residual vertices. -/
theorem positive_residual_85 (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (five : ((repeated G).image (N G)).card=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ a b,(twins G a).card=3 ∧ (twins G b).card=3 ∧ G.Adj a b ∧ p∈outer G a b ∧
      1≤(mask G (outer G a b) p).card ∧ (mask G (outer G a b) p).card≤3 := by
  classical
  have ht : 14≤(univ.image (N G)).card := by omega
  obtain ⟨a,b,_,ta,tb,adj⟩ := FiveAdjacent15.adjacent_triples_85 G sat order mass cap types p dp five bad
  have full (v) (c : (twins G v).card=3) : G.degree v=8 := by
    apply full_repeat G sat order mass cap ht p dp bad
    apply mem_compl.mpr; intro single
    have sub : twins G v⊆{v} := fun y m => mem_singleton.mpr ((mem_filter.mp single).2 y (mem_filter.mp m).2)
    have := (card_le_card sub).trans_eq (card_singleton v); omega
  let K : Config G a b p := ⟨sat,cap,bad,order,mass,ht,dp,adj,full _ ta,full _ tb,ta,tb⟩
  have pd := remote G K
  refine ⟨a,b,ta,tb,adj,pd,?_,(WingFive15.five_contacts G sat adj (left G K) pd dp).2.2⟩
  exact card_pos.mpr (nonempty_iff_ne_empty.mpr (isolated_cut G K))

#print axioms isolated_cut
#print axioms positive_residual_85
end Erdos23AdjacentNine.OuterFive15
