import WingFive15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.OuterRows15
open TripleWing15 TwinRegion85
open FiveTotals16 (edgesOn)
open private N S symN from Deficit85
open private mask mask_add mask_disjoint neighbor_independent volume_union independent_zero internal_sum from AdjacentNine
open private common_of_nonedge from ThreeSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev wings (a b : V) := wing G a b ∪ wing G b a

structure Config (a b p : V) : Prop where
  sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G
  cap : ∀ x,G.degree x≤8
  bad : ¬∃ c : V → Bool,lossOn G univ c≤34
  order : Fintype.card V=22
  mass : G.edgeFinset.card=85
  types : 14≤(univ.image (N G)).card
  dp : G.degree p=5
  adj : G.Adj a b
  da : G.degree a=8
  db : G.degree b=8
  ta : (twins G a).card=3
  tb : (twins G b).card=3

variable {a b p : V} (K : Config G a b p)
include K
theorem left : Side G a b :=
  side G K.sat.prop (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass K.cap K.bad).le K.adj K.da K.ta K.tb
theorem right : Side G b a :=
  side G K.sat.prop (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass K.cap K.bad).le K.adj.symm K.db K.tb K.ta
theorem separated : Disjoint (wing G a b) (wing G b a) := by
  have h : Disjoint (N G a) (N G b) := by simpa [mask] using mask_disjoint G K.sat.prop univ K.adj
  exact h.mono sdiff_subset sdiff_subset
theorem six : (outer G a b).card=6 := by
  have h : Disjoint (N G a) (N G b) := by simpa [mask] using mask_disjoint G K.sat.prop univ K.adj
  rw [outer,card_compl,K.order,card_union_of_disjoint h,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,K.da,K.db]
theorem ten : (wings G a b).card=10 := by rw [wings,card_union_of_disjoint (separated G K),(left G K).size,(right G K).size]
theorem remote : p∈outer G a b := WingFive15.five_outside G K.sat K.order K.mass K.cap K.types p K.dp K.bad K.adj K.da K.db K.ta K.tb

omit K in
theorem wings_disjoint : Disjoint (wings G a b) (outer G a b) := Finset.disjoint_left.mpr fun _ m d =>
  mem_compl.mp d ((mem_union.mp m).elim (fun l => mem_union_left _ (mem_sdiff.mp l).1) (fun r => mem_union_right _ (mem_sdiff.mp r).1))

theorem degrees {x : V} (off : x≠p) : G.degree x=7 ∨ G.degree x=8 := by
  obtain ⟨one,zero,_⟩ := TripleTwo85.minimum_five_remaining_85 G K.sat K.order K.mass K.cap K.types p K.dp K.bad
  have lower := (FourFinish85.remaining_five_six_85 G K.sat K.order K.mass K.cap K.types K.bad).1 x
  have upper := K.cap x
  have n5 : G.degree x≠5 := fun e => off (one x e)
  have n6 : G.degree x≠6 := fun e => notMem_empty x (card_eq_zero.mp zero ▸ mem_filter.mpr ⟨mem_univ _,e⟩)
  omega

theorem isolated_row {x : V} (xd : x∈outer G a b) (iso : mask G (outer G a b) x=∅) :
    N G x⊆wings G a b ∧ ∀ y∈wings G a b\N G x,∃ z∈N G x,G.Adj y z := by
  classical
  have sub : mask G (wings G a b) x⊆N G x := inter_subset_left
  have cnt := (left G K).outerDegree x xd
  rw [iso,card_empty,add_zero,←mask_add G x _ _ (separated G K)] at cnt
  have eq := eq_of_subset_of_card_le sub (show (N G x).card≤(mask G (wings G a b) x).card from ((G.card_neighborFinset_eq_degree x).trans cnt).le)
  refine ⟨eq ▸ (inter_subset_right : mask G (wings G a b) x⊆wings G a b),?_⟩
  intro y ym
  have ne : x≠y := fun h => Finset.disjoint_left.mp (wings_disjoint G) (mem_sdiff.mp ym).1 (h ▸ xd)
  obtain ⟨z,xz,yz⟩ := common_of_nonedge G K.sat ne (fun h => (mem_sdiff.mp ym).2 ((G.mem_neighborFinset _ _).mpr h))
  exact ⟨z,(G.mem_neighborFinset _ _).mpr xz,yz⟩

/-- Each wing vertex omitted by an isolated residual row has an edge to
that row. These edges have distinct omitted endpoints. -/
theorem cross_floor {x : V} (xd : x∈outer G a b) (iso : mask G (outer G a b) x=∅) :
    10-G.degree x≤cross G (wing G a b) (wing G b a) := by
  classical
  let W := wings G a b
  let X := N G x
  let M := W\X
  obtain ⟨sub,hit⟩ := isolated_row G K xd iso
  have whole : X∪M=W := union_sdiff_of_subset sub
  have t := volume_union G X M disjoint_sdiff_self_right
  rw [whole] at t
  have w := volume_union G (wing G a b) (wing G b a) (separated G K)
  rw [independent_zero G _ (fun i hi j hj => neighbor_independent G K.sat.prop a i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1),
    independent_zero G _ (fun i hi j hj => neighbor_independent G K.sat.prop b i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1),internal_sum G (wing G b a) (wing G a b)] at w
  change (∑ v∈W,(mask G W v).card)=0+0+2*cross G _ _ at w
  have pos (v) (vm : v∈M) : 1≤(mask G X v).card := by
    obtain ⟨z,zx,vz⟩ := hit v vm
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vz,zx⟩⟩
  have lo := sum_le_sum pos
  rw [sum_const,Nat.nsmul_eq_mul,mul_one,show M.card=10-G.degree x by rw [show M=W\X from rfl,card_sdiff_of_subset sub,ten G K,G.card_neighborFinset_eq_degree]] at lo
  omega

#print axioms isolated_row
#print axioms cross_floor
end Erdos23AdjacentNine.OuterRows15
