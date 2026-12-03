import SubdividedSeven15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TenPairCut15
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open DenseSmall15 (Proper)
open private N S from Deficit85
open private mask mono FiveHighParts.induced_volume from AdjacentNine
open private same_adj from FourCycleExcluded15
open private append_block from RowBound85
open private induced_tri from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A proper colouring of the quotient extends to the fourteen vertices
in pairs. Orient it against a one-edge-loss cut of the eight singletons. -/
theorem bipartite_ten_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (ten : edgesOn G R=10) (bip : Proper (G.induce (R : Set V))) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let P := repeated G
  let T := S G
  have ⟨seven,noTriples⟩ := SixRepeatedCut15.seven_doubletons G sat order mass cap types dp bad
  have many : 14≤(univ.image (N G)).card := by omega
  obtain ⟨sizes,big|small⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap many p dp bad
  case inr => have wrong : (univ.image (N G)).card=14 := small.1; omega
  have pc : P.card=14 := by
    have q := big.2.2.2.1; change P.card=((repeated G).image (N G)).card+7 at q; omega
  have tc : T.card=8 := by
    have q := card_compl_add_card T; change P.card+T.card=Fintype.card V at q; omega
  have pairs (Y) (hy : Y∈P.image (N G)) : (P.filter fun v => N G v=Y).card=2 := by
    apply (sizes Y hy).resolve_right; intro t
    exact notMem_empty Y (card_eq_zero.mp noTriples ▸ (mem_filter.mpr ⟨hy,t⟩ : Y∈TripleProfileFrontier85.tripleTypes G))
  have inside := (PairTransversal15.doubling G P R cover inj pairs).1
  have rest := (SixRepeatedCut15.fifteen_frontier G sat order mass cap types dp bad R cover inj).2
  have thirteen : edgesOn G T=13 := by change (_ ∧ edgesOn G T=9) ∨ (_ ∧ edgesOn G T=13) at rest; omega
  have dis : Disjoint T P := disjoint_compl_right
  have allv : T∪P=univ := union_compl _
  have split := PairTransversal15.edge_union G T P dis
  rw [allv] at split
  have volume : (∑ x∈(univ : Finset V),(mask G univ x).card)=2*edgesOn G univ := FiveHighParts.induced_volume G univ
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at volume
  have cross : (∑ x∈P,(mask G T x).card)=32 := by omega
  obtain ⟨d,good⟩ := bip
  have select (x) (h : x∈P) : ∃ r : R,N G x=N G r := by
    obtain ⟨z,zr,eq⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) h : N G x∈R.image (N G))
    exact ⟨⟨z,zr⟩,eq.symm⟩
  let f (x : V) := if h : x∈P then d (select x h).choose else false
  have ok (x) (hx : x∈P) (y) (hy : y∈P) (e : G.Adj x y) : f x≠f y := by
    have a := (same_adj G (select x hx).choose_spec (select y hy).choose_spec).mp e
    simpa only [f,dif_pos hx,dif_pos hy] using good _ _ a
  let J := G.comap (Subtype.val : T → V)
  obtain ⟨col,hcol⟩ := CloneCut15.eight_cut J (induced_tri G sat.prop T) ((Fintype.card_coe T).trans tc) thirteen.ge
  let c (x : V) := if h : x∈T then col ⟨x,h⟩ else false
  have small : lossOn G T c≤2 := by
    have e : lossOn J univ col=lossOn G T c := by
      change (∑ x : T,∑ y : T,mono J col x y)=_
      unfold lossOn
      rw [← Finset.sum_coe_sort T (fun x => ∑ y∈T,mono G c x y)]
      apply sum_congr rfl; intro x _
      rw [← Finset.sum_coe_sort T (mono G c x.val)]
      apply sum_congr rfl; intro y _
      simp only [mono,c,dif_pos x.property,dif_pos y.property,J,SimpleGraph.comap_adj]
    exact e ▸ hcol
  obtain ⟨g,bound⟩ := append_block G T P dis c f ok
  rw [allv,cross] at bound
  exact bad ⟨g,by omega⟩

/-- A ten-edge transversal in a counterexample is a subdivided K₃,₃. -/
theorem ten_shape {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (ten : edgesOn G R=10) : SubdividedSeven15.Shape (G.induce (R : Set V)) := by
  classical
  let H := G.induce (R : Set V)
  have seven : Fintype.card R=7 := (Fintype.card_coe R).trans
    (SixRepeatedCut15.fifteen_frontier G sat order mass cap types dp bad R cover inj).1
  have tri := induced_tri G sat.prop R
  apply SubdividedSeven15.subcubic_shape H tri seven ten
  intro x; by_contra! high
  have proper := CloneCut15.seven_bipartite H tri seven ten.ge x (by omega)
  exact bad (bipartite_ten_cut G sat order mass cap types p dp R cover inj ten proper)

#print axioms bipartite_ten_cut
#print axioms ten_shape
end Erdos23AdjacentNine.TenPairCut15
