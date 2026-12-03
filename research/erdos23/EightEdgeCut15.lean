import DenseSmall15
import SixEdgeFrontier15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.EightEdgeCut15
open SixClasses15
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private N S from Deficit85
open private mono mask FiveHighParts.induced_volume from AdjacentNine
open private same_adj from FourCycleExcluded15
open private append_block from RowBound85
open private induced_tri from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V}

/-- Removing the triple representative leaves at most six edges on five
vertices. The exact weighted balance forces at least seventeen singleton edges. -/
private theorem singles_floor (K : Case G p) (R : Finset V) (sub : R⊆repeated G)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (eight : edgesOn G R=8) : 17≤edgesOn G (S G) := by
  classical
  let P := repeated G
  have rc : R.card=6 := by rw [←card_image_of_injOn inj,cover,K.six]
  obtain ⟨v,vr,tv⟩ := PairTransversal15.triple_exists G K
  have vm : N G v∈R.image (N G) := cover ▸ mem_image_of_mem _ vr
  obtain ⟨a,am,av⟩ := mem_image.mp vm
  have ta : (twins G a).card=3 := by simpa only [twins,av] using tv
  let B := P\twins G a
  let C := R.erase a
  have covers : C.image (N G)=B.image (N G) := by
    ext Y; constructor
    · intro ym
      obtain ⟨x,xc,rfl⟩ := mem_image.mp ym
      obtain ⟨ne,xr⟩ := mem_erase.mp xc
      apply mem_image_of_mem
      exact mem_sdiff.mpr ⟨sub xr,fun m => ne (inj xr am (mem_filter.mp m).2)⟩
    · intro ym
      obtain ⟨x,xb,rfl⟩ := mem_image.mp ym
      obtain ⟨xp,off⟩ := mem_sdiff.mp xb
      obtain ⟨r,rr,row⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) xp : N G x∈R.image (N G))
      exact mem_image.mpr ⟨r,mem_erase.mpr ⟨fun e => off (mem_filter.mpr ⟨mem_univ _,row.symm.trans (congrArg (N G) e)⟩),rr⟩,row⟩
  let d := (mask G C a).card
  let k := edgesOn G C
  obtain ⟨two,lower,eq⟩ := SixWeightedCount15.budgets G K (sub am) ta C covers (inj.mono (by
    intro x xm; exact (mem_erase.mp xm).2))
  change 2≤k at two
  change 5+d≤edgesOn G (S G) at lower
  change edgesOn G (S G)+19=4*k+6*d at eq
  have sep : Disjoint C {a} := disjoint_singleton_right.mpr (notMem_erase _ _)
  have single := SixWeightedCount15.add_class G C {a} a sep (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  have un : C∪{a}=R := by rw [union_singleton,insert_erase am]
  rw [un,card_singleton,one_mul] at single
  change edgesOn G R=k+d at single
  have mantel (T : Finset V) := (show (G.induce (T : Set V)).CliqueFree (2+1) from
    (G.cliqueFree_induce_iff _ _).mpr K.sat.prop.cliqueFreeOn).card_edgeFinset_le
  have small := mantel C
  have cc : C.card=5 := by rw [card_erase_of_mem am,rc]
  have five : Fintype.card (C : Set V)=5 := (Fintype.card_coe C).trans cc
  rw [five] at small
  change k≤6 at small
  omega

/-- The bipartition of the transversal pulls back along the map to equal
open neighbourhoods. -/
private theorem colour_repeated (K : Case G p) (R : Finset V) (order : R.card=6)
    (cover : R.image (N G)=(repeated G).image (N G)) (eight : edgesOn G R=8) :
    ∃ d : V → Bool,∀ x∈repeated G,∀ y∈repeated G,G.Adj x y → d x≠d y := by
  classical
  let H := G.comap (Subtype.val : R → V)
  have card : Fintype.card R=6 := (Fintype.card_coe R).trans order
  obtain ⟨c,ok⟩ := DenseSmall15.six_bipartite H (induced_tri G K.sat.prop R) card eight.ge
  have select (x) (h : x∈repeated G) : ∃ r : R,N G x=N G r := by
    obtain ⟨v,vr,e⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) h : N G x∈R.image (N G))
    exact ⟨⟨v,vr⟩,e.symm⟩
  let d (x : V) := if h : x∈repeated G then c (select x h).choose else false
  refine ⟨d,fun x hx y hy a => ?_⟩
  have e := (same_adj G (select x hx).choose_spec (select y hy).choose_spec).mp a
  simpa only [d,dif_pos hx,dif_pos hy] using ok _ _ e

/-- Orient the proper colouring of one block against a nine-vertex block
with at least seventeen edges. At most half of the crossing edges have the
same colour at both ends. -/
theorem dense_singletons_cut (tri : G.CliqueFree 3) (T P : Finset V) (dis : Disjoint T P)
    (allv : T∪P=univ) (nine : T.card=9) (floor : 17≤edgesOn G T)
    (cross : (∑ v∈P,(mask G T v).card)≤32) (d : V → Bool)
    (good : ∀ x∈P,∀ y∈P,G.Adj x y → d x≠d y) :
    ∃ f : V → Bool,lossOn G univ f≤34 := by
  classical
  let J := G.comap (Subtype.val : T → V)
  obtain ⟨col,hcol⟩ := DenseSmall15.nine_cut J (induced_tri G tri T) ((Fintype.card_coe T).trans nine) floor
  let c (x : V) := if h : x∈T then col ⟨x,h⟩ else false
  have cap : lossOn G T c≤2 := by
    have e : lossOn J univ col=lossOn G T c := by
      change (∑ x : T,∑ y : T,mono J col x y)=_
      unfold lossOn
      rw [← Finset.sum_coe_sort T (fun x => ∑ y∈T,mono G c x y)]
      apply sum_congr rfl; intro x _
      rw [← Finset.sum_coe_sort T (mono G c x.val)]
      apply sum_congr rfl; intro y _
      simp only [mono,c,dif_pos x.property,dif_pos y.property,J,SimpleGraph.comap_adj]
    exact e ▸ hcol
  obtain ⟨f,h⟩ := append_block G T P dis c d good
  rw [allv] at h
  exact ⟨f,by omega⟩

/-- A counterexample with six repeated classes has exactly seven edges
on every choice of six different representatives. -/
theorem exactly_seven (K : Case G p) (R : Finset V) (sub : R⊆repeated G)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    edgesOn G R=7 := by
  classical
  obtain seven|eight := SixEdgeFrontier15.seven_or_eight G K R sub cover inj
  · exact seven
  exfalso
  have rc := (SixQuotientEdges15.edge_range G K R sub cover inj).1
  obtain ⟨d,good⟩ := colour_repeated G K R rc cover eight
  let T := S G
  let P := repeated G
  have dis : Disjoint T P := disjoint_compl_right
  have allv : T∪P=univ := union_compl _
  have floor := singles_floor G K R sub cover inj eight
  have split := PairTransversal15.edge_union G T P dis
  rw [allv] at split
  have vol : (∑ x∈(univ : Finset V),(mask G univ x).card)=2*edgesOn G univ := FiveHighParts.induced_volume G univ
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,K.mass] at vol
  have bal := SixWeightedCount15.singleton_balance G K
  change edgesOn G P=edgesOn G T+19 at bal
  change 17≤edgesOn G T at floor
  exact K.bad (dense_singletons_cut G K.sat.prop T P dis allv (counts G K).2.1 floor (by omega) d good)

theorem eight_edge_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (R : Finset V) (sub : R⊆repeated G)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (eight : edgesOn G R=8) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  have h := exactly_seven G (p:=p) ⟨sat,order,mass,cap,types,dp,six,bad⟩ R sub cover inj
  omega

#print axioms dense_singletons_cut
#print axioms exactly_seven
#print axioms eight_edge_cut_85
end Erdos23AdjacentNine.EightEdgeCut15
