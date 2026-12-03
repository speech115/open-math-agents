import MixedWingBudget15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.MixedWingPairs15
open SixClasses15
open TripleWing15 (outer)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open private N S symN from Deficit85
open private mask mask_disjoint neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : Case G p)
include K

/-- If the vertex set outside two adjacent eight-neighbourhoods consists
entirely of double classes, it has at most four edges in an obstruction. -/
theorem paired_outer {a b} (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (pairs : ∀ Y∈(outer G a b).image (N G), ((outer G a b).filter fun v => N G v=Y).card=2) :
    edgesOn G (outer G a b)≤4 := by
  classical
  let D := outer G a b
  have ab : Disjoint (N G a) (N G b) := by simpa [mask] using mask_disjoint G K.sat.prop univ adj
  have dc : D.card=6 := by
    rw [show D=(N G a∪N G b)ᶜ from rfl,card_compl,K.order,card_union_of_disjoint ab,
      G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da,db]
  obtain ⟨R,_,quad,even⟩ := OneTriple85.pair_representatives G D pairs
  have sum := sum_le_sum (s:=D) (fun x _ => K.cap x)
  rw [sum_const,Nat.nsmul_eq_mul,dc] at sum
  have bound (x) (xd : x∈D) : (mask G D x).card≤2 := by
    let I := D.filter fun y => N G y=N G x
    have ic : I.card=2 := pairs _ (mem_image_of_mem _ xd)
    have sub : I⊆D := filter_subset _ _
    obtain ⟨c,h⟩ := WingCut15.flip G (N G a) (N G b) D I ab rfl sub
      (fun i hi j hj => neighbor_independent G K.sat.prop a i j hi hj)
      (fun i hi j hj => neighbor_independent G K.sat.prop b i j hi hj)
    have each (u) (um : u∈I) : mask G (D\I) u=mask G D x := by
      have row : N G u=N G x := (mem_filter.mp um).2
      ext v; change v∈N G u∩(D\I) ↔ v∈N G x∩D
      rw [row]
      refine ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩,
        fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨(mem_inter.mp m).2,?_⟩⟩⟩
      intro vi
      have same : N G v=N G x := (mem_filter.mp vi).2
      exact G.irrefl ((G.mem_neighborFinset _ _).mp (same ▸ symN G (mem_inter.mp m).1))
    rw [sum_congr rfl (fun u um => congrArg card (each u um)),sum_const,Nat.nsmul_eq_mul,ic] at h
    have large : ¬lossOn G univ c≤34 := fun t => K.bad ⟨c,t⟩
    have parity : (mask G D x).card=2*(mask G R x).card := even x
    omega
  have volume : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  have upper := sum_le_sum (s:=D) bound
  rw [sum_const,Nat.nsmul_eq_mul,dc,volume] at upper
  change edgesOn G D=4*edgesOn G R at quad
  change 2*edgesOn G D≤6*2 at upper
  change edgesOn G D≤4
  omega

/-- Outside an edge incident to the unique triple class, the repeated
vertices come in whole double classes. -/
theorem double_fibres {a b} (ar : a∈repeated G) (adj : G.Adj a b) (ta : (twins G a).card=3) :
    let T := outer G a b∩repeated G
    ∀ Y∈T.image (N G),(T.filter fun v => N G v=Y).card=2 := by
  classical
  dsimp only
  have unique := (counts G K).2.2.2.2.2
  obtain ⟨Y,one⟩ := card_eq_one.mp unique
  have triple {x} (xr : x∈repeated G) (tc : (twins G x).card=3) : N G x=Y := by
    rw [FiveTripleClasses15.repeated_fibre G xr] at tc
    exact mem_singleton.mp (one ▸ (mem_filter.mpr ⟨mem_image_of_mem _ xr,tc⟩ : N G x∈TripleProfileFrontier85.tripleTypes G))
  intro X xm
  obtain ⟨x,xd,rfl⟩ := mem_image.mp xm
  have xd0 := (mem_inter.mp xd).1
  have xr := (mem_inter.mp xd).2
  have twinSub : twins G x⊆outer G a b∩repeated G := by
    intro u um
    have row : N G u=N G x := (mem_filter.mp um).2
    have rep := (FiveTripleClasses15.repeated_fibre G xr) ▸ um
    refine mem_inter.mpr ⟨mem_compl.mpr (fun h => ?_), (mem_filter.mp rep).1⟩
    apply mem_compl.mp xd0
    rcases mem_union.mp h with ha|hb
    · exact mem_union_left _ (symN G (row ▸ symN G ha))
    · exact mem_union_right _ (symN G (row ▸ symN G hb))
  have eq : ((outer G a b∩repeated G).filter fun v => N G v=N G x)=twins G x := by
    ext v; exact ⟨fun m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩,
      fun m => mem_filter.mpr ⟨twinSub m,(mem_filter.mp m).2⟩⟩
  rw [eq]
  apply (SixClassContacts15.class_size G K xr).resolve_right
  intro three
  have xa := (triple xr three).trans (triple ar ta).symm
  exact mem_compl.mp xd0 (mem_union_right _ (symN G (xa.symm ▸ (G.mem_neighborFinset _ _).mpr adj)))

/-- At least one of the nine singleton vertices misses both endpoints
of every edge between the triple and a double class. -/
theorem singleton_outside {a b} (ar : a∈repeated G) (br : b∈repeated G) (adj : G.Adj a b)
    (ta : (twins G a).card=3) (tb : (twins G b).card=2) : ((outer G a b)∩S G).Nonempty := by
  classical
  let D := outer G a b
  by_contra! empty
  have sub : D⊆repeated G := fun x xd => mem_compl.mpr fun xs =>
    notMem_empty x (empty ▸ (mem_inter.mpr ⟨xd,xs⟩ : x∈outer G a b∩S G))
  have eq : outer G a b∩repeated G=D := inter_eq_left.mpr sub
  have sizes := double_fibres G K ar adj ta
  dsimp only at sizes
  rw [eq] at sizes
  have da := repeated_full G K ar
  have db := repeated_full G K br
  exact K.bad (MixedWingBudget15.terminal_cut G K.sat.prop K.order K.mass adj da db ta tb
    (fun _ m => repeated_full G K (sub m)) (paired_outer G K adj da db sizes))

#print axioms paired_outer
#print axioms double_fibres
#print axioms singleton_outside
end Erdos23AdjacentNine.MixedWingPairs15
