import ArmsGeometry15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ArmsResidual15
open FiveTotals16 (edgesOn)
open TwinRegion85
open private N S symN from Deficit85
open private mask neighbor_independent independent_zero volume_union FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- On three vertices a maximal independent pair A misses a single vertex k.
Any other maximal independent row consists of k and the non-neighbours of k
in A. Its size plus the number of internal edges is exactly three. -/
theorem other_row (tri : G.CliqueFree 3) (D : Finset V) (t z : V) (dc : D.card=3)
    (tc : (mask G D t).card=2) (diff : mask G D t≠mask G D z)
    (tm : ∀ y∈D\mask G D t,∃ w∈mask G D t,G.Adj y w)
    (zm : ∀ y∈D\mask G D z,∃ w∈mask G D z,G.Adj y w) :
    (∃ k∈D,∃ w∈D,G.Adj k w) ∧ edgesOn G D+(mask G D z).card=3 := by
  classical
  let A := mask G D t
  let B := mask G D z
  have ad : A⊆D := inter_subset_right
  have bd : B⊆D := inter_subset_right
  have indA {x y} (hx : x∈A) (hy : y∈A) : ¬G.Adj x y :=
    neighbor_independent G tri t x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have indB {x y} (hx : x∈B) (hy : y∈B) : ¬G.Adj x y :=
    neighbor_independent G tri z x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have one : (D\A).card=1 := by rw [card_sdiff_of_subset ad,dc]; change 3-(mask G D t).card=1; omega
  obtain ⟨k,only⟩ := card_eq_one.mp one
  have km : k∈D\A := only.symm ▸ mem_singleton_self k
  obtain ⟨kd,ka⟩ := mem_sdiff.mp km
  obtain ⟨v,va,kv⟩ := tm k km
  refine ⟨⟨k,kd,v,ad va,kv⟩,?_⟩
  have part : A∪{k}=D := by rw [←only,union_sdiff_of_subset ad]
  have classify {u} (ud : u∈D) (ua : u∉A) : u=k :=
    mem_singleton.mp (only ▸ mem_sdiff.mpr ⟨ud,ua⟩)
  have kb : k∈B := by
    by_contra off
    have sub : B⊆A := by
      intro u ub; by_contra ua; exact off (classify (bd ub) ua ▸ ub)
    apply diff
    apply subset_antisymm _ sub
    intro u ua
    by_contra ub
    obtain ⟨w,wb,uw⟩ := zm u (mem_sdiff.mpr ⟨ad ua,ub⟩)
    exact indA ua (sub wb) uw
  let C := mask G A k
  have row : B=insert k (A\C) := by
    ext u
    constructor
    · intro ub
      by_cases ua : u∈A
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ua,fun uc => indB kb ub ((G.mem_neighborFinset _ _).mp (mem_inter.mp uc).1)⟩)
      · exact mem_insert.mpr (Or.inl (classify (bd ub) ua))
    · intro h
      rcases mem_insert.mp h with rfl|m
      · exact kb
      obtain ⟨ua,uc⟩ := mem_sdiff.mp m
      by_contra ub
      obtain ⟨w,wb,uw⟩ := zm u (mem_sdiff.mpr ⟨ad ua,ub⟩)
      by_cases wa : w∈A
      · exact indA ua wa uw
      · exact uc (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((classify (bd wb) wa ▸ uw : G.Adj u k).symm),ua⟩)
  have num := congrArg card row
  rw [card_insert_of_notMem (fun h => ka (mem_sdiff.mp h).1),card_sdiff_of_subset (show C⊆A from inter_subset_right)] at num
  have sep : Disjoint A {k} := disjoint_singleton_right.mpr ka
  have vol := volume_union G A {k} sep
  have tally : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  rw [part,tally,independent_zero G A (fun _ hx _ hy => indA hx hy),
    independent_zero G {k} (by intro x hx y hy; simpa only [mem_singleton.mp hx,mem_singleton.mp hy] using G.loopless.irrefl k),sum_singleton] at vol
  have bound := card_le_card (show C⊆A from inter_subset_right)
  change A.card=2 at tc
  change _=0+0+2*C.card at vol
  change edgesOn G D+B.card=3
  omega

/-- The internal residual edges and the three common vertices' edges into
the residual set account for seven edges, for either residual shape. -/
theorem seven_edges (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (a b : V) (H : Region G a b) (t z : V) (ec : (ends G a b).card=6)
    (dc : (rest G a b).card=3) (dt : G.degree t=8) (pair : (twins G t).card=2)
    (zt : z∉twins G t) (part : shared G a b=insert z (twins G t)) :
    let D := rest G a b
    (∃ k∈D,∃ w∈D,G.Adj k w) ∧ edgesOn G D+(∑ x∈shared G a b,(mask G D x).card)=7 := by
  classical
  intro D
  let X := shared G a b
  let E := ends G a b
  have tt : t∈twins G t := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have tx : t∈shared G a b := part.symm ▸ mem_insert_of_mem tt
  have zx : z∈shared G a b := part.symm ▸ mem_insert_self z _
  have ed : Disjoint E D := Finset.disjoint_left.mpr fun _ he hd => mem_compl.mp hd (mem_union_left _ he)
  have eqcard := congrArg card (H.row t tx)
  rw [G.card_neighborFinset_eq_degree,dt] at eqcard
  change 8=(E∪mask G D t).card at eqcard
  rw [card_union_of_disjoint (show Disjoint E (mask G D t) from ed.mono_right inter_subset_right),show E.card=6 from ec] at eqcard
  have tc : (mask G D t).card=2 := by omega
  have diff : mask G D t≠mask G D z := fun eq => zt (mem_filter.mpr ⟨mem_univ _,
    (H.row z zx).trans ((congrArg (fun s => E∪s) eq.symm).trans (H.row t tx).symm)⟩)
  obtain ⟨edge,num⟩ := other_row G sat.prop D t z dc tc diff (H.maximal t tx) (H.maximal z zx)
  have all (x) (xt : x∈twins G t) : (mask G D x).card=2 := by
    have eq := (mem_filter.mp xt).2
    exact (congrArg (fun s : Finset V => (s∩D).card) eq).trans tc
  refine ⟨edge,?_⟩
  rw [part,sum_insert zt,sum_congr rfl all,sum_const,Nat.nsmul_eq_mul,pair]
  omega

#print axioms other_row
#print axioms seven_edges
end Erdos23AdjacentNine.ArmsResidual15
