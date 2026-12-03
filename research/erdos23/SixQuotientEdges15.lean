import SixWeightedCount15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixQuotientEdges15
open SixClasses15
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : Case G p)
include K

/-- Any choice of one vertex from each repeated class gives the same
restrictions. In particular, the six-class quotient cannot be a tree. -/
theorem edge_range (R : Finset V) (sub : R⊆repeated G)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    R.card=6 ∧ 6≤edgesOn G R ∧ edgesOn G R≤8 := by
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
  have large := mantel (S G)
  rw [show Fintype.card (S G : Set V)=9 from (Fintype.card_coe _).trans (counts G K).2.1] at large
  change edgesOn G (S G)≤20 at large
  exact ⟨rc,by omega,by omega⟩

#print axioms edge_range
end Erdos23AdjacentNine.SixQuotientEdges15
