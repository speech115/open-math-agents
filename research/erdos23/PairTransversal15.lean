import MixedEdgeFloor15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PairTransversal15
open SixClasses15
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N symN from Deficit85
open private mask FiveHighParts.induced_volume volume_union from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem edge_union (A B : Finset V) (dis : Disjoint A B) :
    edgesOn G (A∪B)=edgesOn G A+edgesOn G B+∑ x∈B,(mask G A x).card := by
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  have h := volume_union G A B dis
  rw [vol,vol,vol] at h; omega

theorem triple_exists {p} (K : Case G p) : ∃ a∈repeated G,(twins G a).card=3 := by
  have tc := (counts G K).2.2.2.2.2
  obtain ⟨Y,ym⟩ := card_pos.mp (show 0<(TripleProfileFrontier85.tripleTypes G).card by omega)
  obtain ⟨jm,three⟩ := mem_filter.mp ym
  obtain ⟨a,ar,rfl⟩ := mem_image.mp jm
  exact ⟨a,ar,(FiveTripleClasses15.repeated_fibre G ar) ▸ three⟩

theorem remaining_doubles {p} (K : Case G p) {a} (ar : a∈repeated G) (ta : (twins G a).card=3) :
    let B := repeated G\twins G a
    ∀ Y∈B.image (N G),(B.filter fun v => N G v=Y).card=2 := by
  classical
  intro B Y ym
  obtain ⟨x,xb,rfl⟩ := mem_image.mp ym
  have xr := (mem_sdiff.mp xb).1
  have other : N G x≠N G a := fun eq => (mem_sdiff.mp xb).2 (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have eq : (B.filter fun v => N G v=N G x)=twins G x := by
    ext v
    refine ⟨fun m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩,fun m => ?_⟩
    have row := (mem_filter.mp m).2
    have rm := FiveTripleClasses15.repeated_fibre G xr ▸ m
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp rm).1,fun va => other (row.symm.trans (mem_filter.mp va).2)⟩,row⟩
  rw [eq]
  apply (SixClassContacts15.class_size G K xr).resolve_right
  intro three
  obtain ⟨U,single⟩ := card_eq_one.mp (counts G K).2.2.2.2.2
  have only {i} (ir : i∈repeated G) (hi : (twins G i).card=3) : N G i=U := by
    rw [FiveTripleClasses15.repeated_fibre G ir] at hi
    exact mem_singleton.mp (single ▸ (mem_filter.mpr ⟨mem_image_of_mem _ ir,hi⟩ : N G i∈TripleProfileFrontier85.tripleTypes G))
  exact other ((only xr three).trans (only ar ta).symm)

/-- A transversal of equal-sized pairs counts each neighbour twice and
each edge four times in the original graph. -/
theorem doubling (B R : Finset V) (cover : R.image (N G)=B.image (N G))
    (inj : Set.InjOn (N G) (↑R))
    (pairs : ∀ Y∈B.image (N G),(B.filter fun v => N G v=Y).card=2) :
    edgesOn G B=4*edgesOn G R ∧ ∀ x,(mask G B x).card=2*(mask G R x).card := by
  classical
  have double (f : Finset V → ℕ) : (∑ x∈B,f (N G x))=2*∑ x∈R,f (N G x) := by
    have h := sum_fiberwise_of_maps_to (s:=B) (t:=B.image (N G)) (g:=N G)
      (fun x xm => mem_image_of_mem _ xm) (fun x => f (N G x))
    rw [←h,←sum_image inj (f:=f),cover,mul_sum]
    apply sum_congr rfl; intro Y ym
    rw [sum_congr rfl (fun v vm => congrArg f (show N G v=Y from (mem_filter.mp vm).2)),
      sum_const,Nat.nsmul_eq_mul,pairs _ ym]
  have count (x) (T : Finset V) : (mask G T x).card=∑ y∈T,if x∈N G y then 1 else 0 := by
    have eq : mask G T x=T.filter fun y => x∈N G y := by ext v; simp [mask,N,and_comm,G.adj_comm x v]
    rw [eq,card_eq_sum_ones,sum_filter]
  have twice (x) : (mask G B x).card=2*(mask G R x).card := by
    rw [count,count]; exact double (fun Y => if x∈Y then 1 else 0)
  have h := double (fun Y => (Y∩B).card)
  change (∑ x∈B,(mask G B x).card)=2*∑ x∈R,(mask G B x).card at h
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  rw [sum_congr (s₁:=R) rfl (fun x _ => twice x),←mul_sum,vol,vol] at h
  exact ⟨by omega,twice⟩

#print axioms remaining_doubles
#print axioms doubling
end Erdos23AdjacentNine.PairTransversal15
