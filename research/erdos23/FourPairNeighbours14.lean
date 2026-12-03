import OneTripleCuts14

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourPairNeighbours14
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open OneTriple14
open FiveTotals16 (edgesOn)
open private N S symN from Deficit85
open private mask Independent mask_disjoint neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : Case G p)
include K

/-- When four pairs meet the triple, the other two representatives
are adjacent. Each meets two of the four, and the two sets partition
the neighbours of the triple in the pair quotient. -/
theorem split_four {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a)
    (cover : R.image (N G)=(repeated G\twins G a).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (four : (mask G R a).card=4) :
    let A := mask G R a
    ∃ b c,b≠c ∧ R\A={b,c} ∧ G.Adj b c ∧
      (mask G A b).card=2 ∧ (mask G A c).card=2 ∧ Disjoint (mask G A b) (mask G A c) ∧
      mask G A b∪mask G A c=A := by
  classical
  intro A
  let T := twins G a
  let B := repeated G\T
  let lift (q : Finset V) := B.filter fun v => N G v∈q.image (N G)
  have liftSize (q) (qr : q⊆R) : (lift q).card=2*q.card := TriplePairRange14.lift_size G K ar ta cover inj q qr
  have ts : twins G a⊆repeated G := fun _ m => (mem_filter.mp (FiveTripleClasses15.repeated_fibre G ar ▸ m)).1
  have bc : B.card=12 := by rw [show B=repeated G\T from rfl,card_sdiff_of_subset ts,(counts G K).1,ta]
  have allB : lift R=B := filter_true_of_mem (fun _ m => cover ▸ mem_image_of_mem _ m)
  have size := liftSize R Subset.rfl
  rw [allB,bc] at size
  have near : A⊆R := inter_subset_right
  have ac : A.card=4 := four
  have two : (R\A).card=2 := by rw [card_sdiff_of_subset near,ac]; omega
  obtain ⟨b,c,ne,other⟩ := card_eq_two.mp two
  have bf : b∈R\A := other ▸ mem_insert_self _ _
  have cf : c∈R\A := other ▸ mem_insert_of_mem (mem_singleton_self _)
  have dense : 9≤edgesOn G (S G) := by
    have h := TriplePairRange14.five_budgets G K ar ta R cover inj
    change _ ∨ _ ∨ _ ∨ _ ∨ (_ ∧ _ ∧ edgesOn G (S G)=9) at h
    omega
  have adj : G.Adj b c := by
    by_contra non
    have allRows : (insert a R).image (N G)=(repeated G).image (N G) := by
      rw [image_insert,cover]
      ext v; constructor
      · intro m
        rcases mem_insert.mp m with eq|h
        · exact eq ▸ mem_image_of_mem _ ar
        · obtain ⟨x,xm,rfl⟩ := mem_image.mp h; exact mem_image_of_mem _ (mem_sdiff.mp xm).1
      · intro m
        obtain ⟨x,xm,rfl⟩ := mem_image.mp m
        by_cases eq : N G x=N G a
        · exact mem_insert.mpr (.inl eq)
        · exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨xm,fun h => eq (mem_filter.mp h).2⟩))
    apply K.bad
    apply OneTripleCuts14.quotient_cut_85 G K.sat K.order K.mass K.cap K.many K.dp dense (insert a R) allRows (fun x => decide (x∈N G a))
    intro x xm y ym xy same
    have iff : x∈N G a ↔ y∈N G a := by simpa only [decide_eq_decide] using same
    by_cases xn : x∈N G a
    · exact neighbor_independent G K.sat.prop a x y xn (iff.mp xn) xy
    have yn := iff.not.mp xn
    rcases mem_insert.mp xm with rfl|xr
    · exact yn ((G.mem_neighborFinset _ _).mpr xy)
    rcases mem_insert.mp ym with rfl|yr
    · exact xn ((G.mem_neighborFinset _ _).mpr xy.symm)
    have which (v) (vr : v∈R) (off : v∉N G a) : v=b ∨ v=c := by
      have m : v∈R\A := mem_sdiff.mpr ⟨vr,fun h => off (mem_inter.mp h).1⟩
      simpa only [other,mem_insert,mem_singleton] using m
    rcases which x xr xn with rfl|rfl <;> rcases which y yr yn with rfl|rfl <;>
      first | exact xy.ne rfl | exact non xy | exact non xy.symm
  have nac : (N G a).card=8 := (G.card_neighborFinset_eq_degree _).trans (repeated_full G K ar)
  have fullA : lift A=N G a := eq_of_subset_of_card_le (by
    intro y ym; obtain ⟨r,rm,eq⟩ := mem_image.mp (mem_filter.mp ym).2
    exact symN G (eq ▸ symN G (mem_inter.mp rm).1)) (by rw [liftSize A near,ac,nac])
  have every (x) (xm : x∈N G a) : G.degree x=8 :=
    repeated_full G K (mem_sdiff.mp (mem_filter.mp (fullA.symm ▸ xm : x∈lift A)).1).1
  have hit := (FullQuartet15.eight_full G K.sat.prop K.order K.mass K.cap K.bad (N G a) nac
    (fun x xm y ym => neighbor_independent G K.sat.prop a x y xm ym) every).2
  have lower (v) (vf : v∈R\A) : 2≤(mask G A v).card := by
    obtain ⟨vr,off⟩ := mem_sdiff.mp vf
    have bound := hit v (fun vn => off (mem_inter.mpr ⟨vn,vr⟩)) (repeated_full G K (mem_sdiff.mp (sub vr)).1)
    have eq : lift (mask G A v)=mask G (N G a) v := by
      ext x; constructor
      · intro m
        obtain ⟨xb,mem⟩ := mem_filter.mp m
        obtain ⟨r,rm,eq⟩ := mem_image.mp mem
        exact mem_inter.mpr ⟨symN G (eq ▸ symN G (mem_inter.mp rm).1),fullA ▸
          (mem_filter.mpr ⟨xb,mem_image.mpr ⟨r,(mem_inter.mp rm).2,eq⟩⟩ : x∈lift A)⟩
      · intro m
        obtain ⟨xv,xa⟩ := mem_inter.mp m
        obtain ⟨xb,mem⟩ := mem_filter.mp (fullA.symm ▸ xa : x∈lift A)
        obtain ⟨r,rm,eq⟩ := mem_image.mp mem
        exact mem_filter.mpr ⟨xb,mem_image.mpr ⟨r,mem_inter.mpr ⟨symN G (eq.symm ▸ symN G xv),rm⟩,eq⟩⟩
    have count := liftSize (mask G A v) (Subset.trans inter_subset_right near)
    rw [eq] at count
    omega
  have dis := mask_disjoint G K.sat.prop A adj
  have inc : mask G A b∪mask G A c⊆A := union_subset inter_subset_right inter_subset_right
  have sum := card_union_of_disjoint dis
  have le := card_le_card inc
  have lb := lower b bf
  have lc := lower c cf
  exact ⟨b,c,ne,other,adj,by omega,by omega,dis,eq_of_subset_of_card_le inc (by omega)⟩

#print axioms split_four
end Erdos23AdjacentNine.FourPairNeighbours14
