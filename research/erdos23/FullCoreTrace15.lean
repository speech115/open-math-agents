import TraceMultiplicity15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullCoreTrace15
open SixTraceLabels15 SixTraceBound15
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private neighbor_independent mask from AdjacentNine
open private common_of_nonedge from ThreeSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)

theorem quiet_trace (tri : G.CliqueFree 3) (r : Label → Trace)
    (rows : ∀ i,trace G M (M.rep i)=r i) (x : V) : quiet r (trace G M x) := by
  intro i im j jm edge
  rw [←rows i] at edge
  exact neighbor_independent G tri x _ _ ((G.mem_neighborFinset _ _).mpr ((seen G M x i).mp im))
    ((G.mem_neighborFinset _ _).mpr ((seen G M x j).mp jm)) ((seen G M _ _).mp edge)

theorem row_bound (cap : ∀ x,G.degree x≤8) (k : Label) : weight size (trace G M (M.rep k))≤8 := by
  rw [←neighbour_weight]
  exact (card_le_card inter_subset_left).trans ((G.card_neighborFinset_eq_degree _).le.trans (cap _))

/-- When the whole eight-neighbourhood of a representative lies in the
repeated classes, every singleton sees some, but not all, of its labels. -/
theorem proper_hit (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (cap : ∀ x,G.degree x≤8) (k : Label) (eight : weight size (trace G M (M.rep k))=8)
    {x} (xs : x∈S G) : ¬Disjoint (trace G M x) (trace G M (M.rep k)) ∧
      ¬(trace G M (M.rep k) ⊆ trace G M x) := by
  classical
  let v := M.rep k
  have wc : (N G v ∩ repeated G).card=8 := (neighbour_weight G M v).trans eight
  have eq : N G v ∩ repeated G=N G v := eq_of_subset_of_card_le inter_subset_left (by
    rw [wc,G.card_neighborFinset_eq_degree]; exact cap _)
  have sub {u} (um : u∈N G v) : u∈repeated G := (mem_inter.mp (eq.symm ▸ um : u∈ N G v ∩ repeated G)).2
  have vr := M.near k
  have ne : x≠v := by rintro rfl; exact mem_compl.mp vr xs
  have non : ¬G.Adj x v := fun e => mem_compl.mp (sub ((G.mem_neighborFinset _ _).mpr e.symm)) xs
  obtain ⟨u,xu,vu⟩ := common_of_nonedge G sat ne non
  have ur := sub ((G.mem_neighborFinset _ _).mpr vu)
  constructor
  · intro dis
    exact disjoint_left.mp dis ((raw_seen G M x u ur).mpr xu) ((raw_seen G M v u ur).mpr vu)
  · intro inc
    have nx : N G v ⊆ N G x := by
      intro y ym
      have yr := sub ym
      exact (G.mem_neighborFinset _ _).mpr ((raw_seen G M x y yr).mp (inc ((raw_seen G M v y yr).mpr ((G.mem_neighborFinset _ _).mp ym))))
    have cardv : (N G v).card=8 := eq ▸ wc
    have same := eq_of_subset_of_card_le nx (by rw [cardv,G.card_neighborFinset_eq_degree]; exact cap x)
    exact ne (((mem_filter.mp xs).2 v same).symm)

#print axioms proper_hit
end Erdos23AdjacentNine.FullCoreTrace15
