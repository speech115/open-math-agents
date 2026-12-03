import SixTraceColour15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.SixTraceBound15
open SixTraceLabels15 SixTraceColour15
def quiet (r : Label → Trace) (t : Trace) : Prop := ∀ i∈t,∀ j∈t,j∉r i
instance (r : Label → Trace) (t : Trace) : Decidable (quiet r t) := by unfold quiet; infer_instance

def columns (r : Label → Trace) (w : Label → ℕ) := ∑ i : Label,w i*(8-weight size (r i))
def coreLoss (r : Label → Trace) (side : Label → Bool) := ∑ i : Label,size i*pay side (side i) (r i)
def volume (r : Label → Trace) := ∑ i : Label,size i*weight size (r i)

open scoped Classical
open SixClasses15
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : Case G p) (M : Labels G)
include K

/-- A local bound on the cost of an independent trace gives a global cut
bound by summing its label weights over the nine singleton vertices. -/
theorem certificate (r : Label → Trace) (rows : ∀ i,trace G M (M.rep i)=r i)
    (side : Label → Bool) (pick : Trace → Bool) (w : Label → ℕ) (B : ℕ)
    (localBound : ∀ t,quiet r t → pay side (pick t) t+weight w t≤B)
    (arithmetic : coreLoss r side+volume r+18*B≤72+2*columns r w) : False := by
  classical
  have free (x) : quiet r (trace G M x) := by
    intro i im j jm edge
    rw [←rows i] at edge
    exact neighbor_independent G K.sat.prop x _ _ ((G.mem_neighborFinset _ _).mpr ((seen G M x i).mp im))
      ((G.mem_neighborFinset _ _).mpr ((seen G M x j).mp jm)) ((seen G M _ _).mp edge)
  have total := sum_le_sum (s:=S G) (fun x _ => localBound (trace G M x) (free x))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,(counts G K).2.1,SixTraceCount15.columns G M K w] at total
  simp only [rows] at total
  change (∑ x∈S G,pay side (pick (trace G M x)) (trace G M x))+columns r w≤9*B at total
  obtain ⟨c,h⟩ := lift G M side pick
  simp only [rows] at h
  change lossOn G univ c≤coreLoss r side+2*edgesOn G (S G)+2*∑ x∈S G,pay side (pick (trace G M x)) (trace G M x) at h
  have inner := SixTraceCount15.repeated_volume G M
  simp only [rows] at inner
  change 2*edgesOn G (repeated G)=volume r at inner
  have bal := SixWeightedCount15.singleton_balance G K
  exact K.bad ⟨c,by omega⟩

#print axioms certificate
end Erdos23AdjacentNine.SixTraceBound15
