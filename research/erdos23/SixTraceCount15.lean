import SixTraceLabels15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixTraceCount15
open SixClasses15 SixTraceLabels15
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask mask_add FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)

theorem trace_row {x} (xp : x∈repeated G) : trace G M x=trace G M (M.rep (M.label x)) := by
  ext i; rw [seen,seen,←G.mem_neighborFinset,←G.mem_neighborFinset]
  change M.rep i∈N G x ↔ M.rep i∈N G (M.rep (M.label x))
  rw [M.row x xp]

theorem repeated_volume :
    2*edgesOn G (repeated G)=∑ i : Label,size i*weight size (trace G M (M.rep i)) := by
  have vol : (∑ x∈repeated G,(mask G (repeated G) x).card)=2*edgesOn G (repeated G) := FiveHighParts.induced_volume G _
  rw [←vol]
  refine (sum_congr rfl (fun x xm => (neighbour_weight G M x).trans (congrArg (weight size) (trace_row G M xm)))).trans ?_
  exact sum_labels G M (fun i => weight size (trace G M (M.rep i)))

/-- Sum arbitrary column weights over singleton traces. Each column is
the part of its representative's eight-neighbourhood in the singletons. -/
theorem columns {p} (K : Case G p) (w : Label → ℕ) :
    (∑ x∈S G,weight w (trace G M x))=∑ i : Label, w i*(8-weight size (trace G M (M.rep i))) := by
  classical
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  have part := mask_add G (M.rep i) (S G) (repeated G) disjoint_compl_right
  rw [show S G∪repeated G=univ from union_compl _,show mask G univ (M.rep i)=N G (M.rep i) from inter_univ _,
    G.card_neighborFinset_eq_degree,repeated_full G K (M.near i),neighbour_weight G M] at part
  have eq : ((S G).filter fun x => i∈trace G M x)=mask G (S G) (M.rep i) := by
    ext x; simp only [mem_filter,seen,mask,mem_inter,G.mem_neighborFinset,G.adj_comm x (M.rep i),and_comm]
  have card : ((S G).filter fun x => i∈trace G M x).card=8-weight size (trace G M (M.rep i)) := by rw [eq]; omega
  calc
    _ = ∑ x∈(S G).filter (fun x => i∈trace G M x),w i := (sum_filter ..).symm
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card,Nat.mul_comm]; rfl

#print axioms repeated_volume
#print axioms columns
end Erdos23AdjacentNine.SixTraceCount15
