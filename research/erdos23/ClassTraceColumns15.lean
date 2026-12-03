import PentagonTraceCodes15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ClassTraceColumns15
open SixTraceLabels15
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private mask mask_add from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)

/-- The column at each representative consists of its singleton neighbours;
the other neighbours are counted with the sizes of the repeated classes. -/
theorem columns (w : Label → ℕ) :
    (∑ x∈S G,weight w (trace G M x))=
      ∑ i : Label, w i*(G.degree (M.rep i)-weight size (trace G M (M.rep i))) := by
  classical
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  have part := mask_add G (M.rep i) (S G) (repeated G) disjoint_compl_right
  rw [show S G∪repeated G=univ from union_compl _,show mask G univ (M.rep i)=N G (M.rep i) from inter_univ _,
    G.card_neighborFinset_eq_degree,neighbour_weight G M] at part
  have eq : ((S G).filter fun x => i∈trace G M x)=mask G (S G) (M.rep i) := by
    ext x; simp only [mem_filter,seen,mask,mem_inter,G.mem_neighborFinset,G.adj_comm x (M.rep i),and_comm]
  have card : ((S G).filter fun x => i∈trace G M x).card=G.degree (M.rep i)-weight size (trace G M (M.rep i)) := by rw [eq]; omega
  calc
    _ = ∑ x∈(S G).filter (fun x => i∈trace G M x),w i := (sum_filter ..).symm
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card,Nat.mul_comm]; rfl

#print axioms columns
end Erdos23AdjacentNine.ClassTraceColumns15
