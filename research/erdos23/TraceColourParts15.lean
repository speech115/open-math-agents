import HexagonCut15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TraceColourParts15
open SixTraceLabels15 SixTraceColour15
open RepeatedLayout15 (repeated)
open private S from Deficit85
open private mono loss_on_union from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)

theorem parts (side : Label → Bool) (pick : Trace → Bool) :
    ∃ c : V → Bool,(∀ x ∈ S G,c x=pick (trace G M x)) ∧ lossOn G univ c=
      (∑ i : Label,size i*pay side (side i) (trace G M (M.rep i)))+
      lossOn G (S G) c+2*∑ x∈S G,pay side (pick (trace G M x)) (trace G M x) := by

  classical
  let P := repeated G
  let c (x) := if x∈P then side (M.label x) else pick (trace G M x)
  have cp {x} (xm : x∈P) : c x=side (M.label x) := if_pos xm
  have cs {x} (xm : x∈S G) : c x=pick (trace G M x) := if_neg (fun m => mem_compl.mp m xm)
  have row (x) : (∑ y∈P,mono G c x y)=pay side (c x) (trace G M x) := by
    let f (i : Label) : ℕ := if i∈trace G M x ∧ c x=side i then 1 else 0
    have each (y) (yp : y∈P) : mono G c x y=f (M.label y) := by
      simp only [mono,f,raw_seen G M x y yp,cp yp]
    rw [sum_congr rfl each,sum_labels G M f]
    simp only [f,pay,mul_ite,mul_one,mul_zero]
  have core : lossOn G P c=∑ i : Label,size i*pay side (side i) (trace G M (M.rep i)) := by
    unfold lossOn
    rw [sum_congr rfl (fun x (_ : x∈P) => row x)]
    refine (sum_congr rfl (fun x (xm : x∈P) =>
      (show pay side (c x) (trace G M x)=pay side (side (M.label x)) (trace G M (M.rep (M.label x))) by
        rw [cp xm,SixTraceCount15.trace_row G M xm]))).trans ?_
    exact sum_labels G M (fun i => pay side (side i) (trace G M (M.rep i)))
  have joined := loss_on_union G P (S G) disjoint_compl_left c
  have allv : P∪S G=univ := by rw [union_comm]; exact union_compl _
  have outer (x) (xm : x∈S G) : (∑ y∈P,mono G c x y)=pay side (pick (trace G M x)) (trace G M x) := by
    rw [row,cs xm]
  rw [allv,core,sum_congr rfl outer] at joined
  exact ⟨c,fun _ h => cs h,joined⟩

#print axioms parts
end Erdos23AdjacentNine.TraceColourParts15
