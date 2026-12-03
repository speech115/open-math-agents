import NumberedTrace15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.PositionCut15
open SixTraceLabels15 SixTraceColour15 SixTraceBound15
open PentagonTraceCodes15 (side decode)
open NumberedTrace15 (entry)
abbrev Pos := Fin 9

/-- Lexicographic index in the 36 pairs (0,1), ..., (7,8). The diagonal
is ignored by permits. -/
def key (i j : Pos) :=
  let a := min i.val j.val
  let b := max i.val j.val
  a*(17-a)/2+b-a-1

def permits (g : ℕ) (i j : Pos) := decide (i≠j) && g.testBit (key i j)

def cost (r : Label → Trace) (b : Label) (L : List ℕ) (core single g : ℕ) : ℕ :=
  coreLoss r (side b core) +
    2*∑ i : Pos,pay (side b core) (single.testBit i.val) (decode b (entry L i)) +
    ∑ i : Pos,∑ j : Pos,if permits g i j && (single.testBit i.val == single.testBit j.val) then 1 else 0

open scoped Classical
open RepeatedLayout15 (repeated)
open private S from Deficit85
open private mono loss_on_union from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)

/-- A colouring of the numbered singletons need not factor through their traces. -/
theorem lift (e : Pos ≃ ↥(S G)) (b : Label) (r : Label → Trace)
    (rows : ∀ i,trace G M (M.rep i)=r i) (L : List ℕ)
    (traceAt : ∀ i,trace G M (e i).val=decode b (entry L i)) (g : ℕ)
    (upper : ∀ i j,G.Adj (e i).val (e j).val → permits g i j=true) (core single : ℕ) :
    ∃ c : V → Bool,lossOn G univ c≤cost r b L core single g := by
  classical
  let P := repeated G
  let col (i : Pos) := single.testBit i.val
  let paint := side b core
  let c (x : V) := if h : x∈S G then col (e.symm ⟨x,h⟩) else paint (M.label x)
  have cp {x} (xm : x∈P) : c x=paint (M.label x) := dif_neg (mem_compl.mp xm)
  have cs (i : Pos) : c (e i).val=col i := by
    simp only [c,dif_pos (e i).property]
    exact congrArg col (e.symm_apply_apply i)
  have total (f : V → ℕ) : (∑ x∈S G,f x)=∑ i : Pos,f (e i).val := by
    rw [← Finset.sum_coe_sort (S G) f]
    exact (e.sum_comp (fun x : ↥(S G) => f x.val)).symm
  have row (x) : (∑ y∈P,mono G c x y)=pay paint (c x) (trace G M x) := by
    let f (i : Label) : ℕ := if i∈trace G M x ∧ c x=paint i then 1 else 0
    have each (y) (yp : y∈P) : mono G c x y=f (M.label y) := by
      simp only [mono,f,raw_seen G M x y yp,cp yp]
    rw [sum_congr rfl each,sum_labels G M f]
    simp only [f,pay,mul_ite,mul_one,mul_zero]
  have inside : lossOn G P c=coreLoss r paint := by
    unfold lossOn
    rw [sum_congr rfl (fun x (_ : x∈P) => row x)]
    have same (x) (xm : x∈P) : pay paint (c x) (trace G M x)=pay paint (paint (M.label x)) (r (M.label x)) := by
      rw [cp xm,SixTraceCount15.trace_row G M xm,rows]
    rw [sum_congr rfl same]
    exact sum_labels G M (fun i => pay paint (paint i) (r i))
  have joined := loss_on_union G P (S G) disjoint_compl_left c
  have allv : P∪S G=univ := by rw [union_comm]; exact union_compl _
  rw [allv,inside,sum_congr rfl (fun x (_ : x∈S G) => row x),total] at joined
  simp only [cs,traceAt] at joined
  have inner : lossOn G (S G) c ≤
      ∑ i : Pos,∑ j : Pos,if permits g i j && (col i == col j) then 1 else 0 := by
    unfold lossOn; rw [total]
    apply sum_le_sum; intro i _; rw [total]
    apply sum_le_sum; intro j _
    by_cases edge : G.Adj (e i).val (e j).val
    · simp [mono,edge,cs,upper i j edge]
    · simp [mono,edge]
  refine ⟨c,?_⟩
  change lossOn G univ c≤coreLoss r paint+
    2*∑ i : Pos,pay paint (col i) (decode b (entry L i))+
    ∑ i : Pos,∑ j : Pos,if permits g i j && (col i == col j) then 1 else 0
  omega

#print axioms lift
end Erdos23AdjacentNine.PositionCut15
