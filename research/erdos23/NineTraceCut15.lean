import NineTraceGraph15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.NineTraceCut15
open PairFrame15 NineTraceGraph15 NinePalette15
open PairWords15 (Pos decode entry spoke permits Covers inverse)
open RepeatedLayout15 (repeated)
open private S from Deficit85
open private mono loss_on_union neighbor_independent from AdjacentNine
open private same_adj from FourCycleExcluded15
section Partition
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Lab ↪ V) {B : Finset V} (M : FrameOn G f B)
variable (k : Fin 5) (adj : ∀ i j,G.Adj (f i) (f j) ↔ edge k i j=true)
include M adj

/-- Lift the certificate colours to each pair and each residual vertex. -/
theorem lift_on (e : Pos ≃ ↥B) (L : List ℕ)
    (traceAt : ∀ i,trace G f (e i).val=decode (entry L i)) (g : ℕ)
    (upper : ∀ i j,G.Adj (e i).val (e j).val → permits g i j=true) (h s : ℕ) :
    ∃ c : V → Bool,lossOn G univ c≤cost k L h s g := by
  classical
  let P := Bᶜ
  let color (i : Lab) := h.testBit i.val
  let col (i : Pos) := s.testBit i.val
  let c (x : V) := if hx : x∈B then col (e.symm ⟨x,hx⟩) else color (M.idx x)
  have cp {x} (xm : x∈P) : c x=color (M.idx x) := dif_neg (mem_compl.mp xm)
  have cs (i : Pos) : c (e i).val=col i := by
    simp only [c,dif_pos (e i).property]
    exact congrArg col (e.symm_apply_apply i)
  have total (f : V → ℕ) : (∑ x∈B,f x)=∑ i : Pos,f (e i).val := by
    rw [← Finset.sum_coe_sort B f]
    exact (e.sum_comp (fun x : ↥B => f x.val)).symm
  have row (x) : (∑ y∈P,mono G c x y)=spoke (trace G f x) h (c x) := by
    let value (i : Lab) : ℕ := if i∈trace G f x ∧ color i=c x then 1 else 0
    have each (y) (yp : y∈P) : mono G c x y=value (M.idx y) := by
      simp only [mono,value,raw_on G f M x y yp,cp yp,eq_comm (a:=c x)]
    rw [sum_congr rfl each,sum_idx_on G f M value]
    simp only [value,spoke,color,mul_ite,mul_one,mul_zero]
  have inside : lossOn G P c=core k h := by
    unfold lossOn
    rw [sum_congr rfl (fun x (_ : x∈P) => row x)]
    let F (i : Lab) := ∑ j : Lab,if edge k i j && (color i == color j) then 2 else 0
    have same (x) (xm : x∈P) : spoke (trace G f x) h (c x)=F (M.idx x) := by
      unfold spoke F
      apply sum_congr rfl; intro j _
      have hit := (seen G f x j).trans ((same_adj G (M.row x xm) rfl).trans (adj _ _))
      simp only [cp xm,hit,Bool.and_eq_true,beq_iff_eq,color,eq_comm (a:=h.testBit j.val)]
    rw [sum_congr rfl same]
    exact sum_idx_on G f M F
  have joined := loss_on_union G P B disjoint_compl_left c
  have allv : P∪B=univ := by rw [union_comm]; exact union_compl _
  rw [allv,inside,sum_congr rfl (fun x (_ : x∈B) => row x),total] at joined
  simp only [cs,traceAt] at joined
  have inner : lossOn G B c ≤
      ∑ i : Pos,∑ j : Pos,if permits g i j && (col i == col j) then 1 else 0 := by
    unfold lossOn; rw [total]
    apply sum_le_sum; intro i _; rw [total]
    apply sum_le_sum; intro j _
    by_cases edge : G.Adj (e i).val (e j).val
    · simp [mono,edge,cs,upper i j edge]
    · simp [mono,edge]
  refine ⟨c,?_⟩
  change lossOn G univ c≤core k h+2*∑ i : Pos,spoke (decode (entry L i)) h (col i)+
    ∑ i : Pos,∑ j : Pos,if permits g i j && (col i == col j) then 1 else 0
  omega

theorem model_cut_on (tri : G.CliqueFree 3) (eight : B.card=8)
    (table : ∀ L∈TraceBags15.bags 8 (alphabet k) (target k),Good k L) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  obtain ⟨L,lm,e,hcode⟩ := ordered_on G f M k adj tri eight
  have traceAt (i) : trace G f (e i).val=decode (entry L i) :=
    (inverse _).symm.trans (congrArg decode (hcode i))
  obtain ⟨g,h,s,start,ok⟩ := table L lm
  let A := G.comap (fun i : Pos => (e i).val)
  have cov : Covers A g := by
    intro x y xy
    apply start x y xy.ne
    rw [←hcode x,←hcode y]
    apply disj k _ (valid G f k adj tri _) _ (valid G f k adj tri _)
    simp only [inverse]
    apply Finset.disjoint_left.mpr; intro j jx jy
    exact neighbor_independent G tri (f j) _ _
      ((G.mem_neighborFinset _ _).mpr ((seen G f _ _).mp jx).symm)
      ((G.mem_neighborFinset _ _).mpr ((seen G f _ _).mp jy).symm) xy
  obtain ⟨c,bound⟩ := lift_on G f M k adj e L traceAt g cov h s
  exact ⟨c,bound.trans ok⟩

end Partition

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Lab ↪ V) (M : Frame G f)
variable (k : Fin 5) (adj : ∀ i j,G.Adj (f i) (f j) ↔ edge k i j=true)
include M adj

/-- Lift the certificate colours to each pair and each individual singleton. -/
theorem lift (e : Pos ≃ ↥(S G)) (L : List ℕ)
    (traceAt : ∀ i,trace G f (e i).val=decode (entry L i)) (g : ℕ)
    (upper : ∀ i j,G.Adj (e i).val (e j).val → permits g i j=true) (h s : ℕ) :
    ∃ c : V → Bool,lossOn G univ c≤cost k L h s g :=
  lift_on G f (M.onPairs G) k adj e L traceAt g upper h s

theorem model_cut (tri : G.CliqueFree 3) (eight : (S G).card=8)
    (table : ∀ L∈TraceBags15.bags 8 (alphabet k) (target k),Good k L) : ∃ c : V → Bool,lossOn G univ c≤34 :=
  model_cut_on G f (M.onPairs G) k adj tri eight table

#print axioms model_cut_on
#print axioms model_cut
end Erdos23AdjacentNine.NineTraceCut15
