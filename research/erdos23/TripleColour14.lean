import TripleTrace14
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TripleColour14
open SingleTripleFrame14 TripleTrace14 TripleModel14
open FourWingTrace14 (raw trace seen sum_idx)
open FourWingPalette14 (Pos entry permits spoke Covers)
open PairWords15 (decode inverse)
open RepeatedLayout15 (repeated)
open private S from Deficit85
open private mono loss_on_union neighbor_independent from AdjacentNine
open private same_adj from FourCycleExcluded15
variable (P : TripleModel14.Palette)
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Lab → V) (M : Frame G f)
variable (adj : ∀ i j,G.Adj (f i) (f j) ↔ TripleModel14.edge P i j=true)
include M adj

/-- Lift the certificate colours to the triple, the six pairs and each singleton. -/
theorem lift (e : Pos ≃ ↥(S G)) (L : List ℕ)
    (traceAt : ∀ i,trace G f (e i).val=decode (entry L i)) (g : ℕ)
    (upper : ∀ i j,G.Adj (e i).val (e j).val → permits g i j=true) (h s : ℕ) :
    ∃ c : V → Bool,lossOn G univ c≤cost P L h s g := by
  classical
  let rep := repeated G
  let color (i : Lab) := h.testBit i.val
  let col (i : Pos) := s.testBit i.val
  let c (x : V) := if hx : x∈S G then col (e.symm ⟨x,hx⟩) else color (M.idx x)
  have cp {x} (xm : x∈rep) : c x=color (M.idx x) := dif_neg (mem_compl.mp xm)
  have cs (i : Pos) : c (e i).val=col i := by
    simp only [c,dif_pos (e i).property]
    exact congrArg col (e.symm_apply_apply i)
  have total (f : V → ℕ) : (∑ x∈S G,f x)=∑ i : Pos,f (e i).val := by
    rw [← Finset.sum_coe_sort (S G) f]
    exact (e.sum_comp (fun x : ↥(S G) => f x.val)).symm
  have row (x) : (∑ y∈rep,mono G c x y)=spoke (trace G f x) h (c x) := by
    let value (i : Lab) : ℕ := if i∈trace G f x ∧ color i=c x then 1 else 0
    have each (y) (yp : y∈rep) : mono G c x y=value (M.idx y) := by
      simp only [mono,value,raw G f M x y yp,cp yp,eq_comm (a:=c x)]
    rw [sum_congr rfl each,sum_idx G f M value]
    simp only [value,spoke,color,mul_ite,mul_one,mul_zero]
  have inside : lossOn G rep c=core P h := by
    unfold lossOn
    rw [sum_congr rfl (fun x (_ : x∈rep) => row x)]
    let F (i : Lab) := ∑ j : Lab,if TripleModel14.edge P i j && (color i == color j) then weight j else 0
    have same (x) (xm : x∈rep) : spoke (trace G f x) h (c x)=F (M.idx x) := by
      unfold spoke F
      apply sum_congr rfl; intro j _
      have hit := (seen G f x j).trans ((same_adj G (M.row x xm) rfl).trans (adj _ _))
      simp only [cp xm,hit,Bool.and_eq_true,beq_iff_eq,color,eq_comm (a:=h.testBit j.val)]
    rw [sum_congr rfl same]
    exact sum_idx G f M F
  have joined := loss_on_union G rep (S G) disjoint_compl_left c
  have allv : rep∪S G=univ := by rw [union_comm]; exact union_compl _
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
  change lossOn G univ c≤core P h+2*∑ i : Pos,spoke (decode (entry L i)) h (col i)+
    ∑ i : Pos,∑ j : Pos,if permits g i j && (col i == col j) then 1 else 0
  omega

theorem model_cut (tri : G.CliqueFree 3) (seven : (S G).card=7)
    (table : ∀ L∈TraceBags15.bags 7 P.alphabet P.target,Good P L) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  obtain ⟨L,lm,e,hcode⟩ := ordered P G f M adj tri seven
  have traceAt (i) : trace G f (e i).val=decode (entry L i) :=
    (inverse _).symm.trans (congrArg decode (hcode i))
  obtain ⟨g,start,cert⟩ := table L lm
  let A := G.comap (fun i : Pos => (e i).val)
  have cov : Covers A g := by
    intro x y xy
    apply start x y xy.ne
    rw [←hcode x,←hcode y]
    apply P.disj _ (valid P G f adj tri _) _ (valid P G f adj tri _)
    simp only [inverse]
    apply Finset.disjoint_left.mpr; intro j jx jy
    exact neighbor_independent G tri (f j) _ _
      ((G.mem_neighborFinset _ _).mpr ((seen G f _ _).mp jx).symm)
      ((G.mem_neighborFinset _ _).mpr ((seen G f _ _).mp jy).symm) xy
  have ht : A.CliqueFree 3 := by
    intro s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr (show G.Adj (e x).val (e y).val ∧
      G.Adj (e x).val (e z).val ∧ G.Adj (e y).val (e z).val from ⟨xy,xz,yz⟩))
  obtain ⟨v,h,s,upper,ok⟩ := cert A ht cov
  obtain ⟨c,bound⟩ := lift P G f M adj e L traceAt v upper h s
  exact ⟨c,bound.trans ok⟩

#print axioms model_cut
end Erdos23AdjacentNine.TripleColour14
