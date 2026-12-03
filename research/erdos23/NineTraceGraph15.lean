import NinePalette15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.NineTraceGraph15
open PairFrame15
open PairWords15 (Pos Trace code decode entry digit)
open NinePalette15
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private same_adj from FourCycleExcluded15
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Lab ↪ V)

noncomputable def trace (x : V) : Trace := univ.filter fun i => G.Adj x (f i)
omit [Fintype V] in
theorem seen (x : V) (i : Lab) : i∈trace G f x ↔ G.Adj x (f i) := by simp [trace]
variable (M : Frame G f)
theorem raw (x y : V) (hy : y∈repeated G) : M.idx y∈trace G f x ↔ G.Adj x y :=
  (seen G f x _).trans (same_adj G rfl (M.row y hy)).symm
theorem sum_idx (a : Lab → ℕ) : (∑ x∈repeated G,a (M.idx x))=∑ i : Lab,2*a i := by
  rw [←sum_fiberwise (repeated G) M.idx (fun x => a (M.idx x))]
  apply sum_congr rfl; intro i _
  rw [sum_congr rfl (fun x xm => congrArg a (mem_filter.mp xm).2),sum_const,Nat.nsmul_eq_mul,M.count]

variable (k : Fin 5) (adj : ∀ i j,G.Adj (f i) (f j) ↔ edge k i j=true)
include adj
theorem valid (tri : G.CliqueFree 3) (x : V) : code (trace G f x)∈alphabet k := by
  apply allowed; intro i hi j hj
  apply Bool.eq_false_iff.mpr; intro hit
  exact neighbor_independent G tri x _ _ ((G.mem_neighborFinset _ _).mpr ((seen G f x i).mp hi))
    ((G.mem_neighborFinset _ _).mpr ((seen G f x j).mp hj)) ((adj i j).mpr hit)

include M in
theorem total : (∑ x∈S G,code (trace G f x))=target k := by
  have packed : (∑ i : Lab,digit i*(8-2*(univ.filter fun j => edge k i j=true).card))=target k := by
    fin_cases k <;> decide +kernel
  rw [←packed]; unfold code; rw [sum_comm]; apply sum_congr rfl; intro i _
  have allrep : block G M univ=repeated G := by ext; simp [block]
  have inside := mask_size G M univ (f i)
  simp only [allrep,adj] at inside
  have part := mask_add G (f i) (S G) (repeated G) disjoint_compl_right
  rw [show S G∪repeated G=univ from union_compl _,show mask G univ (f i)=N G (f i) from inter_univ _,
    G.card_neighborFinset_eq_degree,M.full _ (M.near i),inside] at part
  have eq : (S G).filter (fun x => i∈trace G f x)=mask G (S G) (f i) := by
    ext y; simp only [mem_filter,seen,mask,mem_inter,G.mem_neighborFinset,G.adj_comm y (f i),and_comm]
  rw [←sum_filter,eq,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  congr 1
  have e := Nat.eq_sub_of_add_eq part.symm
  convert e using 2

include M in
theorem ordered (tri : G.CliqueFree 3) (eight : (S G).card=8) :
    ∃ L∈TraceBags15.bags 8 (alphabet k) (target k),∃ e : Pos ≃ ↥(S G),
      ∀ i,code (trace G f (e i).val)=entry L i := by
  classical
  let value (x : V) := code (trace G f x)
  let bag := (S G).val.map value
  have n : bag.card=8 := by change ((S G).val.map value).card=8; rw [Multiset.card_map,←Finset.card_def,eight]
  have t : bag.sum=target k := total G f M k adj
  have sub (a) (h : a∈bag) : a∈alphabet k := by
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp h; exact valid G f k adj tri x
  obtain ⟨L,lm,eq⟩ := TraceBags15.complete _ _ _ bag (sorted k) n t sub
  have length : L.length=8 := by simpa only [Multiset.coe_card] using (congrArg Multiset.card eq).trans n
  have same (k : ℕ) (len : L.length=k) : (List.ofFn fun i : Fin k => L[i.val]?.getD 0)=L := by
    subst k
    exact (congrArg List.ofFn (funext fun i => by simp)).trans (List.ofFn_get L)
  have listed : List.ofFn (entry L)=L := same 8 length
  let F (x : ↥(S G)) := value x.val
  have counts (z : ℕ) : Fintype.card {i // entry L i=z}=Fintype.card {x // F x=z} := by
    let one (a : ℕ) := if a=z then 1 else 0
    have h : ((List.ofFn (entry L)).map one).sum=∑ x∈S G,one (value x) := by
      rw [listed]; change (((L : Multiset ℕ).map one).sum)=_; rw [eq]; simp only [bag,Multiset.map_map]; rfl
    rw [List.map_ofFn,List.sum_ofFn,←Finset.sum_coe_sort (S G)] at h
    simpa only [one,Function.comp_apply,Finset.sum_boole,Nat.cast_id,Fintype.card_subtype,F] using h
  let fibres (z : ℕ) := Fintype.equivOfCardEq (counts z)
  let e := Equiv.ofFiberEquiv fibres
  refine ⟨L,lm,e,fun i => ?_⟩
  have matchAt : value (e i).val=entry L i := (fibres (entry L i) ⟨i,rfl⟩).property
  exact matchAt

#print axioms ordered
end Erdos23AdjacentNine.NineTraceGraph15
