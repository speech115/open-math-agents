import TripleModel14
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TripleTrace14
open SingleTripleFrame14 TripleModel14
open FourWingPalette14 (Pos entry)
open FourWingTrace14 (trace seen sum_idx)
open PairWords15 (digit code)
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private same_adj from FourCycleExcluded15
variable (P : TripleModel14.Palette)
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Lab → V) (M : Frame G f)
variable (adj : ∀ i j,G.Adj (f i) (f j) ↔ TripleModel14.edge P i j=true)
include adj
theorem valid (tri : G.CliqueFree 3) (x : V) : code (trace G f x)∈P.alphabet := by
  apply P.allowed; intro i hi j hj
  apply Bool.eq_false_iff.mpr; intro hit
  exact neighbor_independent G tri x _ _ ((G.mem_neighborFinset _ _).mpr ((seen G f x i).mp hi))
    ((G.mem_neighborFinset _ _).mpr ((seen G f x j).mp hj)) ((adj i j).mpr hit)

include M in
theorem total : (∑ x∈S G,code (trace G f x))=P.target := by
  have packed : (∑ i : Lab,digit i*(8-∑ j : Lab,if TripleModel14.edge P i j then weight j else 0))=P.target := P.packed
  rw [←packed]; unfold code; rw [sum_comm]; apply sum_congr rfl; intro i _
  have inside : (mask G (repeated G) (f i)).card=∑ j : Lab,if TripleModel14.edge P i j then weight j else 0 := by
    have tally := sum_idx G f M (fun j => if G.Adj (f i) (f j) then 1 else 0)
    have eq : (repeated G).filter (fun x => G.Adj (f i) (f (M.idx x)))=mask G (repeated G) (f i) := by
      ext x; simp only [mem_filter,mask,mem_inter,G.mem_neighborFinset]
      exact ⟨fun ⟨h,e⟩ => ⟨(same_adj G rfl (M.row x h)).mpr e,h⟩,
        fun ⟨e,h⟩ => ⟨h,(same_adj G rfl (M.row x h)).mp e⟩⟩
    simp only [sum_boole,Nat.cast_id,eq] at tally
    simpa only [mul_ite,mul_one,mul_zero,adj] using tally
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
theorem ordered (tri : G.CliqueFree 3) (seven : (S G).card=7) :
    ∃ L∈TraceBags15.bags 7 P.alphabet P.target,∃ e : Pos ≃ ↥(S G),
      ∀ i,code (trace G f (e i).val)=entry L i := by
  classical
  let value (x : V) := code (trace G f x)
  let bag := (S G).val.map value
  have n : bag.card=7 := by change ((S G).val.map value).card=7; rw [Multiset.card_map,←Finset.card_def,seven]
  have t : bag.sum=P.target := total P G f M adj
  have sub (a) (h : a∈bag) : a∈P.alphabet := by
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp h; exact valid P G f adj tri x
  obtain ⟨L,lm,eq⟩ := TraceBags15.complete _ _ _ bag P.sorted n t sub
  have length : L.length=7 := by simpa only [Multiset.coe_card] using (congrArg Multiset.card eq).trans n
  have same (k : ℕ) (len : L.length=k) : (List.ofFn fun i : Fin k => L[i.val]?.getD 0)=L := by
    subst k
    exact (congrArg List.ofFn (funext fun i => by simp)).trans (List.ofFn_get L)
  have listed : List.ofFn (entry L)=L := same 7 length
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
end Erdos23AdjacentNine.TripleTrace14
