import PairWords15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PairModel15
open PairWords15
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private same_adj from FourCycleExcluded15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Model where
  rep : Lab → V
  idx : V → Lab
  row : ∀ x∈repeated G,N G x=N G (rep (idx x))
  count : ∀ i,((repeated G).filter fun x => idx x=i).card=2
  full : ∀ i,G.degree (rep i)=8
  adj : ∀ i j,G.Adj (rep i) (rep j) ↔ PairWords15.edge i j=true
  eight : (S G).card=8

variable (M : Model G)
noncomputable def trace (x : V) : Trace := univ.filter fun i => G.Adj x (M.rep i)
theorem seen (x : V) (i : Lab) : i∈trace G M x ↔ G.Adj x (M.rep i) := by simp [trace]
theorem raw (x y : V) (hy : y∈repeated G) : M.idx y∈trace G M x ↔ G.Adj x y :=
  (seen G M x _).trans (same_adj G rfl (M.row y hy)).symm

theorem sum_idx (f : Lab → ℕ) : (∑ x∈repeated G,f (M.idx x))=∑ i : Lab,2*f i := by
  rw [←sum_fiberwise (repeated G) M.idx (fun x => f (M.idx x))]
  apply sum_congr rfl; intro i _
  rw [sum_congr rfl (fun x xm => congrArg f (mem_filter.mp xm).2),sum_const,Nat.nsmul_eq_mul,M.count]

theorem valid (tri : G.CliqueFree 3) (x : V) : code (trace G M x)∈alphabet := by
  apply allowed; intro i hi j hj
  apply Bool.eq_false_iff.mpr; intro edge
  exact neighbor_independent G tri x _ _ ((G.mem_neighborFinset _ _).mpr ((seen G M x i).mp hi))
    ((G.mem_neighborFinset _ _).mpr ((seen G M x j).mp hj)) ((M.adj i j).mpr edge)

theorem total : (∑ x∈S G,code (trace G M x))=target := by
  have calcTarget : (∑ i : Lab,digit i*(8-∑ j : Lab,2*(if PairWords15.edge i j then 1 else 0)))=target := by decide +kernel
  rw [←calcTarget]; unfold code; rw [sum_comm]; apply sum_congr rfl; intro i _
  let x := M.rep i
  have inside : (mask G (repeated G) x).card=∑ j : Lab,2*(if PairWords15.edge i j then 1 else 0) := by
    have eq : mask G (repeated G) x=(repeated G).filter fun y => PairWords15.edge i (M.idx y)=true := by
      ext y; simp only [mask,mem_inter,G.mem_neighborFinset,mem_filter]
      constructor
      · rintro ⟨e,h⟩; exact ⟨h,(M.adj i _).mp ((same_adj G rfl (M.row y h)).mp e)⟩
      · rintro ⟨h,e⟩; exact ⟨(same_adj G rfl (M.row y h)).mpr ((M.adj i _).mpr e),h⟩
    rw [eq,←sum_idx G M]; simp
  have part := mask_add G x (S G) (repeated G) disjoint_compl_right
  rw [show S G∪repeated G=univ from union_compl _,show mask G univ x=N G x from inter_univ _,
    G.card_neighborFinset_eq_degree,M.full i,inside] at part
  have eq : (S G).filter (fun v => i∈trace G M v)=mask G (S G) x := by
    ext y; simp only [mem_filter,seen,mask,mem_inter,G.mem_neighborFinset,x,G.adj_comm y (M.rep i),and_comm]
  rw [←sum_filter,eq,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  congr 1; omega

theorem ordered (tri : G.CliqueFree 3) :
    ∃ L∈TraceBags15.bags 8 alphabet target,∃ e : Pos ≃ ↥(S G),
      ∀ i,code (trace G M (e i).val)=entry L i := by
  classical
  let f (x : V) := code (trace G M x)
  let bag := (S G).val.map f
  have n : bag.card=8 := by change ((S G).val.map f).card=8; rw [Multiset.card_map,←Finset.card_def,M.eight]
  have t : bag.sum=target := total G M
  have sub (a) (h : a∈bag) : a∈alphabet := by
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp h; exact valid G M tri x
  obtain ⟨L,lm,eq⟩ := TraceBags15.complete _ _ _ bag alphabet_sorted n t sub
  have length : L.length=8 := by simpa only [Multiset.coe_card] using (congrArg Multiset.card eq).trans n
  have same (k : ℕ) (len : L.length=k) : (List.ofFn fun i : Fin k => L[i.val]?.getD 0)=L := by
    subst k
    exact (congrArg List.ofFn (funext fun i => by simp)).trans (List.ofFn_get L)
  have listed : List.ofFn (entry L)=L := same 8 length
  let F (x : ↥(S G)) := f x.val
  have counts (z : ℕ) : Fintype.card {i // entry L i=z}=Fintype.card {x // F x=z} := by
    let one (a : ℕ) := if a=z then 1 else 0
    have h : ((List.ofFn (entry L)).map one).sum=∑ x∈S G,one (f x) := by
      rw [listed]; change (((L : Multiset ℕ).map one).sum)=_; rw [eq]; simp only [bag,Multiset.map_map]; rfl
    rw [List.map_ofFn,List.sum_ofFn,←Finset.sum_coe_sort (S G)] at h
    simpa only [one,Function.comp_apply,Finset.sum_boole,Nat.cast_id,Fintype.card_subtype,F] using h
  let fibres (z : ℕ) := Fintype.equivOfCardEq (counts z)
  let e := Equiv.ofFiberEquiv fibres
  refine ⟨L,lm,e,fun i => ?_⟩
  have matchAt : f (e i).val=entry L i := (fibres (entry L i) ⟨i,rfl⟩).property
  exact matchAt

#print axioms ordered
end Erdos23AdjacentNine.PairModel15
