import ArmsLedger15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ArmTraceLabels15
open private mask neighbor_independent from AdjacentNine
open private N from Deficit85
abbrev I := Fin 6
def template (r : I) : Finset (Fin 3) := ![∅,{0},{1},{2},{0,2},{1,2}] r
private theorem coverage : ∀ s : Finset (Fin 3),¬(0∈s ∧ 1∈s) → ∃ r,s=template r := by decide +kernel

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Label an edge of the residual set 0,1. Every vertex then has one
of six possible residual traces. -/
theorem labels (tri : G.CliqueFree 3) (D : Finset V) (dc : D.card=3)
    (edge : ∃ i∈D,∃ j∈D,G.Adj i j) :
    ∃ (f : Fin 3 ↪ V) (label : V → I),∀ x,mask G D x=(template (label x)).map f := by
  classical
  obtain ⟨i,im,j,jm,ij⟩ := edge
  have ne := ij.ne
  have sub : {i,j}⊆D := insert_subset im (singleton_subset_iff.mpr jm)
  have one : (D\{i,j}).card=1 := by rw [card_sdiff_of_subset sub,dc,card_pair ne]
  obtain ⟨k,only⟩ := card_eq_one.mp one
  obtain ⟨km,off⟩ := mem_sdiff.mp (only.symm ▸ mem_singleton_self k : k∈D\{i,j})
  have ki : k≠i := fun h => off (mem_insert.mpr (Or.inl h))
  have kj : k≠j := fun h => off (mem_insert_of_mem (mem_singleton.mpr h))
  let f : Fin 3 ↪ V := ⟨![i,j,k],by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [ne,ne.symm,ki,ki.symm,kj,kj.symm]⟩
  have cover : univ.map f=D := by
    apply eq_of_subset_of_card_le
    · intro v vm
      obtain ⟨n,_,rfl⟩ := mem_map.mp vm
      fin_cases n <;> first | exact im | exact jm | exact km
    · rw [card_map,card_univ,Fintype.card_fin,dc]
  let trace := fun x => univ.filter (fun n => G.Adj x (f n))
  have actual (x) : (trace x).map f=mask G D x := by
    ext v; constructor
    · intro h
      obtain ⟨n,m,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp m).2,cover ▸ mem_map.mpr ⟨n,mem_univ _,rfl⟩⟩
    · intro h
      obtain ⟨xv,vd⟩ := mem_inter.mp h
      obtain ⟨n,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
      exact mem_map.mpr ⟨n,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp xv⟩,rfl⟩
  have existsLabel (x) : ∃ r,trace x=template r := coverage _ (fun h =>
    neighbor_independent G tri x i j ((G.mem_neighborFinset _ _).mpr (mem_filter.mp h.1).2)
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp h.2).2) ij)
  choose label spec using existsLabel
  exact ⟨f,label,fun x => (actual x).symm.trans (congrArg (Finset.map f) (spec x))⟩

#print axioms labels
end Erdos23AdjacentNine.ArmTraceLabels15
