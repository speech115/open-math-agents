import TwoFivesPullback22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesMatrix22
open TwoFivesPullback22 (ix graph row)
open TwinRegion85 (twins)
open private N from Deficit85
open private neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V]

def ax (s : Fin 8) : Fin 22 := ⟨11+s.val,by omega⟩

/-- Rebuild the full adjacency relation from one exterior and eight rows on it. -/
def matrix (K : SimpleGraph (Fin 11)) (R : Fin 8 → Finset (Fin 11)) (u v : Fin 22) : Prop :=
  (∃ i j,ix i=u ∧ ix j=v ∧ K.Adj i j) ∨
  (∃ i s,((ix i=u ∧ ax s=v) ∨ (ix i=v ∧ ax s=u)) ∧ i∈R s) ∨
  ((11≤u.val ∧ u.val<19) ∧ 19≤v.val) ∨ ((11≤v.val ∧ v.val<19) ∧ 19≤u.val)

private theorem parts (k : Fin 22) : (∃ i,ix i=k) ∨ (∃ s,ax s=k) ∨ 19≤k.val := by
  by_cases lo : k.val<11
  · exact Or.inl ⟨⟨k.val,lo⟩,rfl⟩
  by_cases mid : k.val<19
  · exact Or.inr (Or.inl ⟨⟨k.val-11,by omega⟩,Fin.ext (by dsimp [ax]; omega)⟩)
  · exact Or.inr (Or.inr (by omega))

theorem reconstruct (G : SimpleGraph V) (tri : G.CliqueFree 3) {a : V} (e : Fin 22 ≃ V)
    (atA : ∀ k : Fin 22,e k∈N G a ↔ 11≤k.val ∧ k.val<19)
    (atT : ∀ k : Fin 22,e k∈twins G a ↔ 19≤k.val) (u v : Fin 22) :
    G.Adj (e u) (e v) ↔ matrix (graph G e) (fun s => row G e (e (ax s))) u v := by
  classical
  have inA (s : Fin 8) : 11≤(ax s).val ∧ (ax s).val<19 := by dsimp [ax]; omega
  have rowT {t k : Fin 22} (ht : 19≤t.val) : G.Adj (e t) (e k) ↔ 11≤k.val ∧ k.val<19 := by
    have z := (mem_filter.mp ((atT t).mpr ht)).2
    change G.neighborFinset (e t)=N G a at z
    rw [←G.mem_neighborFinset,z]
    exact atA k
  constructor
  · intro adj
    rcases parts u with ⟨i,rfl⟩|⟨s,rfl⟩|t
    · rcases parts v with ⟨j,rfl⟩|⟨r,rfl⟩|vT
      · exact Or.inl ⟨i,j,rfl,rfl,adj⟩
      · exact Or.inr (Or.inl ⟨i,r,Or.inl ⟨rfl,rfl⟩,mem_filter.mpr ⟨mem_univ _,adj.symm⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨(rowT vT).mp adj.symm,vT⟩))
    · rcases parts v with ⟨j,rfl⟩|⟨r,rfl⟩|vT
      · exact Or.inr (Or.inl ⟨j,s,Or.inr ⟨rfl,rfl⟩,mem_filter.mpr ⟨mem_univ _,adj⟩⟩)
      · exact False.elim (neighbor_independent G tri a _ _ ((atA _).mpr (inA s)) ((atA _).mpr (inA r)) adj)
      · exact Or.inr (Or.inr (Or.inl ⟨inA s,vT⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(rowT t).mp adj,t⟩))
  · rintro (⟨i,j,rfl,rfl,h⟩|⟨i,s,h,m⟩|⟨um,vt⟩|⟨vm,ut⟩)
    · exact h
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ((mem_filter.mp m).2 : G.Adj (e (ax s)) (e (ix i))).symm
      · exact (mem_filter.mp m).2
    · exact ((rowT vt).mpr um).symm
    · exact (rowT ut).mpr vm

#print axioms reconstruct
end Erdos23AdjacentNine.TwoFivesMatrix22
