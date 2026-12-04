import SixNeighbours22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ShortfallFiveRows22
open FiveTotals16 (edgesOn)
open ExteriorBalance22 (shortfall)
open private mask Independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- With one unit of shortfall, a maximal independent five-set either is
X, or is determined by the unique vertex meeting every edge of Y.
It is then Y without that vertex, or that vertex and its X non-neighbours. -/
theorem shape {B X Y S : Finset V} (dis : Disjoint X Y) (cover : X∪Y=B)
    (xc : X.card=5) (yc : Y.card=6) (ix : Independent G X) (mass : edgesOn G B=22)
    (small : shortfall G B≤1) (sb : S⊆B) (ind : Independent G S) (size : S.card=5)
    (maximal : ∀ I : Finset V,I⊆B → Independent G I → S⊆I → S=I) :
    S=X ∨ ∃ r∈Y,Independent G (Y.erase r) ∧ (S=Y.erase r ∨ S=insert r (X\mask G X r)) := by
  classical
  let P := S∩X
  let Q := S∩Y
  have xb : X⊆B := cover ▸ subset_union_left
  have yb : Y⊆B := cover ▸ subset_union_right
  have cov : P∪Q=S := (inter_union_distrib_left ..).symm.trans (inter_eq_left.mpr (cover.symm ▸ sb))
  have cnt := card_union_of_disjoint (show Disjoint P Q from dis.mono inter_subset_right inter_subset_right)
  rw [cov,size] at cnt
  have px : P⊆X := inter_subset_right
  have qy : Q⊆Y := inter_subset_right
  have loc {i} (h : i∈S) : i∈P ∨ i∈Q := mem_union.mp (cov.symm ▸ h)
  by_cases ep : P=∅
  · have sy : S⊆Y := fun i h => qy ((loc h).resolve_left (fun m => notMem_empty i (ep ▸ m)))
    obtain ⟨r,only⟩ := card_eq_one.mp (show (Y\S).card=1 by rw [card_sdiff_of_subset sy,yc,size])
    have rm := mem_sdiff.mp (only.symm ▸ mem_singleton_self r : r∈Y\S)
    have eq : S=Y.erase r := by
      ext i
      constructor
      · intro h; exact mem_erase.mpr ⟨fun e => rm.2 (e ▸ h),sy h⟩
      · intro m; by_contra no
        exact (mem_erase.mp m).1 (mem_singleton.mp (only ▸ (mem_sdiff.mpr ⟨(mem_erase.mp m).2,no⟩ : i∈Y\S)))
    exact Or.inr ⟨r,rm.1,eq ▸ ind,Or.inl eq⟩
  by_cases eq : Q=∅
  · exact Or.inl (eq_of_subset_of_card_le (fun i h => px ((loc h).resolve_right (fun m => notMem_empty i (eq ▸ m)))) (by omega))
  have pp : 0<P.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ep)
  have qq : 0<Q.card := card_pos.mpr (nonempty_iff_ne_empty.mpr eq)
  have avoid : ∀ i∈P,∀ j∈Q,¬G.Adj i j := fun i h j k => ind i (mem_inter.mp h).1 j (mem_inter.mp k).1
  have budget := ShortfallBudget22.mixed_budget G mass xc dis cover ix px qy
    (fun i h j k => ind i (mem_inter.mp h).1 j (mem_inter.mp k).1) avoid
  have bound := sum_le_sum (s:=P) (fun i im => show (mask G B i).card≤(Y\Q).card from card_le_card (by
    intro j h
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
    have jy := (mem_union.mp (cover.symm ▸ (mem_inter.mp h).2 : j∈X∪Y)).resolve_left (fun jx => ix i (px im) j jx e)
    exact mem_sdiff.mpr ⟨jy,fun k => avoid i im j k e⟩))
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset qy,yc] at bound
  have lo := ShortfallBudget22.lower G (subset_trans px xb)
  have possibilities : Q.card=1 ∧ edgesOn G (Y\Q)=0 := by
    have options : Q.card=1 ∨ Q.card=2 ∨ Q.card=3 ∨ Q.card=4 := by omega
    rcases options with h|h|h|h <;> rw [h,show P.card=5-Q.card by omega,h] at budget bound <;> omega
  obtain ⟨r,only⟩ := card_eq_one.mp possibilities.1
  have ry := qy (only.symm ▸ mem_singleton_self r)
  have rs : r∈S := (mem_inter.mp (only.symm ▸ mem_singleton_self r : r∈Q)).1
  have rem : Y\Q=Y.erase r := by ext; simp [only,and_comm]
  have ic := ShortfallBudget22.independent_of_zero G (rem ▸ possibilities.2)
  refine Or.inr ⟨r,ry,ic,Or.inr (maximal _ (insert_subset (yb ry) (subset_trans sdiff_subset xb)) ?_ ?_)⟩
  · intro i im j jm e
    have off {k} (km : k∈X\mask G X r) : ¬G.Adj r k := fun a =>
      (mem_sdiff.mp km).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,(mem_sdiff.mp km).1⟩)
    rcases mem_insert.mp im with rfl|h <;> rcases mem_insert.mp jm with rfl|k
    · exact G.loopless.irrefl _ e
    · exact off k e
    · exact off h e.symm
    · exact ix i (mem_sdiff.mp h).1 j (mem_sdiff.mp k).1 e
  · intro i h
    rcases loc h with ip|iq
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨px ip,fun k => ind r rs i h ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1)⟩)
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (only ▸ iq)))

#print axioms shape
end Erdos23AdjacentNine.ShortfallFiveRows22
