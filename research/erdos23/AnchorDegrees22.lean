import ShoreFrontier22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.AnchorDegrees22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open TwentyThreeShores85 (Shores swap)
open ExteriorRowMove85 (fiber)
open private mask Independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At contacts (2,3), the Y endpoint has a single neighbour on A.
All four other vertices on its shore must attain the degree cap. -/
theorem full_shore {A B X Y : Finset V} {z s} (tri : G.CliqueFree 3)
    (F : Frame G A B) (L : Shores G B X Y z) (ia : Independent G A)
    (cap : ∀ x,G.degree x≤8) (floor : ∀ x,6≤G.degree x)
    (dom : SingleContact23.Dominates G A B) (mass : edgesOn G B=22)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (sy : s∈Y) (anchor : mask G B s=X) (u : (mask G X z).card=2) (v : (mask G Y z).card=3) :
    (fiber G A B Y).card=1 ∧ G.degree s=6 ∧ ∀ y∈Y.erase s,G.degree y=8 := by
  classical
  let R := fiber G A B Y
  have impossible : fiber G A B (ContactLedger22.withZ G Y z)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w h
    obtain ⟨wa,row⟩ := mem_filter.mp h
    have n := ((ContactLedger22.rows G F cap mass).2 w wa).1
    have zy : z∉Y\mask G Y z := fun k => L.out (mem_union_right _ (mem_sdiff.mp k).1)
    rw [row,ContactLedger22.withZ,card_insert_of_notMem zy,card_sdiff_of_subset (show mask G Y z⊆Y from inter_subset_right),L.ys,v] at n
    omega
  have inc := ContactLedger22.anchor_rows G tri (swap G L) dom anchor
  rw [impossible,union_empty] at inc
  have lim := card_le_card inc
  have yb : Y⊆B := L.cover ▸ subset_trans subset_union_right subset_union_left
  have degree := F.degreeB s (yb sy)
  rw [anchor,L.xs] at degree
  have total := (ContactLedger22.budget G F (swap G L) ia cap mass bad).2
  rw [u] at total
  have eq := sum_erase_add Y (fun x => G.degree x) sy
  have hi := sum_le_sum (s:=Y.erase s) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem sy,L.ys] at hi
  have lo := floor s
  refine ⟨by omega,by omega,?_⟩
  apply (sum_eq_sum_iff_of_le (s:=Y.erase s) (fun x (_ : x∈Y.erase s) => cap x)).mp
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem sy,L.ys]
  omega

/-- A vertex on Y has precisely its adjacent X vertices in its exterior
row, with z added exactly when it is marked. -/
theorem row {B X Y : Finset V} {z y} (L : Shores G B X Y z) (hy : y∈Y) :
    mask G B y=(X.filter fun i => G.Adj i y)∪(if G.Adj y z then {z} else ∅) := by
  classical
  ext x
  have xx : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  have zb : z∈B := L.cover ▸ mem_union_right _ (mem_singleton_self _)
  simp only [mask,mem_inter,SimpleGraph.mem_neighborFinset,mem_union,mem_filter]
  constructor
  · rintro ⟨e,xb⟩
    rcases mem_union.mp (L.cover.symm ▸ xb) with xy|zz
    · rcases mem_union.mp xy with h|h
      · exact Or.inl ⟨h,e.symm⟩
      · exact (L.iy y hy x h e).elim
    · obtain rfl := mem_singleton.mp zz
      exact Or.inr (by simp [e])
  · rintro (⟨h,e⟩|h)
    · exact ⟨e.symm,xx h⟩
    · split at h
      next e => obtain rfl := mem_singleton.mp h; exact ⟨e,zb⟩
      next => exact (notMem_empty _ h).elim

#print axioms full_shore
#print axioms row
end Erdos23AdjacentNine.AnchorDegrees22
