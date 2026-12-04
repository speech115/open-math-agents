import OneTwoAnchor22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThinFour22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open TwentyThreeShores85 (Shores)
open private mask Independent from AdjacentNine
open private holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Exact loss of moving all X vertices except x, expressed using the
degree sum of the four moved vertices and the exterior degree of x. -/
theorem erase_cost {A B X Y : Finset V} {z x} (F : Frame G A B) (L : Shores G B X Y z)
    (xx : x∈X) (mass : edgesOn G B=22) :
    ∃ c : V → Bool,lossOn G univ c+44 =
      2*(∑ i∈X.erase x,G.degree i)+4*((mask G Y z).card+(mask G B x).card) := by
  classical
  have xb : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  have sub : X.erase x⊆B := subset_trans (erase_subset ..) xb
  have ind : Independent G (X.erase x) := fun i h j k => L.ix i (erase_subset _ _ h) j (erase_subset _ _ k)
  have vol := FiveSets23.independent_volume G B X xb L.ix
  have rest := FiveSets23.independent_volume G B (X.erase x) sub ind
  have eq := sum_erase_add X (fun i => (mask G B i).card) xx
  rw [TwentyThreeShores85.off G L] at vol
  have off : edgesOn G (B\X.erase x)=(mask G Y z).card+(mask G B x).card := by omega
  have cut := TripleExteriorFrame85.shore_exact G F (X.erase x) sub ind
  rw [mass,off] at cut
  exact ⟨_,cut⟩

omit [Fintype V] in
/-- With a thin vertex x marked by z, each full row meeting another
X vertex avoids Y if at most two missing crossing pairs occur off x. -/
theorem no_mixed {B X Y : Finset V} {z x} (L : Shores G B X Y z)
    (marked : G.Adj z x) (few : ((holes G X Y).filter fun e => e.1≠x).card≤2)
    {S : Finset V} (sb : S⊆B) (ind : Independent G S) (size : S.card=5)
    (hx : (S∩X.erase x).Nonempty) : Disjoint S Y := by
  classical
  apply Finset.disjoint_left.mpr
  intro y ys yy
  let P := S∩X.erase x
  let Q := S∩Y
  have pq : P ×ˢ Q ⊆ (holes G X Y).filter fun e => e.1≠x := by
    rintro ⟨i,j⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨im,ie⟩ := mem_inter.mp a
    obtain ⟨ne,ix⟩ := mem_erase.mp ie
    obtain ⟨jm,jy⟩ := mem_inter.mp b
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ix,jy⟩,ind i im j jm⟩,ne⟩
  have bound := (card_le_card pq).trans few
  rw [card_product] at bound
  have p : 0<P.card := card_pos.mpr hx
  have q : 0<Q.card := card_pos.mpr ⟨y,mem_inter.mpr ⟨ys,yy⟩⟩
  have small : P.card+Q.card≤3 := by
    have lo := Nat.mul_le_mul_left P.card q
    have bp : P.card≤2 := by omega
    interval_cases n : P.card <;> simp_all <;> omega
  let w := if z∈S then z else x
  have inc : S⊆insert w (P∪Q) := by
    intro i h
    have ib := sb h
    rw [←L.cover,mem_union,mem_union,mem_singleton] at ib
    rcases ib with ⟨ix|iy⟩|rfl
    · by_cases e : i=x
      · subst i
        have nz : z∉S := fun k => ind z k x h marked
        exact mem_insert.mpr (Or.inl (by simp [w,nz]))
      · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨h,mem_erase.mpr ⟨e,ix⟩⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨h,iy⟩))
    · exact mem_insert.mpr (Or.inl (by simp [w,h]))
  have n := (card_le_card inc).trans (card_insert_le ..)
  have a := card_union_le P Q
  omega

#print axioms erase_cost
#print axioms no_mixed
end Erdos23AdjacentNine.ThinFour22
