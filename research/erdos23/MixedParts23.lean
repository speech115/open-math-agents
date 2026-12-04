import TwoThreeTypes23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MixedParts23
open TripleExteriorFrame85 (Frame)
open FiveTotals16 (edgesOn)
open BalancedHoles85 (extra)
open ExteriorRowMove85 (fiber)
open TwentyThreeShores85 (Shores)
open private mask Independent neighbor_independent from AdjacentNine
open private holes attachment_holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Defect (X Y : Finset V) (z p : V) (K : Finset V) : Prop where
  px : p∈X
  ky : K⊆Y
  kc : K.card=2
  pairs : extra G X Y z={p} ×ˢ K
  position : (p∈mask G X z ∧ Disjoint K (mask G Y z)) ∨ (p∉mask G X z ∧ K=mask G Y z)

theorem extra_two (tri : G.CliqueFree 3) {B X Y : Finset V} {z} (L : Shores G B X Y z) (mass : edgesOn G B=23)
    (u : (mask G X z).card=2) (v : (mask G Y z).card=2) : (extra G X Y z).card=2 := by
  have sub : (mask G X z) ×ˢ (mask G Y z) ⊆holes G X Y := attachment_holes G tri X Y z
  rw [extra,card_sdiff_of_subset sub,TwentyThreeShores85.missing_count G L mass,card_product,u,v]

/-- A full row using z and both shores would require at least three
additional missing pairs. A row using just z and one shore has size at most four. -/
theorem avoids {B X Y : Finset V} {z} (L : Shores G B X Y z)
    (u : (mask G X z).card=2) (v : (mask G Y z).card=2) (two : (extra G X Y z).card=2)
    (S : Finset V) (sub : S⊆B) (ind : Independent G S) (five : S.card=5) : z∉S := by
  classical
  intro zs
  let P := S∩X
  let Q := S∩Y
  have sub' {I : Finset V} : S∩I⊆I\mask G I z := fun i hi =>
    mem_sdiff.mpr ⟨(mem_inter.mp hi).2,fun h => ind z zs i (mem_inter.mp hi).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
  have pc := card_le_card (sub' (I:=X)); have qc := card_le_card (sub' (I:=Y))
  rw [card_sdiff_of_subset (show mask G X z⊆X from inter_subset_right),L.xs,u] at pc
  rw [card_sdiff_of_subset (show mask G Y z⊆Y from inter_subset_right),L.ys,v] at qc
  change P.card≤5-2 at pc; change Q.card≤5-2 at qc
  have eq := congrArg (fun I : Finset V => S∩I) L.cover
  simp only [inter_union_distrib_left,inter_eq_left.mpr sub,inter_eq_right.mpr (singleton_subset_iff.mpr zs)] at eq
  change (P∪Q)∪{z}=S at eq
  have n := card_union_le (P∪Q) {z}
  rw [eq,five,card_union_of_disjoint (show Disjoint P Q from L.sep.mono inter_subset_right inter_subset_right),card_singleton] at n
  have inside : P ×ˢ Q ⊆ extra G X Y z := by
    rintro ⟨x,y⟩ m
    obtain ⟨hx,hy⟩ := mem_product.mp m
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩,
      ind x (mem_inter.mp hx).1 y (mem_inter.mp hy).1⟩,fun k => (mem_sdiff.mp (sub' hx)).2 (mem_product.mp k).1⟩
  have area := card_le_card inside; rw [two,card_product] at area
  have p : P.card=1 ∨ P.card=2 ∨ P.card=3 := by omega
  rcases p with p|p|p <;> rw [p] at area <;> omega

/-- A mixed full row meeting X once or three times pins both extra
missing pairs to one vertex of X. Their Y endpoints have the same
adjacency to z. -/
theorem horizontal (tri : G.CliqueFree 3) {B X Y P Q : Finset V} {z}
    (L : Shores G B X Y z) (mass : edgesOn G B=23) (u : (mask G X z).card=2)
    (v : (mask G Y z).card=2) (px : P⊆X) (qy : Q⊆Y)
    (cross : P ×ˢ Q⊆holes G X Y) (sizes : P.card+Q.card=5)
    (orient : P.card=1 ∨ P.card=3) : ∃ p K,Defect G X Y z p K := by
  classical
  let U := mask G X z
  let W := mask G Y z
  let D := extra G X Y z
  have dc : D.card=2 := extra_two G tri L mass u v
  have hc := TwentyThreeShores85.missing_count G L mass
  rw [u,v] at hc
  have forced : U ×ˢ W⊆holes G X Y := attachment_holes G tri X Y z
  rcases orient with pc|pc
  · obtain ⟨p,ep⟩ := card_eq_one.mp pc
    have pm : p∈P := ep ▸ mem_singleton_self _
    let K := Q\W
    have small : {p} ×ˢ K⊆D := by
      rintro ⟨i,j⟩ h
      obtain ⟨i',j'⟩ := mem_product.mp h
      obtain rfl := mem_singleton.mp i'
      exact mem_sdiff.mpr ⟨cross (mem_product.mpr ⟨pm,(mem_sdiff.mp j').1⟩),fun k => (mem_sdiff.mp j').2 (mem_product.mp k).2⟩
    have k := card_le_card small; rw [dc,card_product,card_singleton,one_mul] at k
    have sum := card_sdiff_add_card_inter Q W
    have iw : (Q∩W).card≤W.card := card_le_card inter_subset_right
    have wc : W.card=2 := v
    have kc : K.card=2 := by change K.card+(Q∩W).card=Q.card at sum; omega
    have pu : p∈U := by
      by_contra off
      have inc : P ×ˢ Q⊆D := by
        rintro ⟨i,j⟩ h
        obtain rfl := mem_singleton.mp (ep ▸ (mem_product.mp h).1)
        exact mem_sdiff.mpr ⟨cross h,fun k => off (mem_product.mp k).1⟩
      have n := card_le_card inc; rw [dc,card_product,pc,one_mul] at n; omega
    have eq := eq_of_subset_of_card_le small (by rw [dc,card_product,card_singleton,kc])
    exact ⟨p,K,px pm,subset_trans sdiff_subset qy,kc,eq.symm,Or.inl ⟨pu,disjoint_sdiff_self_left⟩⟩
  · have qc : Q.card=2 := by omega
    have all := eq_of_subset_of_card_le cross (by rw [hc,card_product,pc,qc])
    have area : U ×ˢ W⊆P ×ˢ Q := all.symm ▸ forced
    obtain ⟨x,xu⟩ := card_pos.mp (show 0<U.card from u ▸ Nat.zero_lt_succ _)
    obtain ⟨y,yw⟩ := card_pos.mp (show 0<W.card from v ▸ Nat.zero_lt_succ _)
    have up : U⊆P := fun i hi => (mem_product.mp (area (mem_product.mpr ⟨hi,yw⟩ : (i,y)∈U ×ˢ W))).1
    have wq : W⊆Q := fun j hj => (mem_product.mp (area (mem_product.mpr ⟨xu,hj⟩ : (x,j)∈U ×ˢ W))).2
    have eqQ := eq_of_subset_of_card_le wq (by rw [qc]; exact v.ge)
    have one : (P\U).card=1 := by rw [card_sdiff_of_subset up,pc,u]
    obtain ⟨p,hp⟩ := card_eq_one.mp one
    have pm := mem_sdiff.mp (show p∈P\U from hp ▸ mem_singleton_self _)
    have inc : {p} ×ˢ W⊆D := by
      rintro ⟨i,j⟩ h
      obtain ⟨i',j'⟩ := mem_product.mp h
      obtain rfl := mem_singleton.mp i'
      exact mem_sdiff.mpr ⟨cross (mem_product.mpr ⟨pm.1,wq j'⟩),fun k => pm.2 (mem_product.mp k).1⟩
    have same := eq_of_subset_of_card_le inc (by rw [dc,card_product,card_singleton,one_mul,v])
    exact ⟨p,W,px pm.1,inter_subset_right,v,same.symm,Or.inr ⟨pm.2,rfl⟩⟩

#print axioms extra_two
#print axioms avoids
#print axioms horizontal
end Erdos23AdjacentNine.MixedParts23
