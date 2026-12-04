import ContactLedger22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MarkedRemainder22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open TwentyThreeShores85 (Shores)
open BalancedHoles85 (extra)
open private mask mask_add Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- When z has at least two neighbours on each shore, every independent
five-set avoids z. A mixed row through z must avoid both universal
endpoints, leaving room for only two vertices of each shore. Those four
vertices alone would require four extra missing crossing pairs. -/
theorem avoids {B X Y : Finset V} {z t s} (L : Shores G B X Y z)
    (tx : t∈X) (sy : s∈Y) (atX : mask G B s=X) (atY : mask G B t=Y)
    (u : 2≤(mask G X z).card) (v : 2≤(mask G Y z).card) (few : (extra G X Y z).card≤3)
    (S : Finset V) (sb : S⊆B) (ind : Independent G S) (five : S.card=5) : z∉S := by
  classical
  intro zs
  let P := S∩X
  let Q := S∩Y
  have zb : z∈B := L.cover ▸ mem_union_right _ (mem_singleton_self _)
  have off {I : Finset V} {i} (m : i∈S) : i∉mask G I z :=
    fun k => ind z zs i m ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1)
  have sub (I : Finset V) : S∩I⊆I\mask G I z := fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,off (mem_inter.mp h).1⟩
  have eq := congrArg (fun I : Finset V => S∩I) L.cover
  simp only [inter_union_distrib_left,inter_eq_left.mpr sb,inter_eq_right.mpr (singleton_subset_iff.mpr zs)] at eq
  change (P∪Q)∪{z}=S at eq
  have n := card_union_le (P∪Q) {z}
  rw [eq,five,card_union_of_disjoint (show Disjoint P Q from L.sep.mono inter_subset_right inter_subset_right),card_singleton] at n
  have bound (I : Finset V) (ic : I.card=5) (marked : 2≤(mask G I z).card) : (S∩I).card≤3 := by
    have b := card_le_card (sub I)
    rw [card_sdiff_of_subset (show mask G I z⊆I from inter_subset_right),ic] at b; omega
  have p : P.card≤3 := bound X L.xs u
  have q : Q.card≤3 := bound Y L.ys v
  obtain ⟨a,am⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨b,bm⟩ := card_pos.mp (show 0<Q.card by omega)
  have reduce {I J : Finset V} {w y} (anc : mask G B w=J) (wi : w∈I) (ym : y∈S∩J)
      (zj : z∉J) (size : I.card=5) (marked : 2≤(mask G I z).card) : (S∩I).card≤2 := by
    have wn : w∉mask G I z := fun h => zj (anc ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm,zb⟩ : z∈mask G B w))
    have ws : w∉S := fun h => ind w h y (mem_inter.mp ym).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (anc.symm ▸ (mem_inter.mp ym).2 : y∈mask G B w)).1)
    have small : S∩I⊆(I\mask G I z).erase w := fun i h =>
      mem_erase.mpr ⟨fun e => ws (e ▸ (mem_inter.mp h).1),sub I h⟩
    have k := card_le_card small
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨wi,wn⟩),card_sdiff_of_subset (show mask G I z⊆I from inter_subset_right),size] at k
    omega
  have p2 : P.card≤2 := reduce atY tx bm (fun h => L.out (mem_union_right _ h)) L.xs u
  have q2 : Q.card≤2 := reduce atX sy am (fun h => L.out (mem_union_left _ h)) L.ys v
  have inc : P ×ˢ Q⊆extra G X Y z := by
    rintro ⟨i,j⟩ h
    obtain ⟨im,jm⟩ := mem_product.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp im).2,(mem_inter.mp jm).2⟩,
      ind i (mem_inter.mp im).1 j (mem_inter.mp jm).1⟩,fun k => off (mem_inter.mp im).1 (mem_product.mp k).1⟩
  have cost := (card_le_card inc).trans few
  rw [card_product,show P.card=2 by omega,show Q.card=2 by omega] at cost
  omega

theorem root_degree (tri : G.CliqueFree 3) {A B X Y : Finset V} {z t s} (F : Frame G A B)
    (L : Shores G B X Y z) (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=22)
    (tx : t∈X) (sy : s∈Y) (atX : mask G B s=X) (atY : mask G B t=Y)
    (u : 2≤(mask G X z).card) (v : 2≤(mask G Y z).card) (few : (extra G X Y z).card≤3) :
    G.degree z≤1+(mask G X z).card+(mask G Y z).card := by
  classical
  have data := ContactLedger22.rows G F cap mass
  have zb : z∈B := L.cover ▸ mem_union_right _ (mem_singleton_self _)
  have inc : mask G A z⊆A.filter fun x => G.degree x<8 := by
    intro w h
    obtain ⟨zw,wa⟩ := mem_inter.mp h
    refine mem_filter.mpr ⟨wa,?_⟩
    by_contra! hi
    have d := F.degreeA w wa
    have max := cap w
    have sz : (mask G B w).card=5 := by omega
    have no := avoids G L tx sy atX atY u v few (mask G B w) inter_subset_right
      (fun i im j jm => neighbor_independent G tri w i j (mem_inter.mp im).1 (mem_inter.mp jm).1) sz
    exact no (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp zw).symm,zb⟩)
  have d := F.degreeB z zb
  have low := (card_le_card inc).trans data.1
  have one : mask G {z} z=∅ := eq_empty_iff_forall_notMem.mpr fun i h => by
    obtain ⟨m,k⟩ := mem_inter.mp h
    obtain rfl := mem_singleton.mp k
    exact G.loopless.irrefl i ((G.mem_neighborFinset _ _).mp m)
  have split := mask_add G z (X∪Y) {z} (disjoint_singleton_right.mpr L.out)
  rw [L.cover,mask_add G z X Y L.sep,one,card_empty] at split; omega

#print axioms avoids
#print axioms root_degree
end Erdos23AdjacentNine.MarkedRemainder22
