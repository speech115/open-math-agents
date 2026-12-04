import SingleContact23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Rectangle23
open TripleExteriorFrame85 (Frame)
open FiveTotals16 (edgesOn)
open TwentyThreeShores85 (Shores swap budget)
open SingleContact23 (Dominates)
open ExteriorRowMove85 (fiber)
open private mask Independent neighbor_independent from AdjacentNine
open private holes attachment_holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- When all eight missing pairs form the two-by-four rectangle, a mixed
maximal row would have six vertices. Every five-vertex row is a whole
shore, and the switching bounds rule out enough such rows. -/
theorem cut (tri : G.CliqueFree 3) {A B X Y : Finset V} {z}
    (F : Frame G A B) (L : Shores G B X Y z) (ia : Independent G A)
    (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=23) (dom : Dominates G A B)
    (u : (mask G X z).card=2) (v : (mask G Y z).card=4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let U := mask G X z
  let W := mask G Y z
  have forced : U ×ˢ W⊆holes G X Y := attachment_holes G tri X Y z
  have exactH : holes G X Y=U ×ˢ W := by
    apply Eq.symm <| eq_of_subset_of_card_le forced ?_
    rw [TwentyThreeShores85.missing_count G L mass,card_product]
    change 2+(mask G X z).card+(mask G Y z).card≤(mask G X z).card*(mask G Y z).card
    rw [u,v]
  let H := A.filter fun x => G.degree x=8
  have hc : 6≤H.card := MinFourExterior23.six_full G F cap mass
  have cover : H⊆fiber G A B X∪fiber G A B Y := by
    intro w wh
    have wa := (mem_filter.mp wh).1
    have deg := (mem_filter.mp wh).2
    have d := F.degreeA w wa
    let S := mask G B w
    have five : S.card=5 := by change (mask G B w).card=5; omega
    have ind : Independent G S := fun x hx y hy => neighbor_independent G tri w x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
    have atB {x} (h : x∈S) : x∈(X∪Y)∪{z} := L.cover.symm ▸ (mem_inter.mp h).2
    have pure (I : Finset V) (size : I.card=5) (two : 2≤(mask G I z).card) (sub : S⊆I∪{z}) : S=I := by
      by_cases zs : z∈S
      · have small : S⊆(I\mask G I z)∪{z} := by
          intro x h
          rcases mem_union.mp (sub h) with hi|k
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,fun j => ind z zs x h ((G.mem_neighborFinset _ _).mp (mem_inter.mp j).1)⟩)
          · exact mem_union_right _ k
        have c := (card_le_card small).trans (card_union_le _ _)
        rw [five,card_sdiff_of_subset (show mask G I z⊆I from inter_subset_right),size,card_singleton] at c
        omega
      · exact eq_of_subset_of_card_le (fun x h => (mem_union.mp (sub h)).resolve_right (fun k => zs (mem_singleton.mp k ▸ h))) (by rw [five,size])
    by_cases px : (S∩X).Nonempty
    · by_cases qy : (S∩Y).Nonempty
      · obtain ⟨x,px⟩ := px
        obtain ⟨y,qy⟩ := qy
        have rectangle {i j} (p : i∈S∩X) (q : j∈S∩Y) : i∈U ∧ j∈W := by
          suffices h : (i,j)∈U ×ˢ W from mem_product.mp h
          rw [←exactH]
          exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp p).2,(mem_inter.mp q).2⟩,ind i (mem_inter.mp p).1 j (mem_inter.mp q).1⟩
        have xu := (rectangle px qy).1
        have zs : z∉S := fun k => ind z k x (mem_inter.mp px).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xu).1)
        have sub : S⊆U∪W := by
          intro i hi
          rcases mem_union.mp ((mem_union.mp (atB hi)).resolve_right (fun k => zs (mem_singleton.mp k ▸ hi))) with ix|iy
          · exact mem_union_left _ (rectangle (mem_inter.mpr ⟨hi,ix⟩) qy).1
          · exact mem_union_right _ (rectangle px (mem_inter.mpr ⟨hi,iy⟩)).2
        have zrow {i} (hi : i∈U∪W) : i∈G.neighborFinset z := (mem_union.mp hi).elim (fun m => (mem_inter.mp m).1) (fun m => (mem_inter.mp m).1)
        have inside : U∪W⊆S := by
          intro i hi
          have ib : i∈B := L.cover ▸ mem_union_left _ ((mem_union.mp hi).elim
            (fun m => mem_union_left _ (mem_inter.mp m).2) (fun m => mem_union_right _ (mem_inter.mp m).2))
          by_contra no
          obtain ⟨j,jm,ij⟩ := dom w wa i ib (fun e => no (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ib⟩))
          exact neighbor_independent G tri z i j (zrow hi) (zrow (sub jm)) ij
        have bound := card_le_card inside
        rw [card_union_of_disjoint (show Disjoint U W from L.sep.mono inter_subset_right inter_subset_right),five] at bound
        change (mask G X z).card+(mask G Y z).card≤5 at bound
        omega
      · have sub : S⊆X∪{z} := by
          intro i h
          rcases mem_union.mp (atB h) with k|k
          · exact mem_union_left _ ((mem_union.mp k).resolve_right (fun j => qy ⟨i,mem_inter.mpr ⟨h,j⟩⟩))
          · exact mem_union_right _ k
        exact mem_union_left _ (mem_filter.mpr ⟨wa,pure X L.xs u.ge sub⟩)
    · have sub : S⊆Y∪{z} := by
        intro i h
        rcases mem_union.mp (atB h) with k|k
        · exact mem_union_left _ ((mem_union.mp k).resolve_left (fun j => px ⟨i,mem_inter.mpr ⟨h,j⟩⟩))
        · exact mem_union_right _ k
      exact mem_union_right _ (mem_filter.mpr ⟨wa,pure Y L.ys (by omega) sub⟩)
  have bx := (budget G F L ia cap mass bad).1
  have by' := (budget G F (swap G L) ia cap mass bad).1
  have n := (card_le_card cover).trans (card_union_le _ _)
  omega

#print axioms cut
end Erdos23AdjacentNine.Rectangle23
