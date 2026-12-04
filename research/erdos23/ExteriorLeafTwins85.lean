import ExteriorStarBounds85
import TwoTripleCut14
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExteriorLeafTwins85
open TripleWing15
open TwinRegion85 (twins)
open private N from Deficit85
open private mask mask_add mask_disjoint Independent equal_of_neighbor_subset from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- All three leaves of the exterior star have their neighbours among
the centre and seven wing vertices. A leaf meeting all eight dominates
the other two. Saturation makes the three neighbourhoods equal. -/
theorem triple {a b c l : V} (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (D W : Finset V) (outside : D=outer G a b) (sep : Disjoint W D)
    (wc : W.card=10) (cm : c∈D) (ind : Independent G (D.erase c))
    (rc : (mask G D c).card=3) (hc : (mask G W c).card=3)
    (lm : l∈mask G D c) (hl : (mask G W l).card=7)
    (part : ∀ x∈D,G.degree x=(mask G W x).card+(mask G D x).card) :
    G.degree l=8 ∧ (twins G l).card=3 := by
  classical
  let J := mask G D c
  let T := mask G W c
  let U := insert c (W\T)
  have cu : c∉W := fun cw => Finset.disjoint_left.mp sep cw cm
  have uc : U.card=8 := by
    change (insert c (W\T)).card=8
    rw [card_insert_of_notMem (fun m => cu (mem_sdiff.mp m).1),card_sdiff_of_subset (show T⊆W from inter_subset_right),wc,hc]
  have jmD {j : V} (jm : j∈J) : j∈D := (mem_inter.mp jm).2
  have edge {j : V} (jm : j∈J) : G.Adj c j := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
  have inside {j : V} (jm : j∈J) : mask G D j={c} := by
    ext y
    constructor
    · intro ym
      by_contra! yc
      have yp : y∈D.erase c := mem_erase.mpr ⟨by simpa using yc,(mem_inter.mp ym).2⟩
      exact ind _ (mem_erase.mpr ⟨(edge jm).ne.symm,jmD jm⟩) _ yp ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    · intro ym
      rw [mem_singleton.mp ym]
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (edge jm).symm,cm⟩
  have bound {j : V} (jm : j∈J) : N G j⊆U := by
    have all : mask G (W∪D) j=N G j := eq_of_subset_of_card_le inter_subset_left (by
      rw [mask_add G _ _ _ sep,show (N G j).card=G.degree j from G.card_neighborFinset_eq_degree _,part _ (jmD jm)])
    intro y ym
    have subs := (mem_inter.mp (show y∈mask G (W∪D) j from all ▸ ym)).2
    rcases mem_union.mp subs with yw|yd
    · have seen : y∈mask G W j := mem_inter.mpr ⟨ym,yw⟩
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨yw,fun yt => Finset.disjoint_left.mp (mask_disjoint G sat.prop W (edge jm)) yt seen⟩)
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (inside jm ▸ mem_inter.mpr ⟨ym,yd⟩)))
  have dl := part l (jmD lm)
  rw [inside lm,card_singleton,hl] at dl
  have lc : G.degree l=8 := by omega
  have all : N G l=U := eq_of_subset_of_card_le (bound lm) (by rw [uc,show (N G l).card=G.degree l from G.card_neighborFinset_eq_degree _,lc])
  have exactly : twins G l=J := by
    ext y
    constructor
    · intro yt
      have eq : N G y=N G l := (mem_filter.mp yt).2
      have sym {i j : V} (h : i∈N G j) : j∈N G i := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
      have yd : y∈D := by
        rw [outside]
        have ld : l∈outer G a b := outside ▸ jmD lm
        apply mem_compl.mpr
        rintro m
        rcases mem_union.mp m with ya|yb
        · exact mem_compl.mp ld (mem_union_left _ (sym (eq ▸ sym ya : a∈N G l)))
        · exact mem_compl.mp ld (mem_union_right _ (sym (eq ▸ sym yb : b∈N G l)))
      have cy : c∈N G y := eq.symm ▸ (G.mem_neighborFinset _ _).mpr (edge lm).symm
      exact mem_inter.mpr ⟨sym cy,yd⟩
    · intro ym
      exact mem_filter.mpr ⟨mem_univ _,equal_of_neighbor_subset G sat (show N G y⊆N G l by rw [all]; exact bound ym)⟩
  exact ⟨lc,exactly ▸ rc⟩

#print axioms triple
end Erdos23AdjacentNine.ExteriorLeafTwins85
