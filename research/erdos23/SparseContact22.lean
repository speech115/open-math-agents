import MarkedRemainder22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SparseContact22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame exterior)
open TwentyThreeShores85 (Shores)
open BalancedHoles85 (extra)
open private mask Independent neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- With at most one additional missing crossing pair, saturation limits
the eleven exterior vertices to seven neighbourhood types and their common
neighbours to five. The three twins contribute one more type. -/
theorem at_most_thirteen (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (a : V) (F : Frame G (N G a) (exterior G a)) (cap : ∀ x,G.degree x≤8)
    (mass : edgesOn G (exterior G a)=22) {X Y : Finset V} {z}
    (L : Shores G (exterior G a) X Y z) (u : 2≤(mask G X z).card)
    (v : 3≤(mask G Y z).card) (one : (extra G X Y z).card≤1) :
    (univ.image (N G)).card≤13 := by
  classical
  let B := exterior G a
  obtain ⟨p,px,q,qy,only⟩ : ∃ p∈X,∃ q∈Y,extra G X Y z⊆{(p,q)} := by
    by_cases has : (extra G X Y z).Nonempty
    · have n := card_pos.mpr has
      obtain ⟨⟨p,q⟩,only⟩ := card_eq_one.mp (show (extra G X Y z).card=1 by omega)
      have em : (p,q)∈extra G X Y z := only ▸ mem_singleton_self _
      have xy := mem_product.mp (mem_filter.mp (mem_sdiff.mp em).1).1
      exact ⟨p,xy.1,q,xy.2,only.subset⟩
    · obtain ⟨p,h⟩ := card_pos.mp (show 0<X.card by rw [L.xs]; decide)
      obtain ⟨q,k⟩ := card_pos.mp (show 0<Y.card by rw [L.ys]; decide)
      exact ⟨p,h,q,k,fun i m => (has ⟨i,m⟩).elim⟩
  let E := OneExtraRow23.exceptional G X Y p q
  let W := ContactLedger22.withZ G X z
  let C : Finset (Finset V) := {X,Y,mask G X z∪mask G Y z,E,W}
  have ac : (N G a).image (mask G B)⊆C := by
    intro R h
    obtain ⟨w,wa,rfl⟩ := mem_image.mp h
    let S := mask G B w
    have ind : Independent G S := fun i hi j hj => neighbor_independent G sat.prop w i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
    have dom : SingleContact23.Dominates G (N G a) B := fun _ h _ k o => ExteriorTypes85.dominates G sat h k o
    have sizes := (ContactLedger22.rows G F cap mass).2 w wa
    have types := OneExtraRow23.classify_sparse G sat.prop L u v px qy only S inter_subset_right ind
      (ContactLedger22.maximal_row G dom wa) sizes.1
    change S∈C
    rcases types with h|h|h|h|⟨h,_⟩ <;> simp [C,E,W,ContactLedger22.withZ,h]
  have cc : C.card≤5 := by
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    simpa only [card_singleton] using card_insert_le E ({W} : Finset (Finset V))
  have bc := BalancedRows85.exterior_rows_of_partition G sat.prop L.ix L.iy L.sep L.cover L.out
  have total := TwoThreeTypes23.global_types G sat a
  have lim := (card_le_card ac).trans cc
  change ((N G a).image (mask G (exterior G a))).card≤5 at lim
  omega

#print axioms at_most_thirteen
end Erdos23AdjacentNine.SparseContact22
