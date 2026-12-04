import RowDefect23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.DefectFive23
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame exterior)
open TwentyThreeShores85 (Shores)
open MixedParts23 (Defect)
open private mask Independent neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev mixedRow (X Y K : Finset V) (z p : V) :=
  if p∈mask G X z then insert p (mask G Y z∪K) else insert p (mask G X z)∪mask G Y z

/-- When the two extra pairs share an endpoint and have uniform
opposite endpoints, only one mixed independent five-set can occur. -/
theorem five (tri : G.CliqueFree 3) {B X Y K : Finset V} {z p}
    (L : Shores G B X Y z) (D : Defect G X Y z p K) (mass : edgesOn G B=23)
    (u : (mask G X z).card=2) (v : (mask G Y z).card=2)
    (S : Finset V) (sub : S⊆B) (ind : Independent G S) (five : S.card=5) :
    S=X ∨ S=Y ∨ S=mixedRow G X Y K z p := by
  classical
  let U := mask G X z
  let W := mask G Y z
  have zs := MixedParts23.avoids G L u v (MixedParts23.extra_two G tri L mass u v) S sub ind five
  have loc {i} (h : i∈S) : i∈X ∨ i∈Y := by
    have ib := sub h
    rw [←L.cover,mem_union,mem_union,mem_singleton] at ib
    exact ib.resolve_right (fun j => zs (j ▸ h))
  by_cases px : (S∩X).Nonempty
  · by_cases qy : (S∩Y).Nonempty
    · obtain ⟨a,ha⟩ := px; obtain ⟨b,hb⟩ := qy
      have rule {i j} (im : i∈S∩X) (jm : j∈S∩Y) : (i∈U ∧ j∈W) ∨ (i=p ∧ j∈K) :=
        (RowDefect23.missing_iff G tri D (mem_inter.mp im).2 (mem_inter.mp jm).2).mp
          (ind i (mem_inter.mp im).1 j (mem_inter.mp jm).1)
      right; right
      rcases D.position with ⟨pu,_⟩|⟨off,kw⟩
      · rw [mixedRow,if_pos pu]
        have leftU {i} (im : i∈S∩X) : i∈U := (rule im hb).elim And.left (fun h => h.1 ▸ pu)
        have outside : ∃ j∈S∩Y,j∉W := by
          by_contra! no
          have inc : S⊆U∪W := fun i h => (loc h).elim
            (fun ix => mem_union_left _ (leftU (mem_inter.mpr ⟨h,ix⟩)))
            (fun iy => mem_union_right _ (no i (mem_inter.mpr ⟨h,iy⟩)))
          have n := (card_le_card inc).trans (card_union_le _ _)
          change S.card≤(mask G X z).card+(mask G Y z).card at n
          omega
        obtain ⟨j,jm,jout⟩ := outside
        apply eq_of_subset_of_card_le
        · intro i h
          rcases loc h with ix|iy
          · exact mem_insert.mpr (Or.inl (((rule (mem_inter.mpr ⟨h,ix⟩) jm).resolve_left (fun k => jout k.2)).1))
          · exact mem_insert_of_mem ((rule ha (mem_inter.mpr ⟨h,iy⟩)).elim
              (fun k => mem_union_left _ k.2) (fun k => mem_union_right _ k.2))
        · have n := card_insert_le p (W∪K)
          have k := card_union_le W K
          change W.card=2 at v
          have kc := D.kc
          change (insert p (W∪K)).card≤S.card
          omega
      · rw [mixedRow,if_neg off]
        apply eq_of_subset_of_card_le
        · intro i h
          rcases loc h with ix|iy
          · exact mem_union_left _ ((rule (mem_inter.mpr ⟨h,ix⟩) hb).elim (fun k => mem_insert_of_mem k.1) (fun k => mem_insert.mpr (Or.inl k.1)))
          · exact mem_union_right _ ((rule ha (mem_inter.mpr ⟨h,iy⟩)).elim And.right (fun k => kw ▸ k.2))
        · have n := card_union_le (insert p U) W
          have k := card_insert_le p U
          change U.card=2 at u; change W.card=2 at v
          change ((insert p U)∪W).card≤S.card
          omega
    · exact Or.inl (eq_of_subset_of_card_le (fun i h => (loc h).resolve_right (fun j => qy ⟨i,mem_inter.mpr ⟨h,j⟩⟩)) (by rw [five,L.xs]))
  · exact Or.inr (Or.inl (eq_of_subset_of_card_le (fun i h => (loc h).resolve_left (fun j => px ⟨i,mem_inter.mpr ⟨h,j⟩⟩)) (by rw [five,L.ys])))

/-- Seven exterior types, three possible full rows, at most two lower
rows and the triple give at most thirteen global neighbourhoods. -/
theorem at_most_thirteen (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (a : V) (F : Frame G (N G a) (exterior G a)) (cap : ∀ x,G.degree x≤8)
    (mass : edgesOn G (exterior G a)=23) {X Y K : Finset V} {z p}
    (L : Shores G (exterior G a) X Y z) (D : Defect G X Y z p K)
    (u : (mask G X z).card=2) (v : (mask G Y z).card=2) :
    (univ.image (N G)).card≤13 := by
  classical
  let A := N G a
  let B := exterior G a
  let H := A.filter fun w => G.degree w=8
  let C : Finset (Finset V) := {X,Y,mixedRow G X Y K z p}
  have hc : 6≤H.card := MinFourExterior23.six_full G F cap mass
  have nc : (A\H).card≤2 := by rw [card_sdiff_of_subset (show H⊆A from filter_subset ..),F.sizeA]; omega
  have inc : A.image (mask G B)⊆C∪(A\H).image (mask G B) := by
    intro R h; obtain ⟨w,wa,rfl⟩ := mem_image.mp h
    by_cases wh : w∈H
    · have d := F.degreeA w wa; have hi := (mem_filter.mp wh).2
      have sz : (mask G B w).card=5 := by change G.degree w=3+(mask G B w).card at d; omega
      have classif := five G sat.prop L D mass u v (mask G B w) inter_subset_right
        (fun i im j jm => neighbor_independent G sat.prop w i j (mem_inter.mp im).1 (mem_inter.mp jm).1) sz
      exact mem_union_left _ (by rcases classif with k|k|k <;> simp [C,k])
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨wa,wh⟩))
  have ac := (card_le_card inc).trans (card_union_le _ _)
  have ic := card_image_le (s:=A\H) (f:=mask G B)
  have cc : C.card≤3 := by
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    simpa only [card_singleton] using card_insert_le Y ({mixedRow G X Y K z p} : Finset (Finset V))
  have bc := RowDefect23.seven G sat.prop L D
  have total := TwoThreeTypes23.global_types G sat a
  change (B.image (mask G B)).card≤7 at bc
  change (univ.image (N G)).card≤1+(B.image (mask G B)).card+(A.image (mask G B)).card at total
  omega

#print axioms five
#print axioms at_most_thirteen
end Erdos23AdjacentNine.DefectFive23
