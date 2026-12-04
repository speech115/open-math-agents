import MixedParts23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.RowDefect23
open FiveTotals16 (edgesOn)
open ExteriorRowMove85 (fiber)
open TwentyThreeShores85 (Shores budget swap)
open TripleExteriorFrame85 (Frame)
open BalancedHoles85 (extra)
open MixedParts23 (Defect)
open private mask Independent neighbor_independent from AdjacentNine
open private holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem oriented (tri : G.CliqueFree 3) {A B X Y : Finset V} {z}
    (F : Frame G A B) (L : Shores G B X Y z) (ia : Independent G A) (cap : ∀ x,G.degree x≤8)
    (mass : edgesOn G B=23) (u : (mask G X z).card=2) (v : (mask G Y z).card=2)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∃ p K,Defect G X Y z p K) ∨ (∃ p K,Defect G Y X z p K) := by
  classical
  let H := A.filter fun w => G.degree w=8
  have hc : 6≤H.card := MinFourExterior23.six_full G F cap mass
  have fx := (budget G F L ia cap mass bad).1
  have fy := (budget G F (swap G L) ia cap mass bad).1
  have escape : ¬H⊆fiber G A B X∪fiber G A B Y := fun inc => by
    have := (card_le_card inc).trans (card_union_le ..); omega
  obtain ⟨w,wh,out⟩ := Finset.not_subset.mp escape
  have wa := (mem_filter.mp wh).1
  have high := (mem_filter.mp wh).2
  let S := mask G B w
  have d := F.degreeA w wa
  have five : S.card=5 := by change (mask G B w).card=5; omega
  have ind : Independent G S := fun i hi j hj => neighbor_independent G tri w i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have zs := MixedParts23.avoids G L u v (MixedParts23.extra_two G tri L mass u v) S inter_subset_right ind five
  have sub : S⊆X∪Y := by
    intro i h
    have ib : i∈B := (mem_inter.mp h).2
    rw [←L.cover,mem_union,mem_singleton] at ib
    exact ib.resolve_right (fun k => zs (k ▸ h))
  let P := S∩X
  let Q := S∩Y
  have cov : P∪Q=S := (inter_union_distrib_left ..).symm.trans (inter_eq_left.mpr sub)
  have eq := card_union_of_disjoint (show Disjoint P Q from L.sep.mono inter_subset_right inter_subset_right)
  rw [cov,five] at eq
  have neX : S≠X := fun h => out (mem_union_left _ (mem_filter.mpr ⟨wa,h⟩))
  have neY : S≠Y := fun h => out (mem_union_right _ (mem_filter.mpr ⟨wa,h⟩))
  have pl : P.card<5 := by
    by_contra! h
    have a : P=S := eq_of_subset_of_card_le inter_subset_left (five ▸ h)
    have b : P=X := eq_of_subset_of_card_le inter_subset_right (L.xs ▸ h)
    exact neX (a.symm.trans b)
  have ql : Q.card<5 := by
    by_contra! h
    have a : Q=S := eq_of_subset_of_card_le inter_subset_left (five ▸ h)
    have b : Q=Y := eq_of_subset_of_card_le inter_subset_right (L.ys ▸ h)
    exact neY (a.symm.trans b)
  have cross {I J : Finset V} : (S∩I) ×ˢ (S∩J)⊆holes G I J := by
    rintro ⟨i,j⟩ h
    obtain ⟨im,jm⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp im).2,(mem_inter.mp jm).2⟩,ind i (mem_inter.mp im).1 j (mem_inter.mp jm).1⟩
  by_cases o : P.card=1 ∨ P.card=3
  · exact Or.inl (MixedParts23.horizontal G tri L mass u v (P:=P) (Q:=Q) inter_subset_right inter_subset_right cross eq.symm o)
  · exact Or.inr (MixedParts23.horizontal G tri (swap G L) mass v u (P:=Q) (Q:=P) inter_subset_right inter_subset_right cross (by omega) (by omega))

theorem missing_iff (tri : G.CliqueFree 3) {X Y K : Finset V} {p z} (D : Defect G X Y z p K)
    {i j} (ix : i∈X) (jy : j∈Y) :
    ¬G.Adj i j ↔ (i∈mask G X z ∧ j∈mask G Y z) ∨ (i=p ∧ j∈K) := by
  constructor
  · intro ne
    rcases BalancedRows85.missing G (z:=z) ix jy ne with k|k
    · exact Or.inl k
    · rw [D.pairs,mem_product,mem_singleton] at k; exact Or.inr k
  · rintro (⟨u,v⟩|⟨rfl,k⟩)
    · exact neighbor_independent G tri z i j (mem_inter.mp u).1 (mem_inter.mp v).1
    · have h : (i,j)∈extra G X Y z := D.pairs ▸ mem_product.mpr ⟨mem_singleton_self _,k⟩
      exact (mem_filter.mp (mem_sdiff.mp h).1).2

/-- The exceptional Y endpoints have identical neighbourhoods inside B.
Together with the five ordinary types and p, this leaves at most seven. -/
theorem seven (tri : G.CliqueFree 3) {B X Y K : Finset V} {z p}
    (L : Shores G B X Y z) (D : Defect G X Y z p K) : (B.image (mask G B)).card≤7 := by
  classical
  obtain ⟨q,qk⟩ := card_pos.mp (show 0<K.card by rw [D.kc]; decide)
  have same {j} (jk : j∈K) : mask G B j=mask G B q := by
    have jy := D.ky jk; have qy := D.ky qk
    have contact : j∈mask G Y z ↔ q∈mask G Y z := by
      rcases D.position with ⟨_,dis⟩|⟨_,eq⟩
      · exact iff_of_false (disjoint_left.mp dis jk) (disjoint_left.mp dis qk)
      · exact iff_of_true (eq ▸ jk) (eq ▸ qk)
    ext i
    simp only [mask,mem_inter,SimpleGraph.mem_neighborFinset]
    by_cases ib : i∈B
    · simp only [ib,and_true]
      rcases mem_union.mp (L.cover.symm ▸ ib) with h|h
      · rcases mem_union.mp h with ix|iy
        · have a := missing_iff G tri D ix jy
          have b := missing_iff G tri D ix qy
          rw [G.adj_comm j i,G.adj_comm q i]; tauto
        · exact iff_of_false (L.iy j jy i iy) (L.iy q qy i iy)
      · obtain rfl := mem_singleton.mp h
        simpa only [mask,mem_inter,SimpleGraph.mem_neighborFinset,jy,qy,and_true,G.adj_comm i j,G.adj_comm i q] using contact
    · simp [ib]
  obtain ⟨C,five,cover⟩ := BalancedRows85.exterior_row_cover G tri L.ix L.iy L.sep L.cover L.out
  let E := extra G X Y z
  have exc : ((E.image Prod.fst∪E.image Prod.snd).image (mask G B))⊆{mask G B p,mask G B q} := by
    intro R h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hi with k|k
    · obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp k
      change (x,y)∈extra G X Y z at xy
      rw [D.pairs,mem_product,mem_singleton] at xy
      exact mem_insert.mpr (Or.inl (congrArg (mask G B) xy.1))
    · obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp k
      change (x,y)∈extra G X Y z at xy
      rw [D.pairs,mem_product] at xy; simp [same xy.2]
  have n := (card_le_card cover).trans (card_union_le _ _)
  have m := card_le_card exc
  have b := card_insert_le (mask G B p) ({mask G B q} : Finset (Finset V))
  rw [card_singleton] at b
  change (B.image (mask G B)).card≤C.card+((E.image Prod.fst∪E.image Prod.snd).image (mask G B)).card at n
  omega

#print axioms oriented
#print axioms missing_iff
#print axioms seven
end Erdos23AdjacentNine.RowDefect23
