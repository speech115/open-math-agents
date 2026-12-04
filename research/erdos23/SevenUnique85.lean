import SixPairCut85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SevenUnique85
open ThreeSixTraces85
open private N S from Deficit85
open private mask neighbor_independent from AdjacentNine
open private hits from ThreeSixCut85
open private partner from ThreeSixTraces85
open private same_adj from FourCycleExcluded15
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Case G)
include K

private theorem strict_copies {x} (xm : x∈singleHits G) (contact : ∃ w∈highPart G x,w∈roots G) :
    (singleHits G).card<(copies G).card := by
  classical
  let M := singleHits G
  let C := copies G
  let key := highPart G
  let J := (M∪C).image key
  let fibre := fun (D : Finset V) Y => D.filter fun v => key v=Y
  have bound (Y : Finset V) : (fibre M Y).card≤(fibre C Y).card := by
    by_cases h : (fibre M Y).Nonempty
    · exact (occupied_fibre K Y h).1.trans (occupied_fibre K Y h).2
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      exact Nat.zero_le _
  have origin : x∈fibre M (key x) := mem_filter.mpr ⟨xm,rfl⟩
  have one : fibre M (key x)={x} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr origin)
    intro y ym
    exact mem_singleton.mpr (SixPairKeys85.origin_unique_of_contact K xm (mem_filter.mp ym).1
      (mem_filter.mp ym).2.symm contact).symm
  have lt : (fibre M (key x)).card<(fibre C (key x)).card := by
    have h := (occupied_fibre K (key x) ⟨x,origin⟩).2
    rw [one,card_singleton]
    exact h
  have sum := sum_lt_sum (s:=J) (fun Y _ => bound Y) ⟨key x,mem_image_of_mem _ (mem_union_left _ xm),lt⟩
  have total (D : Finset V) (d : D⊆M∪C) : (∑ Y∈J,(fibre D Y).card)=D.card := by
    have h := sum_fiberwise_of_maps_to (s:=D) (t:=J) (g:=key)
      (fun _ m => mem_image_of_mem _ (d m)) (fun _ => (1:ℕ))
    simpa only [sum_const,Nat.nsmul_eq_mul,mul_one] using h
  rwa [total M subset_union_left,total C subset_union_right] at sum

private theorem avoids_roots (seven : (roots G).card=7) {x} (xm : x∈singleHits G) :
    ∀ w∈highPart G x,w∉roots G := by
  intro w wy wr
  have cc := strict_copies K xm ⟨w,wy,wr⟩
  have e := SixPairKeys85.two_low_edges_of_contact K xm ⟨w,wy,wr⟩
  have v := SixPairCut85.low_volume K
  omega

/-- At seven high vertices with unique rows, every one of them has at least
two low neighbours. An exchanged row otherwise gives an independent nine-set. -/
theorem no_one_hit (seven : (roots G).card=7) : singleHits G=∅ := by
  classical
  let U := roots G
  let L := lows G
  have none {x w} (xm : x∈singleHits G) (wr : w∈U) (e : G.Adj x w) : False :=
    avoids_roots K seven xm w (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_sdiff.mp wr).2⟩) wr
  have two {x} (xu : x∈U) (xm : x∉singleHits G) : 2≤(mask G L x).card := by
    have pos := card_pos.mpr (hits K xu)
    have off : (mask G L x).card≠1 := fun h => xm (mem_filter.mpr ⟨xu,h⟩)
    change 0<(mask G L x).card at pos
    omega
  have independent : G.IsIndepSet (U : Set V) := by
    intro x xu y yu _ e
    by_cases xm : x∈singleHits G
    · exact none xm yu e
    by_cases ym : y∈singleHits G
    · exact none ym xu e.symm
    have sep : Disjoint (mask G L x) (mask G L y) := disjoint_left.mpr fun v vx vy =>
      neighbor_independent G K.sat.prop v x y
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp vx).1).symm)
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp vy).1).symm) e
    have bound := card_le_card (union_subset (inter_subset_right : mask G L x⊆L) (inter_subset_right : mask G L y⊆L))
    change (mask G L x∪mask G L y).card≤L.card at bound
    rw [card_union_of_disjoint sep,show L.card=3 from low_count K] at bound
    have := two xu xm
    have := two yu ym
    omega
  by_contra off
  obtain ⟨x,xm⟩ := nonempty_iff_ne_empty.mpr off
  obtain ⟨_,z,_,zl,_,_,many⟩ := partner K xm
  let T := univ.filter fun v => N G v=insert z (highPart G x)
  change 2≤T.card at many
  have sep : Disjoint U T := disjoint_left.mpr fun v uv vt => by
    have single := (mem_filter.mp (mem_sdiff.mp uv).1).2
    have sub : T⊆{v} := fun t tm => mem_singleton.mpr (single t ((mem_filter.mp tm).2.trans (mem_filter.mp vt).2.symm))
    have small := card_le_card sub
    rw [card_singleton] at small
    omega
  have cross {t w} (ht : t∈T) (hw : w∈U) (tw : G.Adj t w) : False := by
    have row : N G t=insert z (highPart G x) := (mem_filter.mp ht).2
    rcases mem_insert.mp (row ▸ (show w∈N G t from (G.mem_neighborFinset _ _).mpr tw)) with rfl|hy
    · exact (mem_sdiff.mp hw).2 zl
    · exact avoids_roots K seven xm w hy hw
  have union_ind : G.IsIndepSet ((U∪T : Finset V) : Set V) := by
    intro i hi j hj ne e
    rcases mem_union.mp hi with iu|it <;> rcases mem_union.mp hj with ju|jt
    · exact independent iu ju ne e
    · exact cross jt iu e.symm
    · exact cross it ju e
    · have eq := (mem_filter.mp it).2.trans (mem_filter.mp jt).2.symm
      exact ((same_adj G eq rfl).mp e).ne rfl
  have upper := union_ind.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass (cap K) K.bad).le
  change (U∪T).card≤8 at upper
  rw [card_union_of_disjoint sep,show U.card=7 from seven] at upper
  omega

theorem independent_parts (seven : (roots G).card=7) :
    G.IsIndepSet (roots G : Set V) ∧ G.IsIndepSet (lows G : Set V) :=
  SixPairCut85.independent_parts K (no_one_hit K seven) seven.ge

#print axioms no_one_hit
#print axioms independent_parts
end Erdos23AdjacentNine.SevenUnique85
