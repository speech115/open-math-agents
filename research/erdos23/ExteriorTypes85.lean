import TwentyFourExterior85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExteriorTypes85
open TripleExteriorFrame85 (Frame exterior)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N symN from Deficit85
open private Independent mask neighbor_independent from AdjacentNine
open private common_of_nonedge from ThreeSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem away {a x t : V} (xt : x∈exterior G a) (tt : t∈twins G a) : ¬G.Adj x t := by
  intro e
  have row : N G t=N G a := (mem_filter.mp tt).2
  exact mem_compl.mp xt (mem_union_left _ (row ▸ (G.mem_neighborFinset t x).mpr e.symm))

theorem common_row (tri : G.CliqueFree 3) {a w : V} (wa : w∈N G a) :
    N G w=twins G a∪mask G (exterior G a) w := by
  classical
  ext x
  constructor
  · intro h
    by_cases tm : x∈twins G a
    · exact mem_union_left _ tm
    · exact mem_union_right _ (mem_inter.mpr ⟨h,mem_compl.mpr (fun loc =>
        neighbor_independent G tri a w x wa ((mem_union.mp loc).resolve_right tm) ((G.mem_neighborFinset _ _).mp h))⟩)
  · intro h
    rcases mem_union.mp h with ht|hm
    · have row : N G x=N G a := (mem_filter.mp ht).2
      exact symN G (row.symm ▸ wa : w∈N G x)
    · exact (mem_inter.mp hm).1

/-- Every exterior vertex omitted by the row of a common neighbour has
an exterior neighbour on that row. Thus the row is maximal independent. -/
theorem dominates (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {a w x : V} (wa : w∈N G a) (xb : x∈exterior G a) (off : ¬G.Adj w x) :
    ∃ y∈mask G (exterior G a) w,G.Adj x y := by
  have ne : w≠x := fun e => mem_compl.mp xb (mem_union_left _ (e ▸ wa))
  obtain ⟨y,wy,xy⟩ := common_of_nonedge G sat ne off
  have ym := (G.mem_neighborFinset w y).mpr wy
  change y∈N G w at ym
  rw [common_row G sat.prop wa] at ym
  exact ⟨y,(mem_union.mp ym).resolve_left (fun h => away G xb h xy),xy⟩

/-- Equal open neighbourhoods in the induced exterior lift to equal
neighbourhoods in the whole maximal triangle-free graph. -/
theorem lift_twins (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {a x y : V} (xb : x∈exterior G a) (yb : y∈exterior G a)
    (eq : mask G (exterior G a) x=mask G (exterior G a) y) : N G x=N G y := by
  classical
  have dir {p q : V} (pb : p∈exterior G a) (qb : q∈exterior G a)
      (same : mask G (exterior G a) p=mask G (exterior G a) q) : N G p⊆N G q := by
    intro w wm
    have pw := (G.mem_neighborFinset p w).mp wm
    by_cases wa : w∈N G a
    · by_contra missing
      have off : ¬G.Adj w q := fun e => missing ((G.mem_neighborFinset _ _).mpr e.symm)
      obtain ⟨v,vm,qv⟩ := dominates G sat wa qb off
      have vp : v∈mask G (exterior G a) p := same.symm ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qv,(mem_inter.mp vm).2⟩
      exact neighbor_independent G sat.prop p w v wm (mem_inter.mp vp).1 ((G.mem_neighborFinset w v).mp (mem_inter.mp vm).1)
    · have wb : w∈exterior G a := mem_compl.mpr fun h => away G pb ((mem_union.mp h).resolve_left wa) pw
      exact (mem_inter.mp (same ▸ (mem_inter.mpr ⟨wm,wb⟩ : w∈mask G (exterior G a) p) : w∈mask G (exterior G a) q)).1
  exact Subset.antisymm (dir xb yb eq) (dir yb xb eq.symm)

/-- Count distinct global rows from exterior rows. At 24 edges at most
three common neighbours have a row of size below five in the exterior. -/
theorem count (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (a : V) (F : Frame G (N G a) (exterior G a)) (cap : ∀ x,G.degree x≤8)
    (mass : edgesOn G (exterior G a)=24) (C : Finset (Finset V))
    (covers : ∀ w∈N G a,(mask G (exterior G a) w).card=5 → mask G (exterior G a) w∈C) :
    (univ.image (N G)).card≤1+(exterior G a|>.image (mask G (exterior G a))).card+3+C.card := by
  classical
  let A := N G a
  let B := exterior G a
  let T := twins G a
  let L := A.filter fun w => G.degree w<8
  have F' : Frame G A B := F
  have capA := sum_le_sum (s:=A) (fun w _ => show G.degree w+(if G.degree w<8 then 1 else 0)≤8 by
    have := cap w; split <;> omega)
  rw [sum_add_distrib,sum_boole,sum_const,Nat.nsmul_eq_mul] at capA
  change (∑ w∈A,G.degree w)+L.card≤A.card*8 at capA
  have sa := F'.sumA
  change edgesOn G B=24 at mass
  have sizeA := F'.sizeA
  have lc : L.card≤3 := by omega
  have inA : A.image (N G)⊆L.image (N G)∪C.image (fun P => T∪P) := by
    intro R h
    obtain ⟨w,wa,rfl⟩ := mem_image.mp h
    by_cases low : G.degree w<8
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨wa,low⟩))
    · have hi := cap w; have d := F'.degreeA w wa
      exact mem_union_right _ (mem_image.mpr ⟨_,covers w wa (by change (mask G B w).card=5; omega),(common_row G sat.prop wa).symm⟩)
  have cntA := (card_le_card inA).trans (card_union_le _ _)
  have iL := card_image_le (s:=L) (f:=N G)
  have iC := card_image_le (s:=C) (f:=fun P => T∪P)
  have cntB : (B.image (N G)).card≤(B.image (mask G B)).card := by
    apply card_le_card_of_injOn (fun R => R∩B)
    · intro R h; obtain ⟨x,xb,rfl⟩ := mem_image.mp h; exact mem_image_of_mem _ xb
    · intro R h S j eq
      obtain ⟨x,xb,rfl⟩ := mem_image.mp h; obtain ⟨y,yb,rfl⟩ := mem_image.mp j
      exact lift_twins G sat xb yb eq
  have all : (A∪T)∪B=univ := union_compl _
  have iT : T.image (N G)⊆{N G a} := by
    intro R h; obtain ⟨w,wt,rfl⟩ := mem_image.mp h
    exact mem_singleton.mpr (mem_filter.mp wt).2
  have cntT := card_le_card iT
  rw [card_singleton] at cntT
  rw [←all,image_union,image_union]
  have h := card_union_le ((A.image (N G))∪T.image (N G)) (B.image (N G))
  have j := card_union_le (A.image (N G)) (T.image (N G))
  change _≤1+(B.image (mask G B)).card+3+C.card
  omega

#print axioms dominates
#print axioms lift_twins
#print axioms count
end Erdos23AdjacentNine.ExteriorTypes85
