import CentreCover22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourOverlapOutside22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open private N from Deficit85
open private mask Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- When two nonadjacent exterior 5-centres have different neighbourhoods, an
edge outside both neighbourhoods and both centres already forces a good cut. -/
theorem independent (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (m : edgesOn G (exterior G a)=22) {p q : V} (pb : p∈exterior G a) (qb : q∈exterior G a)
    (ne : p≠q) (non : ¬G.Adj p q)
    (dp : (mask G (exterior G a) p).card=5) (dq : (mask G (exterior G a) q).card=5)
    (diff : mask G (exterior G a) p≠mask G (exterior G a) q)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := exterior G a
    Independent G (B\((mask G B p∪mask G B q)∪{p,q})) := by
  classical
  let B := exterior G a
  let X := mask G B p
  let Y := mask G B q
  have F := TripleExteriorFrame85.frame G tri order mass a deg three
  have gp := (FivePairOverlap22.full G F cap m pb qb ne non dp dq bad).1
  obtain ⟨v,_,_,hit⟩ := CentreCover22.star G tri order mass cap a deg three m pb dp gp
  have notsub : ¬Y⊆X := fun s => diff (eq_of_subset_of_card_le s (dp.trans dq.symm).le).symm
  obtain ⟨y,ym,yx⟩ := not_subset.mp notsub
  have qd : q∈B\X := mem_sdiff.mpr ⟨qb,fun h => non ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
  have yd : y∈B\X := mem_sdiff.mpr ⟨(mem_inter.mp ym).2,yx⟩
  have forced := hit q qd y yd ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  change Independent G (B\((X∪Y)∪{p,q}))
  intro r hr s hs edge
  have outside {k : V} (h : k∈B\((X∪Y)∪{p,q})) : k∈B\X ∧ k≠q ∧ k≠y := by
    obtain ⟨kb,off⟩ := mem_sdiff.mp h
    refine ⟨mem_sdiff.mpr ⟨kb,fun x => off (mem_union_left _ (mem_union_left _ x))⟩,?_,?_⟩
    · rintro rfl; exact off (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
    · rintro rfl; exact off (mem_union_left _ (mem_union_right _ ym))
  obtain ⟨rd,rq,ry⟩ := outside hr
  obtain ⟨sd,sq,sy⟩ := outside hs
  rcases forced with rfl|rfl <;> exact (hit _ rd _ sd edge).elim (by assumption) (by assumption)

#print axioms independent
end Erdos23AdjacentNine.FourOverlapOutside22
