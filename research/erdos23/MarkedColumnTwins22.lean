import SingleHoleColumn22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MarkedColumnTwins22
open TripleExteriorFrame85 (exterior)
open TwentyThreeShores85 (Shores)
open BalancedHoles85 (extra)
open TwinRegion85 (twins)
open private mask neighbor_independent from AdjacentNine
open private N symN from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If all additional missing pairs lie at one unmarked Y vertex, the
marked Y vertices form an entire global twin class. -/
theorem exact_class (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (a : V) {X Y : Finset V} {z b t}
    (L : Shores G (exterior G a) X Y z) (anchor : mask G (exterior G a) t=Y)
    (unmarked : b∉mask G Y z) (column : ∀ e∈extra G X Y z,e.2=b)
    {j} (jm : j∈mask G Y z) : twins G j=mask G Y z := by
  classical
  let B := exterior G a
  have yb : Y⊆exterior G a := L.cover ▸ subset_trans subset_union_right subset_union_left
  have same {i} (im : i∈mask G Y z) : mask G B i=(X\mask G X z)∪{z} := by
    have iy := (mem_inter.mp im).2
    have zi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
    have eq : (X.filter fun k => G.Adj k i)=X\mask G X z := by
      ext k
      simp only [mem_filter,mem_sdiff]
      constructor
      · rintro ⟨kx,e⟩
        exact ⟨kx,fun h => neighbor_independent G sat.prop z k i (mem_inter.mp h).1 (mem_inter.mp im).1 e⟩
      · rintro ⟨kx,off⟩
        refine ⟨kx,?_⟩
        by_contra no
        rcases BalancedRows85.missing G (z:=z) kx iy no with forced|ex
        · exact off forced.1
        · exact unmarked (column _ ex ▸ im)
    rw [AnchorDegrees22.row G L iy,if_pos zi.symm,eq]
  have jy := (mem_inter.mp jm).2
  have jb := yb jy
  ext i
  constructor
  · intro h
    have eq := (mem_filter.mp h).2
    have ib : i∈B := by
      apply mem_compl.mpr
      intro inside
      apply mem_compl.mp jb
      rcases mem_union.mp inside with ia|it
      · exact mem_union_left _ (symN G (eq ▸ symN G ia))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq.symm.trans (mem_filter.mp it).2⟩)
    have tj : j∈N G t := (mem_inter.mp (anchor.symm ▸ jy : j∈mask G B t)).1
    have ti : i∈N G t := symN G (eq.symm ▸ symN G tj)
    have iy : i∈Y := anchor ▸ (mem_inter.mpr ⟨ti,ib⟩ : i∈mask G B t)
    exact mem_inter.mpr ⟨symN G (eq.symm ▸ symN G (mem_inter.mp jm).1),iy⟩
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,ExteriorTypes85.lift_twins G sat (yb (mem_inter.mp h).2) jb ((same h).trans (same jm).symm)⟩

#print axioms exact_class
end Erdos23AdjacentNine.MarkedColumnTwins22
