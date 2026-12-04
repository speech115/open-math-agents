import ThreeCommonCut22
import RowBound85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullRowDiversity22
open FiveTotals16 (edgesOn)
open TwinRegion85 (twins)
open TripleExteriorFrame85 (exterior)
open ExteriorRowMove85 (fiber)
open private N from Deficit85
open private mask from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- No five-vertex exterior row occurs three times on the common-neighbour side
of a counterexample. Its twin class has size at most three, and equality would
give a second full triple. -/
theorem copies (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (P : Finset V) (five : P.card=5) :
    (fiber G (N G a) (exterior G a) P).card≤2 := by
  classical
  let R := fiber G (N G a) (exterior G a) P
  by_contra! large
  change 2<R.card at large
  obtain ⟨w,wm⟩ := card_pos.mp (show 0<R.card by omega)
  obtain ⟨wa,row⟩ := mem_filter.mp wm
  change mask G (exterior G a) w=P at row
  have cls := FullRowCopies22.exact_class G sat.prop wa
  rw [row] at cls
  change twins G w=R at cls
  have hi := RowBound85.twin_cap_85 G sat.prop order mass cap bad w (twins G w)
    (fun _ h => (mem_filter.mp h).2)
  rw [cls] at hi
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have dw := F.degreeA w wa
  rw [row,five] at dw
  have diff : N G a≠N G w := fun eq => G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (eq ▸ wa : w∈N G w))
  exact bad (TwoFullTriples85.cut G sat order mass cap many diff deg dw three (by rw [cls]; omega))

/-- Seven full rows in the 22-edge exterior require at least four distinct
independent, dominating five-sets. The rows arise at actual vertices of A. -/
theorem four (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := N G a
    let B := exterior G a
    ∃ w∈A,(mask G B w).card=4 ∧ (∀ x∈A.erase w,(mask G B x).card=5) ∧
      4≤((A.erase w).image (mask G B)).card := by
  classical
  let A := N G a
  let B := exterior G a
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  obtain ⟨w,wa,short,full⟩ := TwoFivesNormalize22.short_row G F cap m
  let D := A.erase w
  let C := D.image (mask G B)
  have seven : D.card=7 := by rw [show D=A.erase w from rfl,card_erase_of_mem wa,F.sizeA]
  have bound (P) (h : P∈C) : (D.filter fun x => mask G B x=P).card≤2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    apply (card_le_card (t:=fiber G A B (mask G B x)) _).trans
      (copies G sat order mass cap many a deg three bad _ (full x hx))
    intro y hy
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hy).1).2,(mem_filter.mp hy).2⟩
  have sum := sum_le_sum bound
  have total : ∑ P∈C,(D.filter fun x => mask G B x=P).card=D.card :=
    card_eq_sum_card_fiberwise (f:=mask G B) (fun x hx => mem_image_of_mem _ hx) |>.symm
  rw [total,seven,sum_const,Nat.nsmul_eq_mul] at sum
  exact ⟨w,wa,short,full,by change 4≤C.card; omega⟩

#print axioms copies
#print axioms four
end Erdos23AdjacentNine.FullRowDiversity22
