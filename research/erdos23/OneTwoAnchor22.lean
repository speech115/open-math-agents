import TwoThreeCut22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OneTwoAnchor22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame exterior)
open TwentyThreeShores85 (Shores swap)
open ExteriorRowMove85 (fiber)
open private mask Independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- With (1,2) contacts, the universal endpoint on Y has only one A
neighbour, whose four-vertex row contains z and the unmarked Y vertices.
The four other Y vertices are full. -/
theorem full_shore {A B X Y : Finset V} {z s} (tri : G.CliqueFree 3)
    (F : Frame G A B) (L : Shores G B X Y z) (ia : Independent G A)
    (cap : ∀ x,G.degree x≤8) (floor : ∀ x,6≤G.degree x)
    (dom : SingleContact23.Dominates G A B) (mass : edgesOn G B=22)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (sy : s∈Y) (anchor : mask G B s=X) (u : (mask G X z).card=1) (v : (mask G Y z).card=2) :
    G.degree s=6 ∧ (∀ y∈Y.erase s,G.degree y=8) ∧
      ∀ w∈A,G.degree w<8 → mask G B w=ContactLedger22.withZ G Y z := by
  classical
  let E := fiber G A B (ContactLedger22.withZ G Y z)
  let D := A.filter fun w => G.degree w<8
  have sz : (ContactLedger22.withZ G Y z).card=4 := by
    have zy : z∉Y\mask G Y z := fun k => L.out (mem_union_right _ (mem_sdiff.mp k).1)
    rw [ContactLedger22.withZ,card_insert_of_notMem zy,card_sdiff_of_subset (show mask G Y z⊆Y from inter_subset_right),L.ys,v]
  have sub : E⊆D := by
    intro w h
    obtain ⟨wa,row⟩ := mem_filter.mp h
    have d := F.degreeA w wa
    rw [row,sz] at d
    exact mem_filter.mpr ⟨wa,by omega⟩
  have data := (ContactLedger22.rows G F cap mass).1
  change D.card≤1 at data
  have bound := card_le_card sub
  have lim := (card_le_card (ContactLedger22.anchor_rows G tri (swap G L) dom anchor)).trans (card_union_le ..)
  change (mask G A s).card≤(fiber G A B Y).card+E.card at lim
  have yb : Y⊆B := L.cover ▸ subset_trans subset_union_right subset_union_left
  have ds := F.degreeB s (yb sy)
  rw [anchor,L.xs] at ds
  have total := (ContactLedger22.budget G F (swap G L) ia cap mass bad).2
  rw [u] at total
  have eq := sum_erase_add Y (fun x => G.degree x) sy
  have hi := sum_le_sum (s:=Y.erase s) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem sy,L.ys] at hi
  have lo := floor s
  have ed := eq_of_subset_of_card_le sub (show D.card≤E.card by omega)
  refine ⟨by omega,?_,fun w wa low => (mem_filter.mp (ed.symm ▸ (mem_filter.mpr ⟨wa,low⟩ : w∈D) : w∈E)).2⟩
  apply (sum_eq_sum_iff_of_le (s:=Y.erase s) (fun x (_ : x∈Y.erase s) => cap x)).mp
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem sy,L.ys]; omega

/-- A column away from the endpoint must have a missing X neighbour if
it is unmarked: otherwise maximality makes it a twin of the endpoint. -/
theorem missing (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (a : V) {X Y : Finset V} {z s y} (L : Shores G (exterior G a) X Y z)
    (sy : s∈Y) (anchor : mask G (exterior G a) s=X) (ds : G.degree s=6)
    (ym : y∈Y) (dy : G.degree y=8) (off : y∉mask G Y z) :
    ∃ x∈X,¬G.Adj x y := by
  classical
  by_contra! all
  have row := AnchorDegrees22.row G L ym
  have no : ¬G.Adj y z := fun e => off (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,ym⟩)
  rw [if_neg no,union_empty,filter_true_of_mem all] at row
  have yb : Y⊆exterior G a := L.cover ▸ subset_trans subset_union_right subset_union_left
  have eq := ExteriorTypes85.lift_twins G sat (yb ym) (yb sy) (row.trans anchor.symm)
  have n := congrArg Finset.card eq
  simp only [N,card_neighborFinset_eq_degree] at n
  omega

#print axioms full_shore
#print axioms missing
end Erdos23AdjacentNine.OneTwoAnchor22
