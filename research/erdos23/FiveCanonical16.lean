import FiveCatalogueOrbit16

/-! A nonempty block has twelve forms up to permutation of the four pair
classes. A block of order three has six labelled forms. -/
open Finset
namespace Erdos23AdjacentNine.FiveCanonical16
open FiveBlock16 (Label Trace Side demand partners)
open FiveCatalogue16 (Bag blocks)
open FiveCatalogueOrbit16 (renamed)
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open private perm fixes from FiveCatalogueOrbit16
open private choose from_choose alphabet options from FiveBlock16
open private smallerSides oppositeSides from FiveCatalogue16

/-- Bit zero denotes the triple and bits one through four the pairs. -/
def decode (n : ℕ) : Trace := univ.filter fun j => n.testBit j.val
def bag (ns : List ℕ) : Bag := (ns.map decode : List Trace)
def forms : Finset Bag := {bag [3,5,24],
    bag [3,5,10,20],
    bag [1,2,5,12,20,24],
    bag [2,3,5,9,12,17],
    bag [2,5,5,9,17,24],
    bag [3,3,5,5,24,24],
    bag [3,3,5,9,20,24],
    bag [3,5,6,9,17,24],
    bag [1,3,5,6,9,10,12],
    bag [2,5,5,9,9,20,24],
    bag [2,5,5,9,12,17,24],
    bag [3,3,5,6,9,24,24]}
def three : Finset Bag := {bag [3,5,24],
    bag [3,9,20],
    bag [3,12,17],
    bag [5,9,18],
    bag [5,10,17],
    bag [6,9,17]}
def hasForm (b : Bag) := decide (∃ i j k,renamed (perm i j k) b∈forms)
private def blockOK (b : Bag) :=
  decide (b=0) || (hasForm b && decide (b.card≠3 ∨ b∈three))
/-- Return eight for an impossible size, above the full seven-row budget. -/
private def width : ℕ → ℕ → ℕ
  | 0,0 => 0
  | 1,2 => 2
  | 2,3 => 2
  | 2,4 | 2,5 | 2,7 => 4
  | 3,4 => 3
  | 3,5 | 3,6 => 4
  | _,_ => 8

private theorem width_of_shape {k h s : ℕ} (legal : FiveBlock16.shape k h s) : width k s=h := by
  unfold FiveBlock16.shape at legal
  rcases legal with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl|rfl|rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl|rfl⟩ <;> rfl

private def check (k : ℕ) (X : Side) :=
  let h := width k (FiveBlock16.sideEdges X)
  decide (7<h) || !allOn X (fun t => decide (demand t≤partners t (options X))) ||
    allOn ((options X).powersetCard h) (fun Y =>
      !allOn X (fun t => decide (demand t=partners t Y)) || blockOK (X.val+Y.val))

def normalizeBlocks := allOn (univ : Finset (Fin 4)) fun k => choose k.val alphabet (check k.val)

attribute [local irreducible] blocks smallerSides oppositeSides forms three alphabet options check normalizeBlocks
theorem block_forms (checked : normalizeBlocks=true) (b : Bag) (bm : b∈blocks) :
    b=0 ∨ ((∃ i j k,renamed (perm i j k) b∈forms) ∧ (b.card=3 → b∈three)) := by
  rw [blocks] at bm
  obtain ⟨X,xm,ym⟩ := mem_biUnion.mp bm
  obtain ⟨Y,ys,eq⟩ := mem_image.mp ym
  subst b
  rw [smallerSides] at xm
  obtain ⟨n,nm,xn⟩ := mem_biUnion.mp xm
  obtain ⟨sub,card⟩ := mem_powersetCard.mp xn
  let k : Fin 4 := ⟨n,mem_range.mp nm⟩
  rw [normalizeBlocks] at checked
  have ok := from_choose n alphabet _ (allOn_iff.mp checked k (mem_univ _)) X card (fun t tm => List.mem_toFinset.mp (sub tm))
  rw [oppositeSides] at ys
  obtain ⟨inside,xy,room,deg⟩ := mem_filter.mp ys
  have ax : FiveBlock16.exactSide X Y := by
    intro t tm
    have m : t∈alphabet := List.mem_toFinset.mp (sub tm)
    have small : ∀ u∈alphabet,FiveBlock16.weight u<6 := by unfold alphabet; decide +kernel
    exact ⟨small t m,deg t tm⟩
  have ay : FiveBlock16.exactSide Y X := by
    intro t tm
    have m := mem_powerset.mp inside tm
    rw [options] at m
    have small : ∀ u∈alphabet,FiveBlock16.weight u<6 := by unfold alphabet; decide +kernel
    exact ⟨small t (List.mem_toFinset.mp (mem_filter.mp m).1),(mem_filter.mp m).2⟩
  have wh : width k.val (FiveBlock16.sideEdges X)=Y.card := by
    change width n _=_; rw [←card]; exact width_of_shape (FiveBlock16.oriented_shapes X Y xy room ax ay)
  have enough : allOn X (fun t => decide (demand t≤partners t (options X)))=true := by
    apply allOn_iff.mpr; intro t tm
    apply decide_eq_true; rw [deg t tm]; exact card_le_card (filter_subset_filter _ (mem_powerset.mp inside))
  have enoughRoom : ¬7<width k.val (FiveBlock16.sideEdges X) := by omega
  simp only [check,enoughRoom,decide_false,enough,Bool.not_true,Bool.false_or] at ok
  have entry := allOn_iff.mp ok Y (mem_powersetCard.mpr ⟨mem_powerset.mp inside,wh.symm⟩)
  have d := allOn_iff.mpr (fun t tm => decide_eq_true (deg t tm))
  have good : blockOK (X.val+Y.val)=true := by simpa [d] using entry
  simp only [blockOK,hasForm,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
  exact good.imp_right (fun h => ⟨h.1,fun eq => h.2.resolve_left (not_not.mpr eq)⟩)

#print axioms block_forms
end Erdos23AdjacentNine.FiveCanonical16
