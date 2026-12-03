import FiveTraceBags16

/-! Enumerate the multisets of seven labelled traces without identifying
permutations of the four pair classes. An active block has two opposite
sides, with each vertex meeting exactly its required number of partners. -/
open Finset
namespace Erdos23AdjacentNine.FiveCatalogue16
open FiveBlock16
open private alphabet coverage options from FiveBlock16
abbrev Bag := Multiset Trace

private def smallerSides := (range 4).biUnion fun k => alphabet.toFinset.powersetCard k

private def oppositeSides (X : Side) := (options X).powerset.filter fun Y =>
  X.card≤Y.card ∧ X.card+Y.card≤7 ∧ ∀ t∈X,demand t=partners t Y

def blocks : Finset Bag := smallerSides.biUnion fun X =>
  (oppositeSides X).image fun Y => X.val+Y.val

attribute [local irreducible] smallerSides oppositeSides blocks

private theorem small_mem (X Y : Side) (xy : X.card≤Y.card) (room : X.card+Y.card≤7)
    (ax : exactSide X Y) (ay : exactSide Y X) : X.val+Y.val∈blocks := by
  have xm : X∈smallerSides := by
    rw [smallerSides]; exact mem_biUnion.mpr ⟨X.card,mem_range.mpr (by omega),
    mem_powersetCard.mpr ⟨fun t tm => List.mem_toFinset.mpr (coverage t (ax t tm).1),rfl⟩⟩
  have ym : Y∈oppositeSides X := by
    rw [oppositeSides]; exact mem_filter.mpr ⟨mem_powerset.mpr (fun t tm =>
    mem_filter.mpr ⟨List.mem_toFinset.mpr (coverage t (ay t tm).1),(ay t tm).2⟩),
    xy,room,fun t tm => (ax t tm).2⟩
  rw [blocks]; exact mem_biUnion.mpr ⟨X,xm,mem_image_of_mem _ ym⟩

theorem block_mem (X Y : Side) (room : X.card+Y.card≤7) (ax : exactSide X Y) (ay : exactSide Y X) :
    X.val+Y.val∈blocks ∧ (X.val+Y.val=0 ∨ 3≤(X.val+Y.val).card) := by
  wlog xy : X.card≤Y.card generalizing X Y
  · simpa only [add_comm] using this Y X (by omega) ay ax (by omega)
  refine ⟨small_mem X Y xy room ax ay,?_⟩
  have h := oriented_shapes X Y xy room ax ay
  unfold shape at h
  by_cases em : X.card+Y.card=0
  · left; apply Multiset.card_eq_zero.mp
    rw [Multiset.card_add]; exact em
  · right; rw [Multiset.card_add]; change 3≤X.card+Y.card; omega

private def active : Finset Bag := (blocks.biUnion fun a =>
  ((blocks.filter fun b => a.card+b.card≤7).image (fun b => a+b))).erase 0

private def isoTrace : Finset Trace := {{1,2,3},{1,2,4},{1,3,4},{2,3,4}}
private theorem iso_iff : ∀ t : Trace,weight t=6 ↔ t∈isoTrace := by decide +kernel

private def isolated : ℕ → Finset Bag
  | 0 => {0}
  | n+1 => (isolated n).biUnion fun b => isoTrace.image fun t => t::ₘb

private theorem isolated_mem (b : Bag) (all : ∀ t∈b,weight t=6) : b∈isolated b.card := by
  induction b using Multiset.induction_on with
  | empty => exact mem_singleton_self _
  | cons t b ih =>
    have tm := (iso_iff t).mp (all t (Multiset.mem_cons_self ..))
    have bm := ih (fun u um => all u (Multiset.mem_cons_of_mem um))
    rw [Multiset.card_cons,isolated]; exact mem_biUnion.mpr ⟨b,bm,mem_image_of_mem _ tm⟩

def catalogue : Finset Bag := active.biUnion fun a => (isolated (7-a.card)).image (fun b => a+b)

attribute [local irreducible] active catalogue

private theorem active_pair (a b : Bag) (am : a∈blocks) (bm : b∈blocks) (room : a.card+b.card≤7)
    (pos : a+b≠0) : a+b∈active := by
  rw [active]; exact mem_erase.mpr ⟨pos,mem_biUnion.mpr ⟨a,am,mem_image_of_mem _ (mem_filter.mpr ⟨bm,room⟩)⟩⟩

/-- Three pairs of opposite sides and the isolated traces exhaust every
seven-row configuration with at least one active vertex. -/
theorem gather (a b c q : Bag) (am : a∈blocks) (bm : b∈blocks) (cm : c∈blocks)
    (ac : a=0 ∨ 3≤a.card) (bc : b=0 ∨ 3≤b.card) (cc : c=0 ∨ 3≤c.card)
    (nonempty : a+b+c≠0) (seven : (a+b+c+q).card=7) (quiet : ∀ t∈q,weight t=6) :
    a+b+c+q∈catalogue := by
  simp only [Multiset.card_add] at seven
  have ab : a+b+c∈active := by
    rcases ac with ha|ha
    · subst a; simp only [zero_add] at nonempty seven ⊢
      exact active_pair b c bm cm (by simp at seven; omega) nonempty
    rcases bc with hb|hb
    · subst b; simp only [add_zero] at nonempty ⊢
      exact active_pair a c am cm (by omega) nonempty
    rcases cc with hc|hc
    · subst c; simp only [add_zero] at nonempty ⊢
      exact active_pair a b am bm (by omega) nonempty
    omega
  have eq : 7-(a+b+c).card=q.card := by simp only [Multiset.card_add]; omega
  rw [catalogue]; exact mem_biUnion.mpr ⟨_,ab,mem_image_of_mem _ (eq.symm ▸ isolated_mem q quiet)⟩

#print axioms gather
end Erdos23AdjacentNine.FiveCatalogue16
