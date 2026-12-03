import PairTransversal15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SingletonTreeBudget15
open SixClasses15
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask mask_add FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : Case G p)
include K

/-- At least seven incidences in the singleton graph are at low vertices.
If fewer than seven edges run from full to low vertices, one full vertex
has a unique low neighbour, forcing an edge between two low vertices. -/
theorem low_incidences :
    7≤2*edgesOn G (low G)+∑ x∈fullSingles G,(mask G (low G) x).card := by
  classical
  let L := low G
  let U := fullSingles G
  have five : U.card=5 := (counts G K).2.2.2.2.1
  have eq (u) : mask G L u=(N G u).filter (fun v => G.degree v<8) := by
    ext v; simp [mask,L,low]
  have one (u) (um : u∈U) : 1≤(mask G L u).card := (eq u).symm ▸ (low_contact G K um).1
  have fiveCross := sum_le_sum (s:=U) one
  rw [sum_const,Nat.nsmul_eq_mul,five] at fiveCross
  change 7≤2*edgesOn G L+∑ x∈U,(mask G L x).card
  by_cases many : 7≤∑ x∈U,(mask G L x).card
  · omega
  have small : ∃ x∈U,(mask G L x).card=1 := by
    by_contra! no
    have h := sum_le_sum (s:=U) (fun x xm => (show 2≤(mask G L x).card by have := one x xm; have := no x xm; omega))
    rw [sum_const,Nat.nsmul_eq_mul,five] at h; omega
  obtain ⟨u,um,hu⟩ := small
  obtain ⟨v,pv,dv⟩ := (low_contact G K um).2 ((congrArg card (eq u)).symm.trans hu)
  have pl : p∈L := mem_filter.mpr ⟨mem_univ _,by have := K.dp; omega⟩
  have vl : v∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have pos := card_pos.mpr (show (mask G L p).Nonempty from ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pv,vl⟩⟩)
  have lim := single_le_sum (f:=fun x => (mask G L x).card) (fun x _ => Nat.zero_le _) pl
  have vol : (∑ x∈L,(mask G L x).card)=2*edgesOn G L := FiveHighParts.induced_volume G L
  rw [vol] at lim; omega

/-- A full singleton missing the triple sees pairs on the repeated side.
Its positive singleton degree is therefore even and at least two. -/
theorem singleton_budget {a} (ar : a∈repeated G) (d : ℕ) (inner : (mask G (repeated G) a).card=2*d)
    (even : ∀ u,u∉N G a → 2 ∣ (mask G (repeated G) u).card) :
    5+d≤edgesOn G (S G) := by
  classical
  let L := low G
  let U := fullSingles G
  let P := repeated G
  have sub : L⊆S G := (counts G K).2.2.2.1
  have five : U.card=5 := (counts G K).2.2.2.2.1
  have dis : Disjoint L U := disjoint_sdiff
  have cover : L∪U=S G := union_sdiff_of_subset sub
  have part (u) : (mask G (S G) u).card+(mask G P u).card=G.degree u := by
    have h := mask_add G u (S G) P disjoint_compl_right
    simpa only [show S G∪P=univ from union_compl _,mask,inter_univ,G.card_neighborFinset_eq_degree] using h.symm
  have per (u) (um : u∈U) : 2≤(mask G (S G) u).card+(if u∈N G a then 1 else 0) := by
    have pos := (low_contact G K um).1
    have inc : (N G u).filter (fun v => G.degree v<8)⊆mask G (S G) u := fun v vm =>
      mem_inter.mpr ⟨(mem_filter.mp vm).1,sub (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp vm).2⟩)⟩
    have h := card_le_card inc
    by_cases yes : u∈N G a
    · rw [if_pos yes]; omega
    rw [if_neg yes]
    have du : G.degree u=8 := by
      have c := K.cap u; by_contra off
      exact (mem_sdiff.mp um).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    obtain ⟨k,hk⟩ := even u yes
    have split := part u
    change (mask G P u).card=2*k at hk
    omega
  have total := sum_le_sum (s:=U) per
  rw [sum_const,Nat.nsmul_eq_mul,five,sum_add_distrib,sum_boole,Nat.cast_id] at total
  have hit := card_le_card (show U.filter (fun u => u∈N G a)⊆mask G (S G) a from fun v vm =>
    mem_inter.mpr ⟨(mem_filter.mp vm).2,(mem_sdiff.mp (mem_filter.mp vm).1).1⟩)
  have pa := part a
  rw [repeated_full G K ar] at pa
  change (mask G P a).card=2*d at inner
  have decomp := PairTransversal15.edge_union G L U dis
  rw [cover] at decomp
  have vol : (∑ x∈U,(mask G U x).card)=2*edgesOn G U := FiveHighParts.induced_volume G U
  have uvol := sum_congr (s₁:=U) rfl (fun x _ => mask_add G x L U dis)
  rw [cover,sum_add_distrib,vol] at uvol
  have lowBound := low_incidences G K
  change 7≤2*edgesOn G L+∑ x∈U,(mask G L x).card at lowBound
  omega

#print axioms low_incidences
#print axioms singleton_budget
end Erdos23AdjacentNine.SingletonTreeBudget15
