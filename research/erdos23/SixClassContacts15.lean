import SixClasses15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixClassContacts15
open SixClasses15
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private N S symN from Deficit85
open private mask mask_add neighbor_independent equal_of_neighbor_subset from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : Case G p)
include K

theorem class_size {t} (tr : t∈repeated G) : (twins G t).card=2 ∨ (twins G t).card=3 := by
  have cls := (SmallerProfiles85.remaining_profiles_85 G K.sat K.order K.mass K.cap (threshold G K) p K.dp K.bad).1
  rw [FiveTripleClasses15.repeated_fibre G tr]
  exact cls _ (mem_image_of_mem _ tr)

theorem two_contacts {u t} (tr : t∈repeated G) (ut : G.Adj u t) : 2≤(mask G (repeated G) u).card := by
  have sub : twins G t⊆mask G (repeated G) u := by
    intro v vm
    have row : N G v=N G t := (mem_filter.mp vm).2
    have rep := FiveTripleClasses15.repeated_fibre G tr ▸ vm
    exact mem_inter.mpr ⟨symN G (row.symm ▸ (G.mem_neighborFinset _ _).mpr ut.symm),(mem_filter.mp rep).1⟩
  have size := class_size G K tr
  have le := card_le_card sub; omega

/-- An isolated repeated type would see eight of the nine singletons.
The omitted singleton would have to see all five full singletons and
another low singleton, as well as at least two repeated vertices. -/
theorem touches_repeated {h} (hr : h∈repeated G) : (mask G (repeated G) h).Nonempty := by
  classical
  let U := fullSingles G
  let A := N G h
  let B := S G
  let L := low G
  obtain ⟨_,nine,four,sub,five,_⟩ := counts G K
  have full := repeated_full G K hr
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans full
  by_contra! empty
  have ab : A⊆B := by
    intro i im; by_contra off
    exact notMem_empty i (empty ▸ (mem_inter.mpr ⟨im,mem_compl.mpr off⟩ : i∈mask G (repeated G) h))
  have size : (B\A).card=1 := by rw [card_sdiff_of_subset ab,show B.card=9 from nine,ac]
  obtain ⟨z,eq⟩ := card_eq_one.mp size
  have za : z∈B\A := eq.symm ▸ mem_singleton_self z
  have inside {i} (ib : i∈B) (ne : i≠z) : i∈A := by
    by_contra im; exact ne (mem_singleton.mp (eq ▸ (mem_sdiff.mpr ⟨ib,im⟩ : i∈B\A)))
  have force {u i} (ua : u∈A) (ib : i∈B) (ui : G.Adj u i) : i=z := by
    by_contra ne
    exact neighbor_independent G K.sat.prop h u i ua (inside ib ne) ui
  have only {u} (um : u∈U) (uz : u≠z) : ((N G u).filter (fun i => G.degree i<8))={z} := by
    have lo := (low_contact G K um).1
    apply eq_of_subset_of_card_le _ (by rw [card_singleton]; exact lo)
    intro i im
    obtain ⟨iu,di⟩ := mem_filter.mp im
    exact mem_singleton.mpr (force (inside (mem_sdiff.mp um).1 uz) (sub (mem_filter.mpr ⟨mem_univ _,di⟩)) ((G.mem_neighborFinset _ _).mp iu))
  have existsOther : ¬U⊆{z} := fun m => by have c := (card_le_card m).trans_eq (card_singleton z); change U.card=5 at five; omega
  obtain ⟨u,um,off⟩ := not_subset.mp existsOther
  have one := only um (fun e => off (mem_singleton.mpr e))
  have mzu : z∈(N G u).filter (fun i => G.degree i<8) := one.symm ▸ mem_singleton_self z
  have dz : G.degree z<8 := (mem_filter.mp mzu).2
  have zl : z∈L := mem_filter.mpr ⟨mem_univ _,dz⟩
  have uz (v) (vm : v∈U) : v∈N G z := by
    have ne : v≠z := fun e => (mem_sdiff.mp vm).2 (e ▸ zl)
    have mzv : z∈(N G v).filter (fun i => G.degree i<8) := (only vm ne).symm ▸ mem_singleton_self z
    exact symN G (mem_filter.mp mzv).1
  obtain ⟨w,pw,dw⟩ := (low_contact G K um).2 ((congrArg card one).trans (card_singleton z))
  have pl : p∈L := mem_filter.mpr ⟨mem_univ _,by have d := K.dp; omega⟩
  have wl : w∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have adjacentLow : ∃ v∈L,v∈N G z := by
    by_cases e : p=z
    · exact ⟨w,wl,e ▸ (G.mem_neighborFinset _ _).mpr pw⟩
    · have wz := force (inside (sub pl) e) (sub wl) pw
      exact ⟨p,pl,wz ▸ (G.mem_neighborFinset _ _).mpr pw.symm⟩
  obtain ⟨v,vl,vz⟩ := adjacentLow
  have lb := card_le_card (show insert v U⊆mask G B z from
    insert_subset (mem_inter.mpr ⟨vz,sub vl⟩) (fun i im => mem_inter.mpr ⟨uz i im,(mem_sdiff.mp im).1⟩))
  rw [card_insert_of_notMem (show v∉U from fun m => (mem_sdiff.mp m).2 vl),show U.card=5 from five] at lb
  have more : ¬N G z⊆A := by
    intro subset
    have eq' := equal_of_neighbor_subset G K.sat subset
    have c := congrArg card eq'
    change (N G z).card=(N G h).card at c
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,full] at c; omega
  obtain ⟨t,tz,ta⟩ := not_subset.mp more
  have tr : t∈repeated G := mem_compl.mpr fun m => ta (inside m ((G.mem_neighborFinset _ _).mp tz).ne.symm)
  have two := two_contacts G K tr ((G.mem_neighborFinset _ _).mp tz)
  have total := mask_add G z B Bᶜ disjoint_compl_right
  rw [union_compl,show mask G univ z=N G z from inter_univ _,G.card_neighborFinset_eq_degree] at total
  change G.degree z=(mask G B z).card+(mask G (repeated G) z).card at total
  omega

#print axioms two_contacts
#print axioms touches_repeated
end Erdos23AdjacentNine.SixClassContacts15
