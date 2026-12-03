import TripleProfileFrontier85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixClasses15
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private N S from Deficit85
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Case (p : V) : Prop where
  sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G
  order : Fintype.card V=22
  mass : G.edgeFinset.card=85
  cap : ∀ x,G.degree x≤8
  types : (univ.image (N G)).card=15
  dp : G.degree p=5
  six : ((repeated G).image (N G)).card=6
  bad : ¬∃ col : V → Bool,lossOn G univ col≤34

noncomputable abbrev low := univ.filter fun x => G.degree x<8
noncomputable abbrev fullSingles := S G\low G

variable {p : V} (K : Case G p)
include K
theorem threshold : 14≤(univ.image (N G)).card := by rw [K.types]; decide
theorem repeated_full {v} (vr : v∈repeated G) : G.degree v=8 :=
  full_repeat G K.sat K.order K.mass K.cap (threshold G K) p K.dp K.bad _ vr

theorem counts : (repeated G).card=13 ∧ (S G).card=9 ∧ (low G).card=4 ∧
    low G⊆S G ∧ (fullSingles G).card=5 ∧ (TripleProfileFrontier85.tripleTypes G).card=1 := by
  obtain ⟨_,h|h⟩ := SmallerProfiles85.remaining_profiles_85 G K.sat K.order K.mass K.cap (threshold G K) p K.dp K.bad
  · have pc : (repeated G).card=((repeated G).image (N G)).card+7 := h.2.2.2.1
    have tc : ((repeated G).image (N G)).card+(TripleProfileFrontier85.tripleTypes G).card=7 := h.2.2.2.2
    rw [K.six] at pc tc
    have localCounts := ContactBudget85.low_contact_budget_85 G K.sat K.order K.mass K.cap (threshold G K) p K.dp K.bad
    have lc : (low G).card=4 := localCounts.1
    have sub : low G⊆S G := localCounts.2.1
    have comp := card_compl_add_card (S G)
    change (repeated G).card+(S G).card=Fintype.card V at comp
    rw [K.order] at comp
    refine ⟨pc,by omega,lc,sub,?_,by omega⟩
    rw [fullSingles,card_sdiff_of_subset sub,lc]; omega
  · have n : (univ.image (N G)).card=14 := h.1
    rw [K.types] at n; contradiction

theorem low_contact {u} (um : u∈fullSingles G) :
    let I := (N G u).filter fun i => G.degree i<8
    1≤I.card ∧ (I.card=1 → ∃ v,G.Adj p v ∧ G.degree v=7) := by
  have du : G.degree u=8 := by
    have hi := K.cap u
    by_contra e; exact (mem_sdiff.mp um).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have c := TripleContact85.one_or_two_contacts_at_five_85 G K.sat K.order K.mass K.cap (threshold G K) p K.dp u du
    (mem_filter.mp (mem_sdiff.mp um).1).2 K.bad
  exact ⟨c.1,c.2.2⟩

#print axioms counts
#print axioms low_contact
end Erdos23AdjacentNine.SixClasses15
