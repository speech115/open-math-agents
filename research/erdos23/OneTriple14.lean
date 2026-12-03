import TwoTripleCut14
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OneTriple14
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
  many : 14≤(univ.image (N G)).card
  dp : G.degree p=5
  bad : ¬∃ col : V → Bool,lossOn G univ col≤34

noncomputable abbrev low := univ.filter fun x => G.degree x<8
noncomputable abbrev fullSingles := S G\low G

variable {p : V} (K : Case G p)
include K
theorem repeated_full {v} (vr : v∈repeated G) : G.degree v=8 :=
  full_repeat G K.sat K.order K.mass K.cap K.many p K.dp K.bad _ vr

theorem counts : (repeated G).card=15 ∧ (S G).card=7 ∧ (low G).card=4 ∧
    low G⊆S G ∧ (fullSingles G).card=3 ∧ (TripleProfileFrontier85.tripleTypes G).card=1 := by
  obtain ⟨types,seven,one⟩ := TwoTripleCut14.only_one_triple G K.sat K.order K.mass K.cap K.many K.dp K.bad
  obtain ⟨_,big|small⟩ := SmallerProfiles85.remaining_profiles_85 G K.sat K.order K.mass K.cap K.many p K.dp K.bad
  case inl => have eq : (univ.image (N G)).card=15 := big.1; omega
  have pc : (repeated G).card=((repeated G).image (N G)).card+8 := small.2.2.2.1
  rw [seven] at pc
  have lows := ContactBudget85.low_contact_budget_85 G K.sat K.order K.mass K.cap K.many p K.dp K.bad
  have lc : (low G).card=4 := lows.1
  have sub : low G⊆S G := lows.2.1
  have comp := card_compl_add_card (S G)
  change (repeated G).card+(S G).card=Fintype.card V at comp
  rw [K.order] at comp
  refine ⟨pc,by omega,lc,sub,?_,one⟩
  rw [fullSingles,card_sdiff_of_subset sub,lc]; omega

theorem low_contact {u} (um : u∈fullSingles G) :
    let I := (N G u).filter fun i => G.degree i<8
    1≤I.card ∧ (I.card=1 → ∃ v,G.Adj p v ∧ G.degree v=7) := by
  have du : G.degree u=8 := by
    have hi := K.cap u
    by_contra e; exact (mem_sdiff.mp um).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have c := TripleContact85.one_or_two_contacts_at_five_85 G K.sat K.order K.mass K.cap K.many p K.dp u du
    (mem_filter.mp (mem_sdiff.mp um).1).2 K.bad
  exact ⟨c.1,c.2.2⟩

theorem class_size {t} (tr : t∈repeated G) : (twins G t).card=2 ∨ (twins G t).card=3 := by
  have cls := (SmallerProfiles85.remaining_profiles_85 G K.sat K.order K.mass K.cap K.many p K.dp K.bad).1
  rw [FiveTripleClasses15.repeated_fibre G tr]
  exact cls _ (mem_image_of_mem _ tr)

theorem triple_exists : ∃ a∈repeated G,(twins G a).card=3 := by
  have tc := (counts G K).2.2.2.2.2
  obtain ⟨Y,ym⟩ := card_pos.mp (show 0<(TripleProfileFrontier85.tripleTypes G).card by omega)
  obtain ⟨jm,three⟩ := mem_filter.mp ym
  obtain ⟨a,ar,rfl⟩ := mem_image.mp jm
  exact ⟨a,ar,(FiveTripleClasses15.repeated_fibre G ar) ▸ three⟩

theorem remaining_doubles {a} (ar : a∈repeated G) (ta : (twins G a).card=3) :
    let B := repeated G\twins G a
    ∀ Y∈B.image (N G),(B.filter fun v => N G v=Y).card=2 := by
  classical
  intro B Y ym
  obtain ⟨x,xb,rfl⟩ := mem_image.mp ym
  have xr := (mem_sdiff.mp xb).1
  have other : N G x≠N G a := fun eq => (mem_sdiff.mp xb).2 (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have eq : (B.filter fun v => N G v=N G x)=twins G x := by
    ext v
    refine ⟨fun m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩,fun m => ?_⟩
    have row := (mem_filter.mp m).2
    have rm := FiveTripleClasses15.repeated_fibre G xr ▸ m
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp rm).1,fun va => other (row.symm.trans (mem_filter.mp va).2)⟩,row⟩
  rw [eq]
  apply (class_size G K xr).resolve_right
  intro three
  obtain ⟨U,single⟩ := card_eq_one.mp (counts G K).2.2.2.2.2
  have only {i} (ir : i∈repeated G) (hi : (twins G i).card=3) : N G i=U := by
    rw [FiveTripleClasses15.repeated_fibre G ir] at hi
    exact mem_singleton.mp (single ▸ (mem_filter.mpr ⟨mem_image_of_mem _ ir,hi⟩ : N G i∈TripleProfileFrontier85.tripleTypes G))
  exact other ((only xr three).trans (only ar ta).symm)

#print axioms counts
#print axioms remaining_doubles
end Erdos23AdjacentNine.OneTriple14
