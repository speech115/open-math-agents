import MixedSeparator15

/-! Two triple classes and three double classes in the five-type quotient. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveTripleClasses15
open TwinRegion85
open RepeatedLayout15 (repeated)
open private N S symN from Deficit85
open private same_adj from FourCycleExcluded15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem repeated_fibre {x} (xp : x∈repeated G) :
    twins G x=(repeated G).filter (fun y => N G y=N G x) := by
  ext y
  exact ⟨fun h => mem_filter.mpr ⟨mem_compl.mpr fun sy => mem_compl.mp xp
    ((mem_filter.mp sy).2 x (mem_filter.mp h).2.symm ▸ sy),(mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩

/-- The two triple representatives account for six repeated vertices.
Each of the six others belongs to a double class. -/
theorem two_triples_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (five : ((repeated G).image (N G)).card=5) (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) :
    (repeated G).card=12 ∧ ∃ a∈repeated G,∃ b∈repeated G,N G a≠N G b ∧
      (twins G a).card=3 ∧ (twins G b).card=3 ∧ ∀ x∈repeated G\ends G a b,(twins G x).card=2 := by
  classical
  let P := repeated G
  let J := P.image (N G)
  let size := fun Y : Finset V => (P.filter fun x => N G x=Y).card
  let T := J.filter fun Y => size Y=3
  have ht : 14≤(univ.image (N G)).card := by omega
  obtain ⟨cls,poss⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap ht p dp bad
  change ∀ Y∈J,size Y=2 ∨ size Y=3 at cls
  change ((_ = 15 ∧ _ ∧ _ ∧ P.card=J.card+7 ∧ J.card+T.card=7) ∨ (_ = 14 ∧ _)) at poss
  change J.card=5 at five
  obtain ⟨pc,tc⟩ : P.card=12 ∧ T.card=2 := by
    rcases poss with h|h
    · obtain ⟨_,_,_,n,t⟩ := h; omega
    · have n : (univ.image (N G)).card=14 := h.1; omega
  obtain ⟨A,B,ab,eq⟩ := card_eq_two.mp tc
  have am : A∈T := eq ▸ mem_insert_self A {B}
  have bm : B∈T := eq ▸ mem_insert_of_mem (mem_singleton_self B)
  obtain ⟨a,ap,ar⟩ := mem_image.mp (mem_filter.mp am).1
  obtain ⟨b,bp,br⟩ := mem_image.mp (mem_filter.mp bm).1
  have ts {x} (xp : x∈P) : (twins G x).card=size (N G x) := congrArg card (repeated_fibre G xp)
  refine ⟨pc,a,ap,b,bp,fun h => ab (ar.symm.trans (h.trans br)),(ts ap).trans (ar.symm ▸ (mem_filter.mp am).2),
    (ts bp).trans (br.symm ▸ (mem_filter.mp bm).2),?_⟩
  intro x xm
  obtain ⟨xp,ne⟩ := mem_sdiff.mp xm
  rw [ts xp]
  have xj : N G x∈J := mem_image_of_mem _ xp
  apply (cls _ xj).resolve_right
  intro h
  have v : N G x∈T := mem_filter.mpr ⟨xj,h⟩
  rcases mem_insert.mp (eq ▸ v : N G x∈{A,B}) with ha|hb
  · exact ne (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha.trans ar.symm⟩))
  · exact ne (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_singleton.mp hb).trans br.symm⟩))

/-- When all common-neighbour classes have size at most two, four vertices
of at most two types must consist of two whole double classes. -/
private theorem all_repeated (X : Finset V) (xc : X.card=4) (few : (X.image (N G)).card≤2)
    (bound : ∀ x∈X,(twins G x).card≤2) : X⊆repeated G := by
  classical
  intro x xm
  apply mem_compl.mpr
  intro sx
  let J := X.image (N G)
  let K := J.erase (N G x)
  have jx : N G x∈J := mem_image_of_mem _ xm
  have kc : K.card≤1 := by rw [show K=J.erase _ from rfl,card_erase_of_mem jx]; change J.card≤2 at few; omega
  let Y := X.erase x
  have yc : Y.card=3 := by rw [show Y=X.erase x from rfl,card_erase_of_mem xm,xc]
  have yk (v) (vm : v∈Y) : N G v∈K := mem_erase.mpr ⟨fun eq => ne_of_mem_erase vm ((mem_filter.mp sx).2 v eq),mem_image_of_mem _ (mem_of_mem_erase vm)⟩
  obtain ⟨v,vm⟩ := card_pos.mp (show 0<Y.card by omega)
  have singleton := eq_of_subset_of_card_le (singleton_subset_iff.mpr (yk v vm)) (by rw [card_singleton]; exact kc)
  have sub : Y⊆twins G v := fun i im => mem_filter.mpr ⟨mem_univ _,mem_singleton.mp (singleton.symm ▸ yk i im)⟩
  have lim := (card_le_card sub).trans (bound v (mem_of_mem_erase vm)); omega

private theorem full_repeat (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (ht : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) (v) (vp : v∈repeated G) : G.degree v=8 := by
  have low := (ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad).2.1
  have c := cap v
  by_contra off
  exact mem_compl.mp vp (low (mem_filter.mpr ⟨mem_univ _,by omega⟩))

#print axioms two_triples_85
end Erdos23AdjacentNine.FiveTripleClasses15
