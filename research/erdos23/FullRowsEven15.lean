import FifteenTwoTriples85
import FifteenTripleCore85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullRowsEven15
open ThreeSixTraces85
open TwinRegion85 (twins)
open RepeatedLayout15 (repeated)
open SixTraceLabels15 (Label Labels trace size seen)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The parameters used by the colouring tables: nine singleton vertices and
six full-degree repeated classes, five doubles and one triple. -/
structure Profile (G : SimpleGraph V) where
  tripleRow : Finset V
  occurs : tripleRow∈(repeated G).image (N G)
  fibre : ∀ x∈repeated G,(twins G x).card=if N G x=tripleRow then 3 else 2
  full : ∀ x∈repeated G,G.degree x=8
  nine : (S G).card=9
  six : ((repeated G).image (N G)).card=6

theorem profile (K : Case G) (fifteen : (univ.image (N G)).card=15) : Nonempty (Profile G) := by
  classical
  obtain ⟨low,six,one,roots⟩ := FifteenTwoTriples85.remaining_profile K fifteen
  obtain ⟨T,unique⟩ := card_eq_one.mp one
  have tm : T∈TripleProfileFrontier85.tripleTypes G := unique ▸ mem_singleton_self _
  have nine := card_sdiff_of_subset low
  change (ThreeSixTraces85.roots G).card=(S G).card-(lows G).card at nine
  rw [roots,low_count K] at nine
  refine ⟨⟨T,(mem_filter.mp tm).1,?_,fun x xp => high K (fun m => mem_compl.mp xp (low m)),by omega,six⟩⟩
  intro x xp
  rw [FiveTripleClasses15.repeated_fibre G xp]
  by_cases h : N G x=T
  · rw [if_pos h,h]; exact (mem_filter.mp tm).2
  rw [if_neg h]
  obtain ⟨sizes,_⟩ := FifteenEvenRows85.multiplicities K
  apply (sizes (N G x) (mem_image_of_mem _ xp)).resolve_right
  intro three
  exact h (mem_singleton.mp (unique ▸ (mem_filter.mpr ⟨mem_image_of_mem _ xp,three⟩ : N G x∈TripleProfileFrontier85.tripleTypes G)))

variable (P : Profile G)
include P

/-- Number the triple first, preserving the chosen representatives. -/
theorem label_fixed (f : Label → V) (near : ∀ i,f i∈repeated G)
    (cover : ∀ x∈repeated G,∃ i,N G x=N G (f i)) (first : N G (f 0)=P.tripleRow) :
    ∃ M : Labels G,M.rep=f := by
  classical
  let D := repeated G
  have inj := CoveredShape15.injective_rows G f near cover P.six
  let label (x : V) := if h : x∈D then (cover x h).choose else (0 : Label)
  have row (x) (m : x∈D) : N G x=N G (f (label x)) := by simpa only [label,dif_pos m] using (cover x m).choose_spec
  refine ⟨⟨f,label,near,row,?_⟩,rfl⟩
  intro i
  have eq : (D.filter fun x => label x=i)=twins G (f i) := by
    ext x
    constructor
    · intro m; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2 ▸ row x (mem_filter.mp m).1⟩
    · intro m
      have xp := (mem_filter.mp (FiveTripleClasses15.repeated_fibre G (near i) ▸ m)).1
      exact mem_filter.mpr ⟨xp,inj ((row x xp).symm.trans (mem_filter.mp m).2)⟩
  rw [eq,P.fibre _ (near i)]
  have iff : N G (f i)=P.tripleRow ↔ i=0 := ⟨fun h => inj (h.trans first.symm),fun h => h ▸ first⟩
  simp [size,iff]

theorem label_shape (f : Label → V) (near : ∀ i,f i∈repeated G)
    (cover : ∀ x∈repeated G,∃ i,N G x=N G (f i)) (edge : Label → Label → Bool)
    (shape : ∀ i j,G.Adj (f i) (f j) ↔ edge i j=true) :
    ∃ (b : Label) (M : Labels G),∀ i,trace G M (M.rep i)=
      univ.filter (fun j => edge (PentagonTraceCodes15.swap b i) (PentagonTraceCodes15.swap b j)) := by
  classical
  obtain ⟨a,ap,at'⟩ := mem_image.mp P.occurs
  obtain ⟨b,ab⟩ := cover a ap
  let g (i : Label) := f (PentagonTraceCodes15.swap b i)
  have fc (x) (xp : x∈repeated G) : ∃ i,N G x=N G (g i) := by
    obtain ⟨i,h⟩ := cover x xp
    exact ⟨PentagonTraceCodes15.swap b i,by simpa only [g,PentagonTraceCodes15.involution] using h⟩
  have first : N G (g 0)=P.tripleRow := by simpa [g,PentagonTraceCodes15.swap] using ab.symm.trans at'
  obtain ⟨M,rep⟩ := label_fixed P g (fun _ => near _) fc first
  refine ⟨b,M,fun i => ?_⟩
  ext j; rw [seen,rep]; simpa [g] using shape (PentagonTraceCodes15.swap b i) (PentagonTraceCodes15.swap b j)

theorem transversal_edges (K : Case G) (fifteen : (univ.image (N G)).card=15)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    R.card=6 ∧ (edgesOn G R=6 ∨ edgesOn G R=7) := by
  classical
  obtain ⟨a,ap,ra⟩ := mem_image.mp P.occurs
  have three : (twins G a).card=3 := by rw [P.fibre a ap,if_pos ra]
  have other : ∃ b∈twins G a,b≠a := by
    by_contra! all
    have sub : twins G a⊆{a} := fun x xm => mem_singleton.mpr (all _ xm)
    have lim := card_le_card sub; rw [three,card_singleton] at lim; omega
  obtain ⟨b,bt,ba⟩ := other
  have bp := (mem_filter.mp (FiveTripleClasses15.repeated_fibre G ap ▸ bt)).1
  have er : ((repeated G).erase a).image (N G)=(repeated G).image (N G) := by
    apply Subset.antisymm (image_subset_image (erase_subset ..))
    intro Y ym
    obtain ⟨v,vm,rfl⟩ := mem_image.mp ym
    by_cases h : v=a
    · subst v; exact mem_image.mpr ⟨b,mem_erase.mpr ⟨ba,bp⟩,(mem_filter.mp bt).2⟩
    · exact mem_image_of_mem _ (mem_erase.mpr ⟨h,vm⟩)
  have h := (FifteenTripleCore85.budgets K fifteen P.six ap three R (cover.trans er.symm) inj).2.2
  exact ⟨(card_image_of_injOn inj).symm.trans ((congrArg card cover).trans P.six),h.imp And.left And.left⟩

#print axioms profile
#print axioms label_fixed
#print axioms label_shape
#print axioms transversal_edges
end Erdos23AdjacentNine.FullRowsEven15
