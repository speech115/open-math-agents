import PentagonTraceCodes15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.CoveredShape15
open SixClasses15 SixTraceLabels15
open PentagonTraceCodes15 (swap involution)
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Six representatives covering six neighbourhoods give distinct full rows.
They can have the same neighbours among the representatives. -/
theorem injective_rows (g : Label → V) (near : ∀ i,g i∈repeated G)
    (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (six : ((repeated G).image (N G)).card=6) :
    Function.Injective (fun i => N G (g i)) := by
  classical
  have rows : univ.image (fun i => N G (g i))=(repeated G).image (N G) := by
    ext Y; constructor
    · intro m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨g i,near i,rfl⟩
    · intro m
      obtain ⟨x,xm,rfl⟩ := mem_image.mp m
      obtain ⟨i,hi⟩ := cover x xm
      exact mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
  have inj : Set.InjOn (fun i => N G (g i)) (univ : Finset Label) :=
    card_image_iff.mp (by rw [rows,six]; decide)
  exact fun _ _ h => inj (mem_univ _) (mem_univ _) h

/-- Move the triple class to index zero in any given quotient graph. -/
theorem label_shape {p} (K : Case G p) (g : Label → V)
    (near : ∀ i,g i∈repeated G) (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (edge : Label → Label → Bool) (shape : ∀ i j,G.Adj (g i) (g j) ↔ edge i j=true) :
    ∃ (b : Label) (M : Labels G),∀ i,trace G M (M.rep i)=
      univ.filter (fun j => edge (swap b i) (swap b j)) := by
  classical
  obtain ⟨a,ar,ta⟩ := PairTransversal15.triple_exists G K
  obtain ⟨b,ab⟩ := cover a ar
  let f (i : Label) := g (swap b i)
  have fc (x) (xr : x∈repeated G) : ∃ i,N G x=N G (f i) := by
    obtain ⟨i,hi⟩ := cover x xr
    exact ⟨swap b i,by simpa only [f,involution] using hi⟩
  have near' (i) : f i∈repeated G := near _
  have big : (twins G (f 0)).card=3 := by
    have fz : f 0=g b := by simp [f,swap]
    simpa only [fz,twins,ab] using ta
  have fi := injective_rows G f near' fc K.six
  obtain ⟨M,rep⟩ := label_rows G K f near' fc fi big
  refine ⟨b,M,fun i => ?_⟩
  ext j; rw [seen,rep]; simpa [f] using shape (swap b i) (swap b j)

#print axioms injective_rows
#print axioms label_shape
end Erdos23AdjacentNine.CoveredShape15
