import ElevenLayout14
import SixEdgeCatalogue14
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.SevenShape14
open SingleTripleFrame14 (Lab Frame)
open ElevenCatalogue14 (D F A Word bit pop volume)
open SixEdgeCatalogue14 (rows)
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A hypothetical counterexample in the seven-singleton-edge case has
one of thirteen marked quotients after relabelling the six double classes. -/
theorem labelled {p} (K : OneTriple14.Case G p) {a} (ar : a∈repeated G) (ta : (twins G a).card=3)
    (R : Finset V) (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) (three : (mask G R a).card=3) (six : edgesOn G R=6) :
    ∃ (k : Fin 13) (g : Lab → V),Nonempty (Frame G g) ∧ ∀ i j,G.Adj (g i) (g j) ↔ (rows k i).testBit j.val=true := by
  classical
  obtain ⟨f,one,root,ai,fi,di⟩ := ElevenLayout14.label G K ar ta R sub cover inj three
  obtain ⟨x,y,z,w,h⟩ := ElevenLayout14.encode G K.sat.prop R a f root ai fi
  let edge := ElevenCatalogue14.edge x y z w
  change ∀ i j,G.Adj (f i) (f j) ↔ edge i j=true at h
  have count (T : Finset Lab) (i : Lab) : (T.filter fun j => edge i j=true).card=(mask G (T.image f) (f i)).card := by
    have eq : (T.filter fun j => edge i j=true).image f=mask G (T.image f) (f i) := by
      ext v; constructor
      · intro m; obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((h i j).mpr (mem_filter.mp jm).2),
          mem_image_of_mem _ (mem_filter.mp jm).1⟩
      · intro m; obtain ⟨j,jm,rfl⟩ := mem_image.mp (mem_inter.mp m).2
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨jm,(h i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩,rfl⟩
    rw [←eq,card_image_of_injective _ one]
  have vol : volume x y z w=2*edgesOn G R := by
    change (∑ i∈D,(D.filter fun j => edge i j=true).card)=_
    rw [sum_congr rfl (fun i _ => count D i),di]
    have e := sum_image (s:=D) (g:=f) (f:=fun r => (mask G R r).card) (fun i _ j _ e => one e)
    rw [di] at e
    rw [←e]
    exact FiveHighParts.induced_volume G R
  rw [ElevenCatalogue14.volume_eq,six] at vol
  have size : pop x+pop y+pop z+pop w=6 := by omega
  have notFull (i : Lab) (all : ∀ j∈F,edge i j=true) : False := by
    have n := count F i
    rw [filter_true_of_mem all,fi,show F.card=3 by decide] at n
    have lim := TriplePairRange14.far_degree G K ar ta cover inj (f i)
    omega
  have off : x≠7 ∧ y≠7 ∧ z≠7 := by
    refine ⟨?_,?_,?_⟩
    · intro eq; subst x; apply notFull 0; intro j jm
      simp only [F,mem_insert,mem_singleton] at jm
      rcases jm with rfl|rfl|rfl <;> rfl
    · intro eq; subst y; apply notFull 1; intro j jm
      simp only [F,mem_insert,mem_singleton] at jm
      rcases jm with rfl|rfl|rfl <;> rfl
    · intro eq; subst z; apply notFull 2; intro j jm
      simp only [F,mem_insert,mem_singleton] at jm
      rcases jm with rfl|rfl|rfl <;> rfl
  have tri (i j k) (ij : edge i j=true) (jk : edge j k=true) (ik : edge i k=true) : False :=
    neighbor_independent G K.sat.prop (f i) (f j) (f k)
      ((G.mem_neighborFinset _ _).mpr ((h _ _).mpr ij)) ((G.mem_neighborFinset _ _).mpr ((h _ _).mpr ik)) ((h _ _).mpr jk)
  obtain ⟨k,e,fix,rel⟩ := SixEdgeCatalogue14.classify x y z w size off tri
  let g := f ∘ e
  have image : univ.image g=insert a R := by
    rw [show univ.image g=(univ.image e).image f from image_image.symm,
      image_univ_of_surjective e.surjective,show (univ : Finset Lab)=insert 6 D by decide,image_insert,root,di]
  have inR (i : Lab) (ne : i≠6) : g i∈R := by
    have off : e i≠6 := fun h => ne (e.injective (h.trans fix.symm))
    have d : e i∈D := by
      have coverD : D=univ.erase 6 := by decide
      rw [coverD]; exact mem_erase.mpr ⟨off,mem_univ _⟩
    exact di ▸ mem_image_of_mem f d
  exact ⟨k,g,ElevenLayout14.frame G K ar ta R sub cover g image (by simp [g,fix,root]) inR,
    fun i j => (h (e i) (e j)).trans ((rel i j) ▸ Iff.rfl)⟩

#print axioms labelled
end Erdos23AdjacentNine.SevenShape14
