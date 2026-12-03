import FourPairNeighbours14

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SingleTripleFrame14
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private N from Deficit85
abbrev Lab := Fin 7
def weight (i : Lab) : ℕ := if i=6 then 3 else 2
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Lab → V)

structure Frame where
  idx : V → Lab
  row : ∀ x∈repeated G,N G x=N G (f (idx x))
  count : ∀ i,((repeated G).filter fun x => idx x=i).card=weight i
  near : ∀ i,f i∈repeated G
  full : ∀ x∈repeated G,G.degree x=8

theorem exists_frame {p} (K : OneTriple14.Case G p)
    (cover : univ.image (fun i => N G (f i))=(repeated G).image (N G))
    (near : ∀ i,f i∈repeated G) (sizes : ∀ i,(twins G (f i)).card=weight i) : Nonempty (Frame G f) := by
  classical
  let P := repeated G
  have card := (TwoTripleCut14.only_one_triple G K.sat K.order K.mass K.cap K.many K.dp K.bad).2.1
  have same : (univ.image (fun i => N G (f i))).card=(univ : Finset Lab).card := by rw [cover,card]; decide
  have fi : Function.Injective (fun i => N G (f i)) := fun i j eq =>
    (Finset.card_image_iff.mp same) (mem_univ i) (mem_univ j) eq
  have existsIdx (x) (hx : x∈P) : ∃ i,N G x=N G (f i) := by
    obtain ⟨i,_,h⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) hx : N G x∈univ.image (fun i => N G (f i)))
    exact ⟨i,h.symm⟩
  let idx (x) := if hx : x∈P then (existsIdx x hx).choose else 0
  have row (x) (hx : x∈P) : N G x=N G (f (idx x)) := by
    simpa only [idx,dif_pos hx] using (existsIdx x hx).choose_spec
  refine ⟨⟨idx,row,?_,near,fun _ h => OneTriple14.repeated_full G K h⟩⟩
  intro i
  have eq : P.filter (fun x => idx x=i)=P.filter (fun x => N G x=N G (f i)) := by
    ext x; simp only [mem_filter]
    exact ⟨fun ⟨hx,h⟩ => ⟨hx,(row x hx).trans (congrArg (fun j => N G (f j)) h)⟩,
      fun ⟨hx,h⟩ => ⟨hx,fi ((row x hx).symm.trans h)⟩⟩
  rw [eq,←FiveTripleClasses15.repeated_fibre G (near i),sizes]

#print axioms exists_frame
end Erdos23AdjacentNine.SingleTripleFrame14
