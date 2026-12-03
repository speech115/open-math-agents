import FourWingPalette14

/-! Number the four neighbours by which of the two outer pairs they meet. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FourWingShape14
open SingleTripleFrame14 (Lab Frame weight)
open FourWingPalette14 (edge)
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private mask neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : OneTriple14.Case G p)

set_option maxHeartbeats 2500000 in
include K in
theorem labelled {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) (four : (mask G R a).card=4) :
    ∃ f : Lab → V,Nonempty (Frame G f) ∧ ∀ i j,G.Adj (f i) (f j) ↔ FourWingPalette14.edge i j=true := by
  classical
  let A := mask G R a
  let B := repeated G\twins G a
  obtain ⟨b,c,_,outside,bc,nb,nc,dis,un⟩ := FourPairNeighbours14.split_four G K ar ta R sub cover inj four
  change R\A={b,c} at outside
  change mask G A b∪mask G A c=A at un
  obtain ⟨u,v,_,left⟩ := card_eq_two.mp nb
  obtain ⟨w,z,_,right⟩ := card_eq_two.mp nc
  change mask G A b={u,v} at left
  change mask G A c={w,z} at right
  have hu : u∈mask G A b := left ▸ mem_insert_self u {v}
  have hv : v∈mask G A b := left ▸ mem_insert_of_mem (mem_singleton_self v)
  have hw : w∈mask G A c := right ▸ mem_insert_self w {z}
  have hz : z∈mask G A c := right ▸ mem_insert_of_mem (mem_singleton_self z)
  have hb : b∈R\A := outside ▸ mem_insert_self b {c}
  have hc : c∈R\A := outside ▸ mem_insert_of_mem (mem_singleton_self c)
  have R6 : R={u,v,w,z,b,c} := by
    have h : A∪(R\A)=R := union_sdiff_of_subset (show A⊆R from inter_subset_right)
    have aa : A={u,v}∪{w,z} := un.symm.trans (congrArg₂ (·∪·) left right)
    rw [h.symm.trans (congrArg₂ (·∪·) aa outside)]
    ext x; simp only [mem_insert,mem_singleton,mem_union]; tauto
  let f : Lab → V := ![u,v,w,z,b,c,a]
  have image : univ.image f=insert a R := by
    rw [show (univ : Finset Lab)={0,1,2,3,4,5,6} by decide,R6]
    ext x
    simp only [image_insert,image_singleton,mem_insert,mem_singleton]
    change (x=u ∨ x=v ∨ x=w ∨ x=z ∨ x=b ∨ x=c ∨ x=a) ↔ (x=a ∨ x=u ∨ x=v ∨ x=w ∨ x=z ∨ x=b ∨ x=c)
    tauto
  have coverAll : univ.image (fun i => N G (f i))=(repeated G).image (N G) := by
    rw [←show (univ.image f).image (N G)=univ.image (fun i => N G (f i)) from image_image,image,image_insert,cover]
    ext v; constructor
    · intro m
      rcases mem_insert.mp m with eq|y
      · exact eq ▸ mem_image_of_mem _ ar
      · obtain ⟨x,xm,rfl⟩ := mem_image.mp y; exact mem_image_of_mem _ (mem_sdiff.mp xm).1
    · intro m; obtain ⟨x,xm,rfl⟩ := mem_image.mp m
      by_cases eq : N G x=N G a
      · exact mem_insert.mpr (.inl eq)
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨xm,fun h => eq (mem_filter.mp h).2⟩))
  have inR (i : Lab) (ne : i≠6) : f i∈R := by
    rw [R6]; fin_cases i <;> first | exact False.elim (ne rfl) | simp [f]
  have actual (i : Lab) : f i∈repeated G := by
    by_cases eq : i=6
    · subst i; exact ar
    · exact (mem_sdiff.mp (sub (inR i eq))).1
  have sizes (i : Lab) : (twins G (f i)).card=weight i := by
    by_cases eq : i=6
    · subst i; exact ta
    have m := sub (inR i eq)
    have off : N G (f i)≠N G a := fun e => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have same : B.filter (fun x => N G x=N G (f i))=twins G (f i) := by
      ext x; constructor
      · intro h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      · intro h
        have e := (mem_filter.mp h).2
        have rep := (mem_filter.mp (FiveTripleClasses15.repeated_fibre G (actual i) ▸ h)).1
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨rep,fun t => off (e.symm.trans (mem_filter.mp t).2)⟩,e⟩
    have n := OneTriple14.remaining_doubles G K ar ta _ (mem_image_of_mem (N G) m)
    change (B.filter _).card=2 at n
    rw [same] at n
    simpa only [weight,if_neg eq] using n
  refine ⟨f,SingleTripleFrame14.exists_frame G f K coverAll actual sizes,?_⟩
  have near {v t} (h : v∈mask G A t) : v∈N G a := (mem_inter.mp (mem_inter.mp h).2).1
  have side {v t} (h : v∈mask G A t) : G.Adj t v := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
  have sep {v w t s} (h : v∈mask G A t) (j : w∈mask G A s) : ¬G.Adj v w :=
    neighbor_independent G K.sat.prop a v w (near h) (near j)
  have root {v t} (h : v∈mask G A t) : G.Adj a v := (G.mem_neighborFinset _ _).mp (near h)
  have outer {v} (m : v∈R\A) : ¬G.Adj a v := fun e =>
    (mem_sdiff.mp m).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_sdiff.mp m).1⟩)
  have notC {v} (h : v∈mask G A b) : ¬G.Adj c v := fun e =>
    Finset.disjoint_left.mp dis h (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_inter.mp h).2⟩)
  have notB {v} (h : v∈mask G A c) : ¬G.Adj b v := fun e =>
    Finset.disjoint_left.mp dis (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_inter.mp h).2⟩) h
  have symmNo {x y : V} (h : ¬G.Adj x y) : ¬G.Adj y x := fun e => h e.symm
  have entry (i j : Lab) : if FourWingPalette14.edge i j then G.Adj (f i) (f j) else ¬G.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j
    · exact G.irrefl
    · exact sep hu hv
    · exact sep hu hw
    · exact sep hu hz
    · exact (side hu).symm
    · exact symmNo (notC hu)
    · exact (root hu).symm
    · exact sep hv hu
    · exact G.irrefl
    · exact sep hv hw
    · exact sep hv hz
    · exact (side hv).symm
    · exact symmNo (notC hv)
    · exact (root hv).symm
    · exact sep hw hu
    · exact sep hw hv
    · exact G.irrefl
    · exact sep hw hz
    · exact symmNo (notB hw)
    · exact (side hw).symm
    · exact (root hw).symm
    · exact sep hz hu
    · exact sep hz hv
    · exact sep hz hw
    · exact G.irrefl
    · exact symmNo (notB hz)
    · exact (side hz).symm
    · exact (root hz).symm
    · exact side hu
    · exact side hv
    · exact notB hw
    · exact notB hz
    · exact G.irrefl
    · exact bc
    · exact symmNo (outer hb)
    · exact notC hu
    · exact notC hv
    · exact side hw
    · exact side hz
    · exact bc.symm
    · exact G.irrefl
    · exact symmNo (outer hc)
    · exact root hu
    · exact root hv
    · exact root hw
    · exact root hz
    · exact outer hb
    · exact outer hc
    · exact G.irrefl
  intro i j
  have e := entry i j
  cases h : FourWingPalette14.edge i j <;> simp [h] at e ⊢ <;> exact e

#print axioms labelled
end Erdos23AdjacentNine.FourWingShape14
