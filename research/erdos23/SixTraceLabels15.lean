import SixQuotientCycle15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.SixTraceLabels15
abbrev Label := Fin 6
abbrev Trace := Finset Label
def size (i : Label) : ℕ := if i=0 then 3 else 2
def weight (w : Label → ℕ) (t : Trace) : ℕ := ∑ i : Label,if i∈t then w i else 0
open scoped Classical
open SixClasses15
open TwinRegion85 (twins)
open RepeatedLayout15 (repeated)
open private N S symN from Deficit85
open private same_adj from FourCycleExcluded15
open private mask from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Labels where
  rep : Label → V
  label : V → Label
  near : ∀ i,rep i∈repeated G
  row : ∀ v∈repeated G,N G v=N G (rep (label v))
  count : ∀ i,((repeated G).filter fun x => label x=i).card=size i

/-- Number the six full neighbourhood classes, fixing the triple at zero. -/
theorem label_rows {p} (K : Case G p) (g : Label → V) (near : ∀ i,g i∈repeated G)
    (cover : ∀ v∈repeated G,∃ i,N G v=N G (g i))
    (inj : Function.Injective (fun i => N G (g i))) (big : (twins G (g 0)).card=3) :
    ∃ M : Labels G,M.rep=g := by
  classical
  let P := repeated G
  let label (v : V) := if h : v∈P then (cover v h).choose else (0 : Label)
  have row (v) (vm : v∈P) : N G v=N G (g (label v)) := by
    simpa only [label,dif_pos vm] using (cover v vm).choose_spec
  have fibre (i) : P.filter (fun x => label x=i)=twins G (g i) := by
    ext x; constructor
    · intro m
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2 ▸ row x (mem_filter.mp m).1⟩
    · intro m
      have all := FiveTripleClasses15.repeated_fibre G (near i) ▸ m
      have xp : x∈P := (mem_filter.mp all).1
      exact mem_filter.mpr ⟨xp,inj ((row x xp).symm.trans (mem_filter.mp m).2)⟩
  refine ⟨⟨g,label,near,row,fun i => ?_⟩,rfl⟩
  rw [fibre]
  by_cases zero : i=0
  · subst i; exact big
  rw [size,if_neg zero]
  apply (SixClassContacts15.class_size G K (near i)).resolve_right
  intro triple
  obtain ⟨Y,one⟩ := card_eq_one.mp (counts G K).2.2.2.2.2
  have fixed (j) (sz : (twins G (g j)).card=3) : N G (g j)=Y := by
    rw [FiveTripleClasses15.repeated_fibre G (near j)] at sz
    exact mem_singleton.mp (one ▸ (mem_filter.mpr ⟨mem_image_of_mem _ (near j),sz⟩ : N G (g j)∈TripleProfileFrontier85.tripleTypes G))
  exact zero (inj ((fixed i triple).trans (fixed 0 big).symm))

noncomputable def trace (M : Labels G) (x : V) : Trace := univ.filter fun i => G.Adj x (M.rep i)

theorem seen (M : Labels G) (x : V) (i : Label) : i∈trace G M x ↔ G.Adj x (M.rep i) := by simp [trace]

theorem raw_seen (M : Labels G) (x y : V) (yp : y∈repeated G) :
    M.label y∈trace G M x ↔ G.Adj x y := (seen G M x _).trans (same_adj G rfl (M.row y yp)).symm

theorem sum_labels (M : Labels G) (f : Label → ℕ) :
    (∑ x∈repeated G,f (M.label x))=∑ i : Label,size i*f i := by
  classical
  rw [←sum_fiberwise (repeated G) M.label (fun x => f (M.label x))]
  apply sum_congr rfl; intro i _
  rw [sum_congr rfl (fun x xm => congrArg f (mem_filter.mp xm).2),sum_const,Nat.nsmul_eq_mul,M.count]

theorem neighbour_weight (M : Labels G) (x : V) :
    (mask G (repeated G) x).card=weight size (trace G M x) := by
  classical
  have eq : mask G (repeated G) x=(repeated G).filter (fun y => M.label y∈trace G M x) := by
    ext y
    constructor
    · intro m
      obtain ⟨yx,yp⟩ := mem_inter.mp m
      exact mem_filter.mpr ⟨yp,(raw_seen G M x y yp).mpr ((G.mem_neighborFinset _ _).mp yx)⟩
    · intro m
      obtain ⟨yp,hit⟩ := mem_filter.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((raw_seen G M x y yp).mp hit),yp⟩
  have h := sum_labels G M (fun i => if i∈trace G M x then 1 else 0)
  simpa only [eq,weight,sum_boole,Nat.cast_id,mul_ite,mul_one,mul_zero] using h

#print axioms label_rows
#print axioms neighbour_weight
end Erdos23AdjacentNine.SixTraceLabels15
