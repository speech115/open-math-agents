import FarFourWords14
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FarFourLayout14
open SingleTripleFrame14 (Lab Frame weight)
open FarFourWords14 (Cross Inner D F A bit)
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : OneTriple14.Case G p)

include K in
/-- Number the two neighbours and the four non-neighbours of the triple. -/
theorem label {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) (two : (mask G R a).card=2) :
    ∃ f : Lab → V,Function.Injective f ∧ f 6=a ∧ A.image f=mask G R a ∧ F.image f=R\N G a ∧ D.image f=R := by
  classical
  let B := repeated G\twins G a
  have ts : twins G a⊆repeated G := fun _ m => (mem_filter.mp (FiveTripleClasses15.repeated_fibre G ar ▸ m)).1
  have bc : B.card=12 := by
    rw [show B=repeated G\twins G a from rfl,card_sdiff_of_subset ts,(OneTriple14.counts G K).1,ta]
  have rc : R.card=6 := by
    have y  := TriplePairRange14.lift_size G K ar ta cover inj R Subset.rfl
    have allv : B.filter (fun v => N G v∈R.image (N G))=B := filter_true_of_mem (fun _ m => cover ▸ mem_image_of_mem _ m)
    change (B.filter _).card=2*R.card at y
    rw [allv,bc] at y; omega
  have coverR : (mask G R a)∪(R\N G a)=R := by ext v; simp [mask]; tauto
  have cc : (R\N G a).card=4 := by
    have eq : R\N G a=R\mask G R a := by ext v; simp [mask]
    rw [eq,card_sdiff_of_subset (show mask G R a⊆R from inter_subset_right),rc,two]
  obtain ⟨u,v,_,near⟩ := card_eq_two.mp two
  obtain ⟨w,x,y,z,_,_,_,_,_,_,far⟩ := card_eq_four.mp cc
  let f : Lab → V := ![u,v,w,x,y,z,a]
  have ai : A.image f=mask G R a := by rw [near]; simp [A,f]
  have fi : F.image f=R\N G a := by rw [far]; simp [F,f]
  have di : D.image f=R := by rw [show D=A∪F by decide,image_union,ai,fi,coverR]
  have ui : univ.image f=insert a R := by rw [show (univ : Finset Lab)=insert 6 D by decide,image_insert,di]; rfl
  have off : a∉R := fun aa => (mem_sdiff.mp (sub aa)).2 (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have size : (univ.image f).card=(univ : Finset Lab).card := by rw [ui,card_insert_of_notMem off,rc]; decide
  exact ⟨f,fun i j h => card_image_iff.mp size (mem_univ i) (mem_univ j) h,rfl,ai,fi,di⟩

private def pack4 (a b c d : Bool) : Cross := Fin.ofNat 16 (1*a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat)
private theorem read4_0 (a b c d : Bool) : bit (pack4 a b c d) 0=a := by cases a <;> cases b <;> cases c <;> cases d <;> rfl
private theorem read4_1 (a b c d : Bool) : bit (pack4 a b c d) 1=b := by cases a <;> cases b <;> cases c <;> cases d <;> rfl
private theorem read4_2 (a b c d : Bool) : bit (pack4 a b c d) 2=c := by cases a <;> cases b <;> cases c <;> cases d <;> rfl
private theorem read4_3 (a b c d : Bool) : bit (pack4 a b c d) 3=d := by cases a <;> cases b <;> cases c <;> cases d <;> rfl
private def pack6 (a b c d e f : Bool) : Inner := Fin.ofNat 64 (1*a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat)
private theorem read6_0 (a b c d e f : Bool) : bit (pack6 a b c d e f) 0=a := by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
private theorem read6_1 (a b c d e f : Bool) : bit (pack6 a b c d e f) 1=b := by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
private theorem read6_2 (a b c d e f : Bool) : bit (pack6 a b c d e f) 2=c := by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
private theorem read6_3 (a b c d e f : Bool) : bit (pack6 a b c d e f) 3=d := by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
private theorem read6_4 (a b c d e f : Bool) : bit (pack6 a b c d e f) 4=e := by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
private theorem read6_5 (a b c d e f : Bool) : bit (pack6 a b c d e f) 5=f := by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem encode (tri : G.CliqueFree 3) (R : Finset V) (a : V) (f : Lab → V)
    (root : f 6=a) (ai : A.image f=mask G R a) (fi : F.image f=R\N G a) :
    ∃ (x y : Cross) (w : Inner),∀ i j,G.Adj (f i) (f j) ↔ FarFourWords14.edge x y w i j=true := by
  classical
  let r (i : Lab) := pack4 (decide (G.Adj (f i) (f 2))) (decide (G.Adj (f i) (f 3))) (decide (G.Adj (f i) (f 4))) (decide (G.Adj (f i) (f 5)))
  let t := pack6 (decide (G.Adj (f 2) (f 3))) (decide (G.Adj (f 2) (f 4))) (decide (G.Adj (f 2) (f 5))) (decide (G.Adj (f 3) (f 4))) (decide (G.Adj (f 3) (f 5))) (decide (G.Adj (f 4) (f 5)))
  have close (i : Lab) (m : i∈A) : f i∈N G a := (mem_inter.mp (ai ▸ mem_image_of_mem f m : f i∈mask G R a)).1
  have apart (i : Lab) (m : i∈F) : f i∉N G a := (mem_sdiff.mp (fi ▸ mem_image_of_mem f m : f i∈R\N G a)).2
  refine ⟨r 0,r 1,t,?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact iff_of_false G.irrefl Bool.noConfusion
  · exact iff_of_false (neighbor_independent G tri a _ _ (close 0 (by decide)) (close 1 (by decide))) Bool.noConfusion
  · change G.Adj (f 0) (f 2) ↔ bit (r 0) 0=true
    simp only [r,read4_0,decide_eq_true_eq]
  · change G.Adj (f 0) (f 3) ↔ bit (r 0) 1=true
    simp only [r,read4_1,decide_eq_true_eq]
  · change G.Adj (f 0) (f 4) ↔ bit (r 0) 2=true
    simp only [r,read4_2,decide_eq_true_eq]
  · change G.Adj (f 0) (f 5) ↔ bit (r 0) 3=true
    simp only [r,read4_3,decide_eq_true_eq]
  · have e := (G.mem_neighborFinset a _).mp (close 0 (by decide))
    rw [←root] at e
    exact iff_of_true e.symm rfl
  · exact iff_of_false (neighbor_independent G tri a _ _ (close 1 (by decide)) (close 0 (by decide))) Bool.noConfusion
  · exact iff_of_false G.irrefl Bool.noConfusion
  · change G.Adj (f 1) (f 2) ↔ bit (r 1) 0=true
    simp only [r,read4_0,decide_eq_true_eq]
  · change G.Adj (f 1) (f 3) ↔ bit (r 1) 1=true
    simp only [r,read4_1,decide_eq_true_eq]
  · change G.Adj (f 1) (f 4) ↔ bit (r 1) 2=true
    simp only [r,read4_2,decide_eq_true_eq]
  · change G.Adj (f 1) (f 5) ↔ bit (r 1) 3=true
    simp only [r,read4_3,decide_eq_true_eq]
  · have e := (G.mem_neighborFinset a _).mp (close 1 (by decide))
    rw [←root] at e
    exact iff_of_true e.symm rfl
  · change G.Adj (f 2) (f 0) ↔ bit (r 0) 0=true
    simp only [r,read4_0,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 2) (f 1) ↔ bit (r 1) 0=true
    simp only [r,read4_0,decide_eq_true_eq]
    exact G.adj_comm ..
  · exact iff_of_false G.irrefl Bool.noConfusion
  · change G.Adj (f 2) (f 3) ↔ bit t 0=true
    simp only [t,read6_0,decide_eq_true_eq]
  · change G.Adj (f 2) (f 4) ↔ bit t 1=true
    simp only [t,read6_1,decide_eq_true_eq]
  · change G.Adj (f 2) (f 5) ↔ bit t 2=true
    simp only [t,read6_2,decide_eq_true_eq]
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 2 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e.symm
  · change G.Adj (f 3) (f 0) ↔ bit (r 0) 1=true
    simp only [r,read4_1,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 3) (f 1) ↔ bit (r 1) 1=true
    simp only [r,read4_1,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 3) (f 2) ↔ bit t 0=true
    simp only [t,read6_0,decide_eq_true_eq]
    exact G.adj_comm ..
  · exact iff_of_false G.irrefl Bool.noConfusion
  · change G.Adj (f 3) (f 4) ↔ bit t 3=true
    simp only [t,read6_3,decide_eq_true_eq]
  · change G.Adj (f 3) (f 5) ↔ bit t 4=true
    simp only [t,read6_4,decide_eq_true_eq]
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 3 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e.symm
  · change G.Adj (f 4) (f 0) ↔ bit (r 0) 2=true
    simp only [r,read4_2,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 4) (f 1) ↔ bit (r 1) 2=true
    simp only [r,read4_2,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 4) (f 2) ↔ bit t 1=true
    simp only [t,read6_1,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 4) (f 3) ↔ bit t 3=true
    simp only [t,read6_3,decide_eq_true_eq]
    exact G.adj_comm ..
  · exact iff_of_false G.irrefl Bool.noConfusion
  · change G.Adj (f 4) (f 5) ↔ bit t 5=true
    simp only [t,read6_5,decide_eq_true_eq]
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 4 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e.symm
  · change G.Adj (f 5) (f 0) ↔ bit (r 0) 3=true
    simp only [r,read4_3,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 5) (f 1) ↔ bit (r 1) 3=true
    simp only [r,read4_3,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 5) (f 2) ↔ bit t 2=true
    simp only [t,read6_2,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 5) (f 3) ↔ bit t 4=true
    simp only [t,read6_4,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 5) (f 4) ↔ bit t 5=true
    simp only [t,read6_5,decide_eq_true_eq]
    exact G.adj_comm ..
  · exact iff_of_false G.irrefl Bool.noConfusion
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 5 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e.symm
  · have e := (G.mem_neighborFinset a _).mp (close 0 (by decide))
    rw [←root] at e
    exact iff_of_true e rfl
  · have e := (G.mem_neighborFinset a _).mp (close 1 (by decide))
    rw [←root] at e
    exact iff_of_true e rfl
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 2 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 3 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 4 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 5 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e
  · exact iff_of_false G.irrefl Bool.noConfusion
#print axioms label
#print axioms encode
end Erdos23AdjacentNine.FarFourLayout14
