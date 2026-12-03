import ElevenCatalogue14
import EightPairCut14
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ElevenLayout14
open SingleTripleFrame14 (Lab Frame weight)
open ElevenCatalogue14 (Word D F A bit)
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : OneTriple14.Case G p)

include K in
theorem frame {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (f : Lab → V) (image : univ.image f=insert a R) (root : f 6=a)
    (inR : ∀ i : Lab,i≠6 → f i∈R) : Nonempty (Frame G f) := by
  classical
  let B := repeated G\twins G a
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
  have actual (i : Lab) : f i∈repeated G := by
    by_cases eq : i=6
    · subst i; simpa only [root] using ar
    · exact (mem_sdiff.mp (sub (inR i eq))).1
  have sizes (i : Lab) : (twins G (f i)).card=weight i := by
    by_cases eq : i=6
    · subst i; rw [root]; exact ta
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
  exact SingleTripleFrame14.exists_frame G f K coverAll actual sizes

include K in
/-- Number the two sets of three representatives on either side of adjacency to the triple. -/
theorem label {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) (three : (mask G R a).card=3) :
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
  have cc : (R\N G a).card=3 := by
    have eq : R\N G a=R\mask G R a := by ext v; simp [mask]
    rw [eq,card_sdiff_of_subset (show mask G R a⊆R from inter_subset_right),rc,three]
  obtain ⟨u,v,w,_,_,_,near⟩ := card_eq_three.mp three
  obtain ⟨x,y,z,_,_,_,far⟩ := card_eq_three.mp cc
  let f : Lab → V := ![u,v,w,x,y,z,a]
  have ai : A.image f=mask G R a := by rw [near]; simp [A,f]
  have fi : F.image f=R\N G a := by rw [far]; simp [F,f]
  have di : D.image f=R := by rw [show D=A∪F by decide,image_union,ai,fi,coverR]
  have ui : univ.image f=insert a R := by rw [show (univ : Finset Lab)=insert 6 D by decide,image_insert,di]; rfl
  have off : a∉R := fun aa => (mem_sdiff.mp (sub aa)).2 (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have size : (univ.image f).card=(univ : Finset Lab).card := by rw [ui,card_insert_of_notMem off,rc]; decide
  exact ⟨f,fun i j h => card_image_iff.mp size (mem_univ i) (mem_univ j) h,rfl,ai,fi,di⟩

private def pack (x y z : Bool) : Word :=
  if x then (if y then (if z then 7 else 3) else (if z then 5 else 1))
  else (if y then (if z then 6 else 2) else (if z then 4 else 0))
@[simp] private theorem bit0 (x y z : Bool) : bit (pack x y z) 0=x := by cases x <;> cases y <;> cases z <;> rfl
@[simp] private theorem bit1 (x y z : Bool) : bit (pack x y z) 1=y := by cases x <;> cases y <;> cases z <;> rfl
@[simp] private theorem bit2 (x y z : Bool) : bit (pack x y z) 2=z := by cases x <;> cases y <;> cases z <;> rfl
/-- Every adjacency matrix with the marked near and far triples is encoded by four three-bit words. -/
theorem encode (tri : G.CliqueFree 3) (R : Finset V) (a : V) (f : Lab → V)
    (root : f 6=a) (ai : A.image f=mask G R a) (fi : F.image f=R\N G a) :
    ∃ x y z w : Word,∀ i j,G.Adj (f i) (f j) ↔ ElevenCatalogue14.edge x y z w i j=true := by
  classical
  let r (i : Lab) := pack (decide (G.Adj (f i) (f 3))) (decide (G.Adj (f i) (f 4))) (decide (G.Adj (f i) (f 5)))
  let t := pack (decide (G.Adj (f 3) (f 4))) (decide (G.Adj (f 3) (f 5))) (decide (G.Adj (f 4) (f 5)))
  have close (i : Lab) (m : i∈A) : f i∈N G a := (mem_inter.mp (ai ▸ mem_image_of_mem f m : f i∈mask G R a)).1
  have apart (i : Lab) (m : i∈F) : f i∉N G a := (mem_sdiff.mp (fi ▸ mem_image_of_mem f m : f i∈R\N G a)).2
  refine ⟨r 0,r 1,r 2,t,?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact iff_of_false G.irrefl Bool.noConfusion
  · exact iff_of_false (neighbor_independent G tri a _ _ (close 0 (by decide)) (close 1 (by decide))) Bool.noConfusion
  · exact iff_of_false (neighbor_independent G tri a _ _ (close 0 (by decide)) (close 2 (by decide))) Bool.noConfusion
  · change G.Adj (f 0) (f 3) ↔ bit (r 0) 0=true
    simp only [r,bit0,decide_eq_true_eq]
  · change G.Adj (f 0) (f 4) ↔ bit (r 0) 1=true
    simp only [r,bit1,decide_eq_true_eq]
  · change G.Adj (f 0) (f 5) ↔ bit (r 0) 2=true
    simp only [r,bit2,decide_eq_true_eq]
  · have e := (G.mem_neighborFinset a _).mp (close 0 (by decide))
    rw [←root] at e
    exact iff_of_true e.symm rfl
  · exact iff_of_false (neighbor_independent G tri a _ _ (close 1 (by decide)) (close 0 (by decide))) Bool.noConfusion
  · exact iff_of_false G.irrefl Bool.noConfusion
  · exact iff_of_false (neighbor_independent G tri a _ _ (close 1 (by decide)) (close 2 (by decide))) Bool.noConfusion
  · change G.Adj (f 1) (f 3) ↔ bit (r 1) 0=true
    simp only [r,bit0,decide_eq_true_eq]
  · change G.Adj (f 1) (f 4) ↔ bit (r 1) 1=true
    simp only [r,bit1,decide_eq_true_eq]
  · change G.Adj (f 1) (f 5) ↔ bit (r 1) 2=true
    simp only [r,bit2,decide_eq_true_eq]
  · have e := (G.mem_neighborFinset a _).mp (close 1 (by decide))
    rw [←root] at e
    exact iff_of_true e.symm rfl
  · exact iff_of_false (neighbor_independent G tri a _ _ (close 2 (by decide)) (close 0 (by decide))) Bool.noConfusion
  · exact iff_of_false (neighbor_independent G tri a _ _ (close 2 (by decide)) (close 1 (by decide))) Bool.noConfusion
  · exact iff_of_false G.irrefl Bool.noConfusion
  · change G.Adj (f 2) (f 3) ↔ bit (r 2) 0=true
    simp only [r,bit0,decide_eq_true_eq]
  · change G.Adj (f 2) (f 4) ↔ bit (r 2) 1=true
    simp only [r,bit1,decide_eq_true_eq]
  · change G.Adj (f 2) (f 5) ↔ bit (r 2) 2=true
    simp only [r,bit2,decide_eq_true_eq]
  · have e := (G.mem_neighborFinset a _).mp (close 2 (by decide))
    rw [←root] at e
    exact iff_of_true e.symm rfl
  · change G.Adj (f 3) (f 0) ↔ bit (r 0) 0=true
    simp only [r,bit0,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 3) (f 1) ↔ bit (r 1) 0=true
    simp only [r,bit0,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 3) (f 2) ↔ bit (r 2) 0=true
    simp only [r,bit0,decide_eq_true_eq]
    exact G.adj_comm ..
  · exact iff_of_false G.irrefl Bool.noConfusion
  · change G.Adj (f 3) (f 4) ↔ bit t 0=true
    simp only [t,bit0,decide_eq_true_eq]
  · change G.Adj (f 3) (f 5) ↔ bit t 1=true
    simp only [t,bit1,decide_eq_true_eq]
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 3 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e.symm
  · change G.Adj (f 4) (f 0) ↔ bit (r 0) 1=true
    simp only [r,bit1,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 4) (f 1) ↔ bit (r 1) 1=true
    simp only [r,bit1,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 4) (f 2) ↔ bit (r 2) 1=true
    simp only [r,bit1,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 4) (f 3) ↔ bit t 0=true
    simp only [t,bit0,decide_eq_true_eq]
    exact G.adj_comm ..
  · exact iff_of_false G.irrefl Bool.noConfusion
  · change G.Adj (f 4) (f 5) ↔ bit t 2=true
    simp only [t,bit2,decide_eq_true_eq]
  · apply iff_of_false _ Bool.noConfusion
    intro e
    apply apart 4 (by decide)
    rw [←root]; exact (G.mem_neighborFinset _ _).mpr e.symm
  · change G.Adj (f 5) (f 0) ↔ bit (r 0) 2=true
    simp only [r,bit2,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 5) (f 1) ↔ bit (r 1) 2=true
    simp only [r,bit2,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 5) (f 2) ↔ bit (r 2) 2=true
    simp only [r,bit2,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 5) (f 3) ↔ bit t 1=true
    simp only [t,bit1,decide_eq_true_eq]
    exact G.adj_comm ..
  · change G.Adj (f 5) (f 4) ↔ bit t 2=true
    simp only [t,bit2,decide_eq_true_eq]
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
  · have e := (G.mem_neighborFinset a _).mp (close 2 (by decide))
    rw [←root] at e
    exact iff_of_true e rfl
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
end Erdos23AdjacentNine.ElevenLayout14
