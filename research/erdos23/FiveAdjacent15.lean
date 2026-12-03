import ArmTally15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveAdjacent15
open ArmTraceLabels15 ArmsGeometry15 TwinRegion85 ArmTally15 ArmCounts15
open RepeatedLayout15 (repeated)
open private N from Deficit85
open private mask from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The count vector of one arm satisfies the degree bound against the
other arm. Its cross-degree at each vertex counts the compatible labels. -/
private theorem one_arm (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (cap : ∀ x,G.degree x≤8) (a b : V) (H : Region G a b) (three : (twins G a).card=3)
    (D : Finset V) (dEq : rest G a b=D) (f : Fin 3 ↪ V) (l : V → I)
    (rows : ∀ x,mask G D x=(template (l x)).map f) :
    let L := arm G a b
    let R := arm G b a
    fits (counts L l) (counts R l)=true ∧ ∀ x∈L,(mask G R x).card=entry (compatible (counts R l)) (l x) := by
  classical
  intro L R
  let c := counts R l
  have dr : Disjoint D R := Finset.disjoint_left.mpr (by
    intro y yd yr
    exact mem_compl.mp (dEq.symm ▸ yd : y∈rest G a b) (mem_union_right _ (mem_union_right _ (mem_sdiff.mp yr).1)))
  have td : Disjoint (twins G a) D := Finset.disjoint_left.mpr (by
    intro y yt yd
    exact mem_compl.mp (dEq.symm ▸ yd : y∈rest G a b) (mem_union_left _ (mem_union_left _ yt)))
  have tr : Disjoint (twins G a) R := Finset.disjoint_left.mpr fun _ t r =>
    Finset.disjoint_left.mp H.separated (mem_union_left _ t) (mem_union_right _ (mem_sdiff.mp r).1)
  have filterEq (x) : R.filter (fun y => Disjoint (mask G D x) (mask G D y))=R.filter (fun y => can (l x) (l y)=true) := by
    apply filter_congr; intro y _
    rw [rows,rows,Finset.disjoint_map,can_iff]
  have sizeRow (x) : (mask G D x).card=size (l x) := by rw [rows,card_map,size_eq]
  have degree (x) (hx : x∈L) : 3+size (l x)+entry (compatible c) (l x)=G.degree x := by
    let Y := R.filter (fun y => can (l x) (l y)=true)
    have yr : Y⊆R := filter_subset ..
    have sep : Disjoint (twins G a∪mask G D x) Y :=
      Finset.disjoint_union_left.mpr ⟨tr.mono_right yr,(dr.mono_left inter_subset_right).mono_right yr⟩
    have row := arm_row G sat hx
    rw [dEq,filterEq] at row
    have eq := congrArg card row
    change (N G x).card=(twins G a∪mask G D x∪Y).card at eq
    rw [G.card_neighborFinset_eq_degree,card_union_of_disjoint sep,card_union_of_disjoint
      (show Disjoint (twins G a) (mask G D x) from td.mono_right inter_subset_right),three,sizeRow,
      show Y.card=entry (compatible c) (l x) from compatible_eq R l (l x)] at eq
    exact eq.symm
  refine ⟨fits_of_bounds _ _ (fun r pos => ?_),?_⟩
  · rw [occurrence] at pos
    obtain ⟨x,xm⟩ := card_pos.mp pos
    obtain ⟨hx,h⟩ := mem_filter.mp xm
    have d := degree x hx
    have lim := cap x
    rw [h] at d
    change size r+entry (compatible c) r≤5
    omega
  · intro x hx
    have eq : mask G R x=R.filter (fun y => Disjoint (mask G D x) (mask G D y)) := by
      ext y
      by_cases yr : y∈R
      · have iff := cross_iff G sat hx yr
        rw [dEq] at iff
        exact ⟨fun m => mem_filter.mpr ⟨yr,iff.mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩,
          fun m => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (iff.mpr (mem_filter.mp m).2),yr⟩⟩
      · exact ⟨fun m => (yr (mem_inter.mp m).2).elim,fun m => (yr (mem_filter.mp m).1).elim⟩
    rw [eq,filterEq,compatible_eq]

/-- Two nonadjacent triple classes would force 30 edges in the arm count.
The verified capacity bound for the six allowed traces is 29. -/
theorem nonadjacent_impossible (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (cap : ∀ x,G.degree x≤8) (a b : V) (diff : N G a≠N G b) (non : ¬G.Adj a b)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (front :
      let D := rest G a b
      let L := arm G a b
      let R := arm G b a
      D.card=3 ∧ L.card=5 ∧ R.card=5 ∧ (∃ i∈D,∃ j∈D,G.Adj i j) ∧
      8≤(L.image (mask G D)).card+(R.image (mask G D)).card ∧
      (∑ x∈L,(mask G D x).card)+(∑ x∈R,(mask G D x).card)+(∑ x∈R,(mask G L x).card)=30) : False := by
  classical
  let D := rest G a b
  let L := arm G a b
  let R := arm G b a
  obtain ⟨dc,lc,rc,edge,many,mass⟩ := front
  obtain ⟨f,l,rows⟩ := labels G sat.prop D dc edge
  have swap : rest G b a=D := by simp only [D,rest,ends,around,union_comm (twins G b) (twins G a),union_comm (N G b) (N G a)]
  have lr := (one_arm G sat cap a b (region G sat a b diff non) ta D rfl f l rows).1
  obtain ⟨rl,deg⟩ := one_arm G sat cap b a (region G sat b a diff.symm (fun h => non h.symm)) tb D swap f l rows
  have cardBound (A : Finset V) : (A.image (mask G D)).card≤support (counts A l) := by
    let decode := fun r => (template r).map f
    have eq : A.image (mask G D)=(A.image l).image decode := by rw [image_image]; exact image_congr (fun x _ => rows x)
    rw [eq,←support_eq]
    exact card_image_le
  have lN := cardBound L
  have rN := cardBound R
  change 8≤(L.image (mask G D)).card+(R.image (mask G D)).card at many
  have m : 8≤support (counts R l)+support (counts L l) := by omega
  have lim := at_most_29 (counts R l) (counts L l) ((total_eq R l).trans rc) ((total_eq L l).trans lc) m rl lr
  have weights (A : Finset V) : (∑ x∈A,(mask G D x).card)=weight (counts A l) := by
    rw [←weight_eq]; apply sum_congr rfl; intro x _; rw [rows,card_map,size_eq]
  change (∑ x∈L,(mask G D x).card)+(∑ x∈R,(mask G D x).card)+(∑ x∈R,(mask G L x).card)=30 at mass
  rw [weights,weights,sum_congr (s₁:=R) rfl deg,across_eq] at mass
  change weight (counts L l)+weight (counts R l)+across (counts R l) (counts L l)=30 at mass
  omega

/-- In the 85-edge, degree-five, fifteen-type case with five repeated
types, every obstruction has adjacent triple classes. -/
theorem adjacent_triples_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (five : ((repeated G).image (N G)).card=5) (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) :
    ∃ a b,N G a≠N G b ∧ (twins G a).card=3 ∧ (twins G b).card=3 ∧ G.Adj a b := by
  obtain ⟨a,b,diff,ta,tb,split⟩ := ArmsLedger15.arms_frontier_85 G sat order mass cap types p dp five bad
  refine ⟨a,b,diff,ta,tb,split.elim id (fun ⟨non,front⟩ => ?_)⟩
  exact (nonadjacent_impossible G sat cap a b diff non ta tb front).elim

#print axioms nonadjacent_impossible
#print axioms adjacent_triples_85
end Erdos23AdjacentNine.FiveAdjacent15
