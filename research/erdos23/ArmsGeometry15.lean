import FiveTripleDistance15

/-! In a maximal triangle-free graph the edges between the exclusive
neighbourhoods of two vertices are determined by the residual graph. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ArmsGeometry15
open TwinRegion85
open private N symN from Deficit85
open private mask neighbor_independent from AdjacentNine
open private common_of_nonedge from ThreeSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev arm (a b : V) := N G a \ N G b

/-- A missing edge between opposite arms has a common neighbour in the
residual set. Conversely, any such witness prevents the edge. -/
theorem cross_iff (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    {a b x y : V} (xl : x∈arm G a b) (yr : y∈arm G b a) :
    G.Adj x y ↔ Disjoint (mask G (rest G a b) x) (mask G (rest G a b) y) := by
  classical
  obtain ⟨xa,xb⟩ := mem_sdiff.mp xl
  obtain ⟨yb,ya⟩ := mem_sdiff.mp yr
  constructor
  · intro xy
    apply Finset.disjoint_left.mpr
    intro w wx wy
    exact neighbor_independent G sat.prop w x y (symN G (mem_inter.mp wx).1) (symN G (mem_inter.mp wy).1) xy
  · intro sep
    by_contra miss
    obtain ⟨w,xw,yw⟩ := common_of_nonedge G sat (p:=x) (q:=y) (fun eq => ya (eq ▸ xa)) miss
    have wd : w∈rest G a b := by
      apply mem_compl.mpr
      intro m
      rcases mem_union.mp m with e|u
      · rcases mem_union.mp e with ea|eb
        · exact ya ((mem_filter.mp ea).2 ▸ (G.mem_neighborFinset _ _).mpr yw.symm)
        · exact xb ((mem_filter.mp eb).2 ▸ (G.mem_neighborFinset _ _).mpr xw.symm)
      · rcases mem_union.mp u with wa|wb
        · exact neighbor_independent G sat.prop a x w xa wa xw
        · exact neighbor_independent G sat.prop b y w yb wb yw
    exact Finset.disjoint_left.mp sep (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,wd⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yw,wd⟩)

/-- The first arm sees its own endpoint class, its residual trace, and the
vertices of the other arm whose residual traces are disjoint from it. -/
theorem arm_row (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    {a b x : V} (xl : x∈arm G a b) :
    N G x=twins G a ∪ mask G (rest G a b) x ∪
      (arm G b a).filter (fun y => Disjoint (mask G (rest G a b) x) (mask G (rest G a b) y)) := by
  classical
  obtain ⟨xa,xb⟩ := mem_sdiff.mp xl
  ext y
  constructor
  · intro m
    by_cases e : y∈ends G a b
    · rcases mem_union.mp e with h|h
      · exact mem_union_left _ (mem_union_left _ h)
      · exact (xb ((mem_filter.mp h).2 ▸ symN G m)).elim
    by_cases u : y∈around G a b
    · have ya : y∉N G a := fun h => neighbor_independent G sat.prop a x y xa h ((G.mem_neighborFinset _ _).mp m)
      have yr : y∈arm G b a := mem_sdiff.mpr ⟨(mem_union.mp u).resolve_left ya,ya⟩
      exact mem_union_right _ (mem_filter.mpr ⟨yr,(cross_iff G sat xl yr).mp ((G.mem_neighborFinset _ _).mp m)⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨m,mem_compl.mpr (fun h => (mem_union.mp h).elim e u)⟩))
  · intro m
    rcases mem_union.mp m with h|h
    · rcases mem_union.mp h with t|d
      · exact symN G ((mem_filter.mp t).2.symm ▸ xa)
      · exact (mem_inter.mp d).1
    · obtain ⟨yr,sep⟩ := mem_filter.mp h
      exact (G.mem_neighborFinset _ _).mpr ((cross_iff G sat xl yr).mpr sep)

private theorem arm_types (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G) (a b : V) :
    ((arm G a b).image (N G)).card ≤ ((arm G a b).image (mask G (rest G a b))).card := by
  classical
  let D := rest G a b
  let f := fun s : Finset V => twins G a ∪ s ∪ (arm G b a).filter (fun y => Disjoint s (mask G D y))
  have eq : (arm G a b).image (N G)=((arm G a b).image (mask G D)).image f := by
    rw [image_image]
    exact image_congr (fun x h => arm_row G sat h)
  rw [eq]
  exact card_image_le

/-- Every neighbourhood outside the endpoint classes, shared neighbours
and residual vertices is determined by a trace on one of the two arms. -/
theorem type_bound (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G) (a b : V) :
    let D := rest G a b
    (univ.image (N G)).card ≤ 2 + ((shared G a b).image (N G)).card + D.card +
      ((arm G a b).image (mask G D)).card + ((arm G b a).image (mask G D)).card := by
  classical
  intro D
  let E := ends G a b
  let X := shared G a b
  let L := arm G a b
  let R := arm G b a
  have parts : univ=E∪X∪D∪L∪R := by
    symm
    apply eq_univ_iff_forall.mpr
    intro v
    by_cases e : v∈E
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ e)))
    by_cases va : v∈N G a <;> by_cases vb : v∈N G b
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨va,vb⟩))))
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨va,vb⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨vb,va⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_compl.mpr fun h =>
        (mem_union.mp h).elim e fun u => (mem_union.mp u).elim va vb)))
  have ec : (E.image (N G)).card≤2 := by
    have sub : E.image (N G)⊆{N G a,N G b} := by
      intro s sm
      obtain ⟨v,ve,rfl⟩ := mem_image.mp sm
      rcases mem_union.mp ve with va|vb
      · exact mem_insert.mpr (Or.inl (mem_filter.mp va).2)
      · exact mem_insert_of_mem (mem_singleton.mpr (mem_filter.mp vb).2)
    exact (card_le_card sub).trans (card_le_two)
  have left := arm_types G sat a b
  have right := arm_types G sat b a
  have swap : rest G b a=D := by simp only [D,rest,ends,around,union_comm (twins G b) (twins G a),union_comm (N G b) (N G a)]
  rw [swap] at right
  calc
    _ = (((E.image (N G) ∪ X.image (N G)) ∪ D.image (N G)) ∪ L.image (N G) ∪ R.image (N G)).card := by rw [parts]; simp only [image_union]
    _ ≤ _ := by
      have h₁ := card_union_le (E.image (N G)) (X.image (N G))
      have h₂ := card_union_le (E.image (N G) ∪ X.image (N G)) (D.image (N G))
      have h₃ := card_union_le (E.image (N G) ∪ X.image (N G) ∪ D.image (N G)) (L.image (N G))
      have h₄ := card_union_le (E.image (N G) ∪ X.image (N G) ∪ D.image (N G) ∪ L.image (N G)) (R.image (N G))
      have hd := card_image_le (s:=D) (f:=N G)
      change (L.image _).card≤(L.image (mask G D)).card at left
      change (R.image _).card≤(R.image (mask G D)).card at right
      change _≤2+(X.image (N G)).card+D.card+(L.image (mask G D)).card+(R.image (mask G D)).card
      omega

#print axioms cross_iff
#print axioms arm_row
#print axioms type_bound
end Erdos23AdjacentNine.ArmsGeometry15
