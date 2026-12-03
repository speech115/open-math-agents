import RepeatedLayout15

/-! The four distinct intersections forced by an induced matching must fit
in the eleven singleton vertices. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FourMatchingExcluded15
open RepeatedLayout15 (Layout repeated)
open FourShapeTable15 (Label shape)
open private N symN from Deficit85
open private same_adj from FourCycleExcluded15
open private neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem common_are_singletons {k} (M : Layout G k) (i j : Label)
    (none : ∀ l,FourShapeTable15.edge (shape k) l i=true → FourShapeTable15.edge (shape k) l j=false) :
    N G (M.r i)∩N G (M.r j)⊆(repeated G)ᶜ := by
  intro x xm
  apply mem_compl.mpr
  intro xp
  obtain ⟨l,lx⟩ := M.cover x xp
  have hit (s) (h : x∈N G (M.r s)) := (M.adj l s).mp
    ((same_adj G lx rfl).mp (((G.mem_neighborFinset _ _).mp h).symm))
  have h := hit j (mem_inter.mp xm).2
  rw [none l (hit i (mem_inter.mp xm).1)] at h
  contradiction

private def a : Label → Label := ![0,0,1,1]
private def b : Label → Label := ![2,3,2,3]
private abbrev link := FourShapeTable15.edge (shape 0)
private theorem pairs : ∀ i,a i≠b i ∧ link (a i) (b i)=false ∧
    (∀ l,link l (a i)=true → link l (b i)=false) := by decide +kernel
private theorem conflicts : ∀ i j : Label,i≠j →
    link (a i) (a j)=true ∨ link (b i) (b j)=true := by decide +kernel

theorem no_matching (tri : G.CliqueFree 3) (alpha : G.indepNum≤8) (M : Layout G 0) : False := by
  classical
  let H := fun i => N G (M.r (a i))∩N G (M.r (b i))
  have wide (i) : 3≤(H i).card := M.three_common G tri alpha (pairs i).1 (fun e => by
    have h := (M.adj _ _).mp e
    change link (a i) (b i)=true at h
    rw [(pairs i).2.1] at h; contradiction)
  have sep {i j} (ne : i≠j) : Disjoint (H i) (H j) := by
    apply Finset.disjoint_left.mpr
    intro x xi xj
    rcases conflicts i j ne with aa|bb
    · exact neighbor_independent G tri x _ _ (symN G (mem_inter.mp xi).1) (symN G (mem_inter.mp xj).1) ((M.adj _ _).mpr aa)
    · exact neighbor_independent G tri x _ _ (symN G (mem_inter.mp xi).2) (symN G (mem_inter.mp xj).2) ((M.adj _ _).mpr bb)
  have sub : univ.biUnion H⊆(repeated G)ᶜ := by
    intro x xm
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp xm
    exact common_are_singletons G M _ _ (pairs i).2.2 xi
  have sum := card_le_card sub
  rw [card_biUnion (fun _ _ _ _ ne => sep ne),M.singles] at sum
  have floor := sum_le_sum (s:=(univ : Finset Label)) (fun i _ => wide i)
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at floor
  omega

/-- The quotient on four repeated classes must be a three-vertex path
and an isolate, or a four-vertex path. -/
theorem two_shapes_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34)
    (four : ((repeated G).image (fun x => G.neighborFinset x)).card=4) :
    Nonempty (Layout G 1) ∨ Nonempty (Layout G 2) := by
  obtain ⟨k,M⟩ := RepeatedLayout15.actual_layout_85 G sat order mass cap types p dp bad four
  fin_cases k
  · exact (no_matching G sat.prop (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le M.some).elim
  · exact Or.inl M
  · exact Or.inr M

#print axioms no_matching
#print axioms two_shapes_85
end Erdos23AdjacentNine.FourMatchingExcluded15
