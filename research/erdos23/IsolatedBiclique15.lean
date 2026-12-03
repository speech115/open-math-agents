import BipartiteCoreCut15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.IsolatedBiclique15
open SixClasses15 SixTraceLabels15
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private N S from Deficit85
open private Independent neighbor_independent from AdjacentNine
open private same_adj from FourCycleExcluded15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def edge (i j : Label) : Prop :=
  (i.val < 2 ∧ 2 ≤ j.val ∧ j.val < 5) ∨ (j.val < 2 ∧ 2 ≤ i.val ∧ i.val < 5)

/-- The isolated class has eight neighbours among nine singletons. Remove
its fibre and the exceptional singleton; they are independent. -/
theorem sixteen_edges (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x ≤ 8)
    (g : Label → V) (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ edge i j)
    (nine : (S G).card=9) (full : G.degree (g 5)=8) (small : (twins G (g 5)).card ≤ 3) :
    ∃ c : V → Bool,lossOn G univ c ≤ 32 := by
  classical
  let C := N G (g 5)
  let D := S G \ C
  let T := twins G (g 5)
  let I := T ∪ D
  let A := (repeated G).filter fun x => ∃ i : Label,i.val < 2 ∧ N G x=N G (g i)
  let B := (repeated G).filter fun x => ∃ i : Label,(2 ≤ i.val ∧ i.val < 5) ∧ N G x=N G (g i)
  have adj {x y} {i j : Label} (hx : N G x=N G (g i)) (hy : N G y=N G (g j)) :
      G.Adj x y ↔ edge i j := (same_adj G hx hy).trans (shape i j)
  have sub : C ⊆ S G := by
    intro x xm
    by_contra outside
    obtain ⟨i,hi⟩ := cover x (mem_compl.mpr outside)
    have e : edge 5 i := (adj rfl hi).mp ((G.mem_neighborFinset _ _).mp xm)
    simp [edge] at e
  have csize : C.card=8 := (G.card_neighborFinset_eq_degree _).trans full
  have dsize : D.card=1 := by rw [show D=S G\C from rfl,card_sdiff_of_subset sub,nine,csize]
  have few : I.card ≤ 4 := by have h := card_union_le T D; change T.card ≤ 3 at small; change (T∪D).card ≤ 4; omega
  have ti : Independent G T := by
    intro x xm y ym xy
    have nx := (mem_filter.mp xm).2
    have ny := (mem_filter.mp ym).2
    exact G.irrefl ((same_adj G nx ny).mp xy)
  have di : Independent G D := by
    obtain ⟨v,one⟩ := card_eq_one.mp dsize
    intro x xm y ym xy
    rw [one,mem_singleton] at xm ym; subst x; subst y; exact G.irrefl xy
  have td {x y} (xm : x∈T) (ym : y∈D) : ¬G.Adj x y := by
    intro h
    have nx : N G x=N G (g 5) := (mem_filter.mp xm).2
    exact (mem_sdiff.mp ym).2 (show y ∈ N G (g 5) by rw [←nx]; exact (G.mem_neighborFinset _ _).mpr h)
  have ii : Independent G I := by
    intro x xm y ym h
    rcases mem_union.mp xm with xt|xd <;> rcases mem_union.mp ym with yt|yd
    · exact ti x xt y yt h
    · exact td xt yd h
    · exact td yt xd h.symm
    · exact di x xd y yd h
  have ai : Independent G A := by
    intro x xm y ym h
    obtain ⟨i,li,xi⟩ := (mem_filter.mp xm).2
    obtain ⟨j,lj,yj⟩ := (mem_filter.mp ym).2
    have e := (adj xi yj).mp h
    unfold edge at e; omega
  have bi : Independent G B := by
    intro x xm y ym h
    obtain ⟨i,li,xi⟩ := (mem_filter.mp xm).2
    obtain ⟨j,lj,yj⟩ := (mem_filter.mp ym).2
    have e := (adj xi yj).mp h
    unfold edge at e; omega
  have cross (x) (xm : x∈A) (y) (ym : y∈B) : G.Adj x y := by
    obtain ⟨i,li,xi⟩ := (mem_filter.mp xm).2
    obtain ⟨j,lj,yj⟩ := (mem_filter.mp ym).2
    exact (adj xi yj).mpr (Or.inl ⟨li,lj⟩)
  have part (x) (outside : x∉I) : x∈A ∨ x∈B ∨ x∈C := by
    by_cases single : x∈S G
    · right; right; by_contra h
      exact outside (mem_union_right T (mem_sdiff.mpr ⟨single,h⟩))
    · have xp : x∈repeated G := mem_compl.mpr single
      obtain ⟨i,xi⟩ := cover x xp
      by_cases li : i.val < 2
      · exact Or.inl (mem_filter.mpr ⟨xp,i,li,xi⟩)
      · by_cases ri : i.val < 5
        · exact Or.inr (Or.inl (mem_filter.mpr ⟨xp,i,⟨by omega,ri⟩,xi⟩))
        · have five : i=5 := Fin.ext (by change i.val=5; omega)
          subst i; exact (outside (mem_union_left D (mem_filter.mpr ⟨mem_univ _,xi⟩))).elim
  exact BipartiteCoreCut15.cut G tri cap A B C I part ai bi (fun x xm y ym => neighbor_independent G tri (g 5) x y xm ym) ii few cross

theorem isolated_biclique_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x ≤ 8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (g : Label → V) (near : ∀ i,g i∈repeated G)
    (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i)) (shape : ∀ i j,G.Adj (g i) (g j) ↔ edge i j) :
    ∃ c : V → Bool,lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let K : Case G p := ⟨sat,order,mass,cap,types,dp,six,bad⟩
  have small := SixClassContacts15.class_size G K (near 5)
  obtain ⟨c,h⟩ := sixteen_edges G sat.prop cap g cover shape (counts G K).2.1
    (repeated_full G K (near 5)) (by omega)
  exact bad ⟨c,by omega⟩

#print axioms sixteen_edges
#print axioms isolated_biclique_cut_85
end Erdos23AdjacentNine.IsolatedBiclique15
