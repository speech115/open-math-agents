import IsolatedBiclique15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThreeCandidates15
open private N from Deficit85
open private Independent neighbor_independent from AdjacentNine
open private common_of_nonedge from ThreeSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem pair_independent {a b : V} (h : ¬G.Adj a b) : Independent G {a,b} := by
  intro x xm y ym
  simp only [mem_insert,mem_singleton] at xm ym
  rcases xm with rfl|rfl <;> rcases ym with rfl|rfl
  · exact G.irrefl
  · exact h
  · exact fun e => h e.symm
  · exact G.irrefl

/-- A triangle-free graph on at most three vertices has a vertex meeting
every edge, with an arbitrary choice if the graph is empty. -/
theorem star_centre [Nonempty V] (tri : G.CliqueFree 3) (D : Finset V) (small : D.card≤3) :
    ∃ a : V,Independent G (D.erase a) := by
  classical
  by_cases three : D.card=3
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp three
    by_cases h : G.Adj a b
    · by_cases k : G.Adj a c
      · have no := neighbor_independent G tri a b c ((G.mem_neighborFinset _ _).mpr h) ((G.mem_neighborFinset _ _).mpr k)
        exact ⟨a,by simpa [ab,ac,Ne.symm ab,Ne.symm ac] using pair_independent G no⟩
      · refine ⟨b,?_⟩
        have e : ({a,b,c} : Finset V).erase b={a,c} := by ext x; simp; grind
        rw [e]; exact pair_independent G k
    · refine ⟨c,?_⟩
      have e : ({a,b,c} : Finset V).erase c={a,b} := by ext x; simp; grind
      rw [e]; exact pair_independent G h
  · obtain emp|⟨a,am⟩ := D.eq_empty_or_nonempty
    · subst D; exact ⟨Classical.choice inferInstance,by simp [Independent]⟩
    · have size : (D.erase a).card≤1 := by rw [card_erase_of_mem am]; omega
      exact ⟨a,fun x xm y ym => by have e := card_le_one.mp size x xm y ym; subst y; exact G.irrefl⟩

/-- Distinct maximal independent neighbourhoods whose differences lie in D
are distinguished by adjacency to a vertex covering all edges of D. -/
theorem at_most_two [Nonempty V] (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (T D : Finset V) (small : D.card≤3) (ind : Independent G T)
    (sameOutside : ∀ x∈T,∀ y∈T,∀ u∉D,G.Adj x u ↔ G.Adj y u)
    (unique : ∀ x∈T,∀ y∈T,N G x=N G y → x=y) : T.card≤2 := by
  classical
  obtain ⟨a,away⟩ := star_centre G sat.prop D small
  let tag (x : V) := decide (G.Adj x a)
  have injective : Set.InjOn tag (T : Set V) := by
    intro x xm y ym eq
    have seen : G.Adj x a ↔ G.Adj y a := by
      change decide (G.Adj x a)=decide (G.Adj y a) at eq
      exact decide_eq_decide.mp eq
    have transfer {x y} (xm : x∈T) (ym : y∈T) (co : G.Adj x a ↔ G.Adj y a)
        {u} (xu : G.Adj x u) : G.Adj y u := by
      by_contra yu
      have um : u∈D := by by_contra outside; exact yu ((sameOutside x xm y ym u outside).mp xu)
      have ne : y≠u := by rintro rfl; exact ind x xm y ym xu
      obtain ⟨v,yv,uv⟩ := common_of_nonedge G sat ne yu
      have xv : ¬G.Adj x v := fun e => neighbor_independent G sat.prop x u v
        ((G.mem_neighborFinset _ _).mpr xu) ((G.mem_neighborFinset _ _).mpr e) uv
      have vm : v∈D := by by_contra outside; exact xv ((sameOutside x xm y ym v outside).mpr yv)
      have ua : u≠a := by rintro rfl; exact yu (co.mp xu)
      have va : v≠a := by rintro rfl; exact xv (co.mpr yv)
      exact away u (mem_erase.mpr ⟨ua,um⟩) v (mem_erase.mpr ⟨va,vm⟩) uv
    apply unique x xm y ym; ext u
    exact (G.mem_neighborFinset _ _).trans ((Iff.intro (transfer xm ym seen) (transfer ym xm seen.symm)).trans (G.mem_neighborFinset _ _).symm)
  rw [←card_image_of_injOn injective]
  exact (card_le_univ _).trans_eq (by decide)

#print axioms at_most_two
end Erdos23AdjacentNine.ThreeCandidates15
