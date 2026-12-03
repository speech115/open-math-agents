import SixRepeatedCut15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.CloneCut15
open DenseSmall15 (Proper)
open private arc arc_sum arc_symm from DenseNeighborhoodCut
open private mono from AdjacentNine
open private eight from DenseSmall15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The additional vertex has the same open neighbourhood as v. -/
def clone (v : V) : SimpleGraph (Option V) := G.comap (fun x => x.getD v)

omit [Fintype V] in
private theorem triangle_free (v : V) (tri : G.CliqueFree 3) : (clone G v).CliqueFree 3 := by
  intro s hs
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
  exact tri _ (is3Clique_triple_iff.mpr (show G.Adj (a.getD v) (b.getD v) ∧
    G.Adj (a.getD v) (c.getD v) ∧ G.Adj (b.getD v) (c.getD v) from ⟨ab,ac,bc⟩))

theorem clone_edges (v : V) : (clone G v).edgeFinset.card=G.edgeFinset.card+G.degree v := by
  classical
  let H := clone G v
  have row (x : Option V) : H.degree x=arc G (x.getD v) v+G.degree (x.getD v) := by
    rw [←arc_sum H x,Fintype.sum_option]
    change arc G (x.getD v) v+(∑ y,arc G (x.getD v) y)=_
    rw [arc_sum]
  have volume := H.sum_degrees_eq_twice_card_edges
  rw [sum_congr (s₁:=univ) rfl (fun x _ => row x),Fintype.sum_option] at volume
  simp only [Option.getD_none,Option.getD_some,Finset.sum_add_distrib] at volume
  have col : (∑ x,arc G x v)=G.degree v := by
    simpa only [arc_symm G _ v] using arc_sum G v
  rw [col,G.sum_degrees_eq_twice_card_edges] at volume
  have diag : arc G v v=0 := by simp [arc]
  change H.edgeFinset.card=_
  omega

private theorem restrict_loss (v : V) (c : Option V → Bool) :
    lossOn G univ (fun x => c (some x)) ≤ lossOn (clone G v) univ c := by
  unfold lossOn
  rw [Fintype.sum_option]
  apply le_add_of_le_right
  apply sum_le_sum; intro x _
  rw [Fintype.sum_option]
  exact Nat.le_add_left _ _

/-- A triangle-free graph of order eight and size at least thirteen needs
at most one edge removed to become bipartite. -/
theorem eight_cut (tri : G.CliqueFree 3) (order : Fintype.card V=8)
    (size : 13≤G.edgeFinset.card) : ∃ c : V → Bool,lossOn G univ c≤2 := by
  have hi : ∃ v,4≤G.degree v := by
    by_contra! small
    have h := sum_le_sum (s:=univ) (fun v _ => show G.degree v≤3 by have := small v; omega)
    rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Nat.nsmul_eq_mul,order] at h
    omega
  obtain ⟨v,d⟩ := hi
  have n : Fintype.card (Option V)=9 := by rw [Fintype.card_option,order]
  have m : 17≤(clone G v).edgeFinset.card := by rw [clone_edges]; omega
  obtain ⟨c,h⟩ := DenseSmall15.nine_cut (clone G v) (triangle_free G v tri) n m
  exact ⟨fun x => c (some x),(restrict_loss G v c).trans h⟩

/-- At order seven and size ten, a vertex of degree four forces a proper
bipartition. -/
theorem seven_bipartite (tri : G.CliqueFree 3) (order : Fintype.card V=7)
    (size : 10≤G.edgeFinset.card) (v : V) (hi : 4≤G.degree v) : Proper G := by
  have n : Fintype.card (Option V)=8 := by rw [Fintype.card_option,order]
  have m : 14≤(clone G v).edgeFinset.card := by rw [clone_edges]; omega
  obtain ⟨c,ok⟩ := eight (clone G v) (triangle_free G v tri) n m
  exact ⟨fun x => c (some x),fun x y h => ok (some x) (some y) h⟩

#print axioms eight_cut
#print axioms seven_bipartite
end Erdos23AdjacentNine.CloneCut15
