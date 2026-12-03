import AdjacentNine
import DenseNeighborhoodCut
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.DenseSmall15
open private rect erase_vertex_edges induced_rect induced_tri reinsert_dense_vertex from DenseNeighborhoodCut
open private mono from AdjacentNine

abbrev Proper {V : Type*} (G : SimpleGraph V) := ∃ c : V → Bool,∀ x y,G.Adj x y → c x≠c y

universe u

private def Bound (n m : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),G.CliqueFree 3 → Fintype.card V=n →
    m≤G.edgeFinset.card → Proper G

/-- Delete a low-degree vertex, or apply the minimum-degree criterion directly. -/
private theorem step {n m k d : ℕ} (prev : Bound.{u} n k)
    (threshold : 2*(n+1)<5*d) (budget : k+d≤m+1)
    (sides : ∀ a b : ℕ,a+b=n → a*b+1<m) : Bound.{u} (n+1) m := by
  intro V _ G tri order edges
  classical
  by_cases large : ∀ v,d≤G.degree v
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hc : G.Colorable 2 := colorable_of_cliqueFree_lt_minDegree tri (by
      rw [order]; have bound := G.le_minDegree_of_forall_le_degree d large; omega)
    let c : G.Coloring Bool := hc.toColoring (by decide)
    exact ⟨c,fun _ _ => c.valid⟩
  push Not at large
  obtain ⟨v,low⟩ := large
  let R := (univ : Finset V).erase v
  let H := G.comap (Subtype.val : R → V)
  have rn : R.card=n := by simp [R,order]
  have rem := erase_vertex_edges G v
  have twice := induced_rect G R
  change rect G R R + 2*G.degree v=2*G.edgeFinset.card at rem
  change rect G R R=2*H.edgeFinset.card at twice
  have enough : k≤H.edgeFinset.card := by omega
  obtain ⟨c,ok⟩ := prev H (induced_tri G tri R) (by simpa only [Fintype.card_coe] using rn) enough
  exact reinsert_dense_vertex G tri v c ok fun a b ab => (sides a b (by omega)).trans_le edges

private theorem three : Bound.{u} 3 3 := by
  intro V _ G tri order edges
  have cap := SimpleGraph.CliqueFree.card_edgeFinset_le (r:=2) tri
  dsimp only at cap
  rw [order] at cap
  norm_num at cap
  omega

private theorem four : Bound.{u} 4 4 :=
  step (d:=2) three (by decide) (by decide) (by
    intro a b h; have : a≤3 := by omega
    interval_cases a <;> omega)
private theorem five : Bound.{u} 5 6 :=
  step (d:=3) four (by decide) (by decide) (by
    intro a b h; have : a≤4 := by omega
    interval_cases a <;> omega)
private theorem six : Bound.{u} 6 8 :=
  step (d:=3) five (by decide) (by decide) (by
    intro a b h; have : a≤5 := by omega
    interval_cases a <;> omega)
private theorem seven : Bound.{u} 7 11 :=
  step (d:=3) six (by decide) (by decide) (by
    intro a b h; have : a≤6 := by omega
    interval_cases a <;> omega)
private theorem eight : Bound.{u} 8 14 :=
  step (d:=4) seven (by decide) (by decide) (by
    intro a b h; have : a≤7 := by omega
    interval_cases a <;> omega)

theorem six_bipartite {V : Type u} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V=6) (edges : 8≤G.edgeFinset.card) : Proper G :=
  six G tri order edges

theorem nine_cut {V : Type u} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (order : Fintype.card V=9) (edges : 17≤G.edgeFinset.card) :
    ∃ c : V → Bool,lossOn G univ c≤2 := by
  classical
  by_cases many : 18≤G.edgeFinset.card
  · obtain ⟨c,ok⟩ := DenseNeighborhoodCut.dense_nine_bipartite G tri order many
    refine ⟨c,?_⟩
    have zero : lossOn G univ c=0 := by
      apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
      by_cases a : G.Adj x y
      · simp [mono,a,ok x y a]
      · simp [mono,a]
    omega
  have low : ∃ v,G.degree v≤3 := by
    by_contra! high
    have vol := sum_le_sum (s := (univ : Finset V)) (fun x _ => show 4≤G.degree x by have := high x; omega)
    simp only [sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges] at vol
    omega
  obtain ⟨v,small⟩ := low
  let R := (univ : Finset V).erase v
  let H := G.comap (Subtype.val : R → V)
  have rn : R.card=8 := by simp [R,order]
  have rem := erase_vertex_edges G v
  have twice := induced_rect G R
  change rect G R R + 2*G.degree v=2*G.edgeFinset.card at rem
  change rect G R R=2*H.edgeFinset.card at twice
  have enough : 14≤H.edgeFinset.card := by omega
  obtain ⟨d,ok⟩ := eight H (induced_tri G tri R) (by simpa only [Fintype.card_coe] using rn) enough
  let c (x : V) := if h : x∈R then d ⟨x,h⟩ else false
  have zero : lossOn G R c=0 := by
    apply sum_eq_zero; intro x xm; apply sum_eq_zero; intro y ym
    have cut (a : G.Adj x y) := ok ⟨x,xm⟩ ⟨y,ym⟩ a
    by_cases a : G.Adj x y
    · simp [mono,c,xm,ym,a,cut a]
    · simp [mono,a]
  have sep : Disjoint R {v} := disjoint_singleton_right.mpr (notMem_erase _ _)
  obtain ⟨col,bound⟩ := extend_cut G R {v} c sep
  have allv : R∪{v}=univ := by ext x; by_cases h : x=v <;> simp [R,h]
  rw [allv,zero,sum_singleton] at bound
  exact ⟨col,by omega⟩

#print axioms six_bipartite
#print axioms nine_cut
end Erdos23AdjacentNine.DenseSmall15
