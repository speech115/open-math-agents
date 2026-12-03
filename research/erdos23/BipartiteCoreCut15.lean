import SquarePathCut15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.BipartiteCoreCut15
open private Independent mask neighbor_independent from AdjacentNine
open private mask_add split_row_coloring from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem extend_rows (U I : Finset V) (sub : I⊆U) (ind : Independent G I)
    (c : V → Bool) (proper : ∀ x∈U \ I,∀ y∈U \ I,G.Adj x y → c x≠c y)
    (b : V → ℕ) (bound : ∀ x∈I,(mask G (U \ I) x).card≤2*b x+1) :
    ∃ d : V → Bool,lossOn G U d≤2*(∑ x∈I,b x) := by
  classical
  let T := U \ I
  let L := T.filter fun x => c x=true
  let R := T.filter fun x => c x=false
  have sep : Disjoint L R := disjoint_left.mpr fun x hl hr => by
    have := (mem_filter.mp hl).2; have := (mem_filter.mp hr).2; simp_all
  have split : L∪R=T := by
    ext x; simp only [L,R,mem_union,mem_filter]; cases c x <;> simp
  have li : Independent G L := fun x hx y hy xy =>
    proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have ri : Independent G R := fun x hx y hy xy =>
    proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have dis : Disjoint (L∪R) I := by rw [split]; exact disjoint_left.mpr fun x hx => (mem_sdiff.mp hx).2
  obtain ⟨d,loss⟩ := split_row_coloring G L R I sep dis li ind
  have union : T∪I=U := by rw [union_comm]; exact union_sdiff_of_subset sub
  rw [split,union] at loss
  have zero : (∑ x∈R,(mask G R x).card)=0 := sum_eq_zero fun x hx => card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun y hy => ri x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  have limit := sum_le_sum (s:=I) (fun x hx => show min (mask G L x).card (mask G R x).card≤b x by
    have eq := mask_add G x L R sep; rw [split] at eq
    have := bound x hx; change (mask G T x).card≤2*b x+1 at this; omega)
  exact ⟨d,by omega⟩

/-- Removing at most four independent vertices leaves a complete bipartite core
with an independent set attached to it. A triangle-free graph of maximum
degree eight of this form has at most sixteen monochromatic unordered edges. -/
theorem cut (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) (A B C I : Finset V)
    (partition : ∀ x,x∉I → x∈A ∨ x∈B ∨ x∈C)
    (left : Independent G A) (right : Independent G B) (extra : Independent G C)
    (deleted : Independent G I) (few : I.card≤4)
    (cross : ∀ x∈A,∀ y∈B,G.Adj x y) : ∃ d : V → Bool,lossOn G univ d≤32 := by
  classical
  let col (x : V) : Bool := decide (x∈B ∨ ∃ a∈A,G.Adj x a)
  have ca {x} (xm : x∈A) : col x=false := by
    apply decide_eq_false
    rintro (xb|⟨a,am,xa⟩)
    · exact G.irrefl (cross x xm x xb)
    · exact left x xm a am xa
  have cb {x} (xm : x∈B) : col x=true := decide_eq_true (Or.inl xm)
  have proper (x) (xm : x∈univ\I) (y) (ym : y∈univ\I) (adj : G.Adj x y) : col x≠col y := by
    have xy {v w} (vA : v∈A) (e : G.Adj v w) : col v≠col w := by
      have hc : col w=true := decide_eq_true (Or.inr ⟨v,vA,e.symm⟩)
      rw [ca vA,hc]; decide
    have zy {v w} (vB : v∈B) (e : G.Adj v w) : col v≠col w := by
      have hc : col w=false := by
        apply decide_eq_false
        rintro (wb|⟨a,am,wa⟩)
        · exact right v vB w wb e
        · exact neighbor_independent G tri w v a ((G.mem_neighborFinset _ _).mpr e.symm)
            ((G.mem_neighborFinset _ _).mpr wa) (cross a am v vB).symm
      rw [cb vB,hc]; decide
    rcases partition x (mem_sdiff.mp xm).2 with hx|hx|hx
    · exact xy hx adj
    · exact zy hx adj
    · rcases partition y (mem_sdiff.mp ym).2 with hy|hy|hy
      · exact (xy hy adj.symm).symm
      · exact (zy hy adj.symm).symm
      · exact (extra x hx y hy adj).elim
  have bound (x) (_ : x∈I) : (mask G (univ\I) x).card≤2*4+1 := by
    have h := card_le_card (inter_subset_left : G.neighborFinset x ∩ (univ\I) ⊆ G.neighborFinset x)
    rw [G.card_neighborFinset_eq_degree] at h
    change (G.neighborFinset x ∩ (univ\I)).card≤9
    exact h.trans ((cap x).trans (by decide))
  obtain ⟨d,h⟩ := extend_rows G univ I (subset_univ _) deleted col proper (fun _ => 4) bound
  simp only [sum_const,Nat.nsmul_eq_mul] at h
  exact ⟨d,by omega⟩

#print axioms cut
end Erdos23AdjacentNine.BipartiteCoreCut15
