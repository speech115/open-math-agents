import CloneCut15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SubdividedSeven15
open DenseSmall15 (Proper)
open private arc arc_sum rect rect_symm holes count_holes erase_vertex_edges induced_rect
  induced_tri lift_parts rect_partition rect_independent from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Two disjoint parts of size three, with one cross edge subdivided once. -/
def Shape : Prop := ∃ (v a b : V) (A B : Finset V),
  A.card=3 ∧ B.card=3 ∧ Disjoint A B ∧ A∪B=univ.erase v ∧ a∈A ∧ b∈B ∧
  G.neighborFinset v={a,b} ∧
  (∀ x∈A,∀ y∈A,¬ G.Adj x y) ∧ (∀ x∈B,∀ y∈B,¬ G.Adj x y) ∧
  (∀ x∈A,∀ y∈B,G.Adj x y ↔ (x,y)≠(a,b))

theorem subcubic_shape (tri : G.CliqueFree 3) (order : Fintype.card V=7)
    (size : G.edgeFinset.card=10) (cap : ∀ x,G.degree x≤3) : Shape G := by
  classical
  have small : ∃ v,G.degree v≤2 := by
    by_contra! allv
    have h := sum_le_sum (s:=univ) (fun x _ => show 3≤G.degree x by have := allv x; omega)
    rw [sum_const,card_univ,Nat.nsmul_eq_mul,order,G.sum_degrees_eq_twice_card_edges,size] at h
    omega
  obtain ⟨v,sv⟩ := small
  let R := (univ : Finset V).erase v
  have rc : R.card=6 := by simp [R,order]
  have decomp := sum_erase_add (univ : Finset V) (fun x => G.degree x) (mem_univ v)
  change (∑ x∈R,G.degree x)+G.degree v=_ at decomp
  rw [G.sum_degrees_eq_twice_card_edges,size] at decomp
  have top := sum_le_sum (s:=R) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,rc] at top
  have dv : G.degree v=2 := by omega
  let H := G.comap (Subtype.val : R → V)
  have del := erase_vertex_edges G v
  change rect G R R+2*G.degree v=2*G.edgeFinset.card at del
  rw [dv,size] at del
  have ind := induced_rect G R
  change rect G R R=2*H.edgeFinset.card at ind
  have enough : 8≤H.edgeFinset.card := by omega
  obtain ⟨c,ok⟩ := DenseSmall15.six_bipartite H (induced_tri G tri R) ((Fintype.card_coe _).trans rc) enough
  obtain ⟨A,B,parts,dis,ia,ib⟩ := lift_parts G R c ok
  have edgeCount := rect_partition G A B dis (rect_independent G A ia) (rect_independent G B ib)
  rw [parts] at edgeCount
  have e : rect G A B=8 := by omega
  have sizes := card_union_of_disjoint dis
  rw [parts,rc] at sizes
  have limit (X Y : Finset V) : rect G X Y≤X.card*3 := by
    calc
      _ ≤ ∑ x∈X,G.degree x := by
        apply sum_le_sum; intro x _
        rw [←arc_sum]
        exact sum_le_sum_of_subset (subset_univ Y)
      _ ≤ ∑ _∈X,3 := sum_le_sum fun x _ => cap x
      _ = _ := by simp
  have ac := limit A B
  have bc := limit B A
  rw [rect_symm G B A] at bc
  have a3 : A.card=3 := by omega
  have b3 : B.card=3 := by omega
  have holesCount := count_holes G A B
  rw [e,a3,b3] at holesCount
  obtain ⟨⟨a,b⟩,one⟩ := card_eq_one.mp (show (holes G A B).card=1 by omega)
  have hm : (a,b)∈holes G A B := one ▸ mem_singleton_self _
  have ab := mem_product.mp (mem_filter.mp hm).1
  have missing (x) (hx : x∈A) (y) (hy : y∈B) : G.Adj x y ↔ (x,y)≠(a,b) := by
    refine ⟨fun h eq => (mem_filter.mp hm).2 (eq ▸ h),?_⟩
    intro ne; by_contra off
    exact ne (mem_singleton.mp (one ▸ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,off⟩ : (x,y)∈holes G A B)))
  have outside (x) (hx : x∈A ∨ x∈B) : x≠v :=
    (mem_erase.mp (parts ▸ mem_union.mpr hx : x∈R)).1
  have nv (T : Finset V) (t3 : T.card=3) (vt : v∉T) (x : V) (allT : ∀ y∈T,G.Adj x y) : ¬G.Adj v x := by
    have sub : T⊆G.neighborFinset x := fun y hy => (G.mem_neighborFinset _ _).mpr (allT y hy)
    have eq := eq_of_subset_of_card_le sub (by rw [G.card_neighborFinset_eq_degree,t3]; exact cap x)
    exact fun vx => vt (eq.symm ▸ (G.mem_neighborFinset _ _).mpr vx.symm)
  have nb : G.neighborFinset v⊆{a,b} := by
    intro x xm
    have vx := (G.mem_neighborFinset _ _).mp xm
    by_contra out
    have neA : x≠a := fun e => out (mem_insert.mpr (.inl e))
    have neB : x≠b := fun e => out (mem_insert.mpr (.inr (mem_singleton.mpr e)))
    have xr : x∈R := mem_erase.mpr ⟨vx.ne.symm,mem_univ _⟩
    rcases mem_union.mp (parts.symm ▸ xr : x∈A∪B) with xa|xb
    · exact nv B b3 (fun h => outside v (.inr h) rfl) x
        (fun y hy => (missing x xa y hy).mpr (fun e => neA (congrArg Prod.fst e))) vx
    · exact nv A a3 (fun h => outside v (.inl h) rfl) x
        (fun y hy => ((missing y hy x xb).mpr (fun e => neB (congrArg Prod.snd e))).symm) vx
  have abne : a≠b := fun h => disjoint_left.mp dis ab.1 (h ▸ ab.2)
  have nbEq := eq_of_subset_of_card_le nb (by rw [G.card_neighborFinset_eq_degree,dv,card_pair abne])
  exact ⟨v,a,b,A,B,a3,b3,dis,parts,ab.1,ab.2,nbEq,ia,ib,missing⟩

#print axioms subcubic_shape
end Erdos23AdjacentNine.SubdividedSeven15
