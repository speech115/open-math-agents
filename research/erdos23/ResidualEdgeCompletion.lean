import Residual22Bound
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! Complete a residual one edge at a time. A missing pair is eligible exactly when
its endpoints have no common neighbor in the entire graph, including the root's
neighbors. Each step preserves the root neighborhood and increases the residual
edge count by one. A cut of the larger graph restricts to the original graph. -/
namespace Erdos23ResidualCompletion
open Finset SimpleGraph
open scoped Classical

noncomputable local instance (priority := 2000) {W : Type*} (K : SimpleGraph W) :
    DecidableRel K.Adj := fun _ _ => Classical.propDecidable _

variable {V : Type*} [Fintype V]
private noncomputable def edgeCount {W : Type*} [Fintype W] (K : SimpleGraph W) : ℕ :=
  K.edgeFinset.card

noncomputable def outside (G : SimpleGraph V) (v : V) : Finset V :=
  (G.neighborFinset v)ᶜ.erase v

noncomputable def residualEdges (G : SimpleGraph V) (v : V) : ℕ :=
  edgeCount (G.comap (Subtype.val : outside G v → V))

def HasCut (G : SimpleGraph V) : Prop := ∃ c : V → Bool, TriangleFreeNeighborhoodCut.loss G c ≤ 34

def SaturatedAt (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a ∈ outside G v, ∀ b ∈ outside G v, a ≠ b → ¬ G.Adj a b → ∃ w, G.Adj a w ∧ G.Adj b w

private theorem restrict_cut {G K : SimpleGraph V} (sub : G ≤ K) (good : HasCut K) : HasCut G := by
  obtain ⟨c,bound⟩ := good
  refine ⟨c,le_trans ?_ bound⟩
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases h : G.Adj x y ∧ c x = c y
  · simp [h,sub h.1]
  · simp [h]

omit [Fintype V] in
private theorem insert_triangle_free {G : SimpleGraph V} (tri : G.CliqueFree 3)
    {a b : V} (free : ¬ ∃ w, G.Adj a w ∧ G.Adj b w) : (G ⊔ edge a b).CliqueFree 3 := by
  intro t ht
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
  have old (p q r : V) (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨pq,pr,qr⟩)
  simp only [sup_adj,edge_adj] at xy xz yz
  grind [SimpleGraph.Adj.symm,SimpleGraph.loopless]

attribute [-instance] SimpleGraph.fintypeEdgeSetSup in
private theorem insert_residual {G : SimpleGraph V} {v a b : V}
    (ha : a ∈ outside G v) (hb : b ∈ outside G v) (distinct : a ≠ b) (missing : ¬ G.Adj a b) :
    (G ⊔ edge a b).degree v = G.degree v ∧
    residualEdges (G ⊔ edge a b) v = residualEdges G v + 1 := by
  classical
  have av : a ≠ v := (mem_erase.mp ha).1
  have bv : b ≠ v := (mem_erase.mp hb).1
  have neighbors : (G ⊔ edge a b).neighborFinset v = G.neighborFinset v := by
    ext x
    simp [edge_adj,av.symm,bv.symm]
  refine ⟨by simpa only [card_neighborFinset_eq_degree] using congrArg Finset.card neighbors,?_⟩
  let R := outside G v
  let x : R := ⟨a,ha⟩
  let y : R := ⟨b,hb⟩
  have H : (G ⊔ edge a b).comap (Subtype.val : R → V) =
      G.comap (Subtype.val : R → V) ⊔ edge x y := by
    ext i j
    simp only [comap_adj,sup_adj,edge_adj]
    simp only [← Subtype.val_inj, x,y]
    simp
  unfold residualEdges
  have eq : outside (G ⊔ edge a b) v = R := by simp only [outside,R,neighbors]
  rw [eq,H]
  exact card_edgeFinset_sup_edge _ (show ¬ (G.comap (Subtype.val : R → V)).Adj x y from missing)
    (show x ≠ y from fun e => distinct (congrArg Subtype.val e))

/-- At exactly 21 edges a single pair outside the closed neighborhood with no common
neighbor anywhere gives the 17-deletion bound. -/
theorem twenty_one_of_free_pair (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10)
    (count : residualEdges G v = 21) {a b : V} (ha : a ∈ outside G v) (hb : b ∈ outside G v)
    (distinct : a ≠ b) (missing : ¬ G.Adj a b) (free : ¬ ∃ w, G.Adj a w ∧ G.Adj b w) : HasCut G := by
  obtain ⟨dv,m⟩ := insert_residual ha hb distinct missing
  apply restrict_cut (K := G ⊔ edge a b) le_sup_left
  apply Erdos23Residual22Census.degree_ten_twenty_two _ (insert_triangle_free tri free) order v (dv.trans degree)
  exact m.trans (by omega)

/-- A counterexample with 18 to 21 residual edges extends to a counterexample in the
same range where every missing residual pair has a common neighbor in the host. -/
theorem saturated_counterexample (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (order : Fintype.card V = 22) (v : V) (degree : G.degree v = 10)
    (lo : 18 ≤ residualEdges G v) (hi : residualEdges G v ≤ 21) (bad : ¬ HasCut G) :
    ∃ K : SimpleGraph V, G ≤ K ∧ K.CliqueFree 3 ∧ K.degree v = 10 ∧
      residualEdges G v ≤ residualEdges K v ∧ residualEdges K v ≤ 21 ∧ SaturatedAt K v ∧ ¬ HasCut K := by
  classical
  generalize h : 21 - residualEdges G v = fuel
  induction fuel using Nat.strong_induction_on generalizing G with
  | h fuel ih =>
    by_cases saturated : SaturatedAt G v
    · exact ⟨G,le_rfl,tri,degree,le_rfl,hi,saturated,bad⟩
    simp only [SaturatedAt,not_forall] at saturated
    obtain ⟨a,ha,b,hb,distinct,missing,free⟩ := saturated
    have short : residualEdges G v < 21 := by
      by_contra! full
      exact bad (twenty_one_of_free_pair G tri order v degree (by omega) ha hb distinct missing free)
    let K := G ⊔ edge a b
    have sub : G ≤ K := le_sup_left
    obtain ⟨dv,m⟩ := insert_residual ha hb distinct missing
    change residualEdges K v = _ at m
    have step := ih (21 - residualEdges K v) (by omega) K (insert_triangle_free tri free)
      (dv.trans degree) (by omega) (by omega) (fun cut => bad (restrict_cut sub cut)) rfl
    obtain ⟨L,KL,rest,degL,leL,cap,sat,noCut⟩ := step
    exact ⟨L,sub.trans KL,rest,degL,by omega,cap,sat,noCut⟩


/-- The auxiliary graph has its new vertex at 'none'. Removing it recovers the
entire old graph, including nonedges. -/
private def adjoin (G : SimpleGraph V) (A : Finset V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => y ∈ A
    | some x, none => x ∈ A
    | some x, some y => G.Adj x y
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact h | exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by intro x; cases x with | none => exact id | some x => exact fun h => h.ne rfl⟩

/-- Attach a new vertex to a chosen number of vertices in one neighborhood.
They form an independent set, so every edge among old vertices is preserved. -/
theorem extend_to_edges (G : SimpleGraph V) (tri : G.CliqueFree 3) (target : ℕ)
    (hi : G.edgeFinset.card ≤ target) (room : ∃ w, target - G.edgeFinset.card ≤ G.degree w) :
    ∃ K : SimpleGraph (Option V), K.CliqueFree 3 ∧ K.edgeFinset.card = target ∧
      ∀ x y, K.Adj (some x) (some y) ↔ G.Adj x y := by
  classical
  obtain ⟨w,hw⟩ := room
  obtain ⟨A,sub,nA⟩ := exists_subset_card_eq
    (show target-G.edgeFinset.card ≤ (G.neighborFinset w).card by simpa using hw)
  have ind {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ G.Adj x y := fun h =>
    tri _ (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset w x).mp (sub hx),(G.mem_neighborFinset w y).mp (sub hy),h⟩)
  let K := adjoin G A
  have ht : K.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    cases a <;> cases b <;> cases c <;> simp_all only [K,adjoin]
    all_goals first
      | exact ind ab ac bc
      | exact ind ab bc ac
      | exact ind ac bc ab
      | exact tri _ (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  refine ⟨K,ht,?_,fun _ _ => Iff.rfl⟩
  have neighbors : K.neighborFinset none = A.map Function.Embedding.some := by
    ext x
    rw [K.mem_neighborFinset]
    cases x <;> simp [K,adjoin]
  have degree : K.degree none = A.card := by simpa using congrArg Finset.card neighbors
  let S : Set (Option V) := {none}ᶜ
  let embed (x : V) : S := ⟨some x,by simp [S]⟩
  have onto : Function.Surjective embed := by
    rintro ⟨_ | x,h⟩
    · exact (h rfl).elim
    · exact ⟨x,rfl⟩
  let e := Equiv.ofBijective embed ⟨fun _ _ h => Option.some.inj (congrArg Subtype.val h),onto⟩
  let iso : G ≃g K.induce S := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have m := iso.card_edgeFinset_eq.trans
    ((K.card_edgeFinset_induce_compl_singleton none).trans (K.card_edgeFinset_deleteIncidenceSet none))
  have enough := K.degree_le_card_edgeFinset (v := none)
  omega

/-- A triangle-free graph with ten vertices and at least sixteen edges has
a vertex of degree at least four, allowing up to four edges to be added. -/
theorem extend_ten (G : SimpleGraph V) (order : Fintype.card V = 10) (tri : G.CliqueFree 3)
    (target : ℕ) (lo : 16 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ target)
    (gap : target ≤ G.edgeFinset.card + 4) :
    ∃ K : SimpleGraph (Option V), K.CliqueFree 3 ∧ K.edgeFinset.card = target ∧
      ∀ x y, K.Adj (some x) (some y) ↔ G.Adj x y := by
  classical
  have large : ∃ w, 4 ≤ G.degree w := by
    by_contra! h
    have total := sum_le_sum (s := (univ : Finset V)) (fun x _ => Nat.le_of_lt_succ (h x))
    simp [G.sum_degrees_eq_twice_card_edges,order] at total
    omega
  obtain ⟨w,hw⟩ := large
  exact extend_to_edges G tri target hi ⟨w,by omega⟩

/-- Each of the two four-regular models uses the original labeling of the common table. -/
private theorem regular_index (j : Fin 2) :
    ∃ k : Fin 698, ∀ x y, Erdos23Regular22.regularAdj j x y =
      Erdos23Residual22Census.childAdj k x y := by
  fin_cases j
  · exact ⟨431,by decide +kernel⟩
  · exact ⟨563,by decide +kernel⟩

/-- Every ten-vertex triangle-free graph with 18 to 22 edges occurs as an
induced subgraph of one of the 698 checked eleven-vertex models. -/
theorem parent_embedding (G : SimpleGraph V) (order : Fintype.card V = 10)
    (tri : G.CliqueFree 3) (lo : 18 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 22) :
    ∃ (k : Fin 698) (f : V ↪ Fin 11), ∀ x y,
      Erdos23Residual22Census.childAdj k (f x) (f y) = true ↔ G.Adj x y := by
  classical
  obtain ⟨K,ht,m,old⟩ := extend_ten G order tri 22 (by omega) hi (by omega)
  have sz : Fintype.card (Option V) = 11 := by simp [order]
  have models : ∃ (k : Fin 698) (e : Fin 11 ≃ Option V), ∀ x y,
      Erdos23Residual22Census.childAdj k x y = true ↔ K.Adj (e x) (e y) := by
    by_cases small : ∃ x, K.degree x ≤ 3
    · exact Erdos23Residual22Census.classify_small_degree K sz ht m small
    · have lower (x) : 4 ≤ K.degree x := by
        have : ¬ K.degree x ≤ 3 := fun h => small ⟨x,h⟩
        omega
      have reg := Erdos23Regular22.regular_of_lower_bound K sz m lower
      obtain ⟨j,e,rel⟩ := Erdos23Regular22.regular_classification K sz ht m (fun x => (reg x).le)
      obtain ⟨k,h⟩ := regular_index j
      exact ⟨k,e,fun x y => (h x y) ▸ rel x y⟩
  obtain ⟨k,e,rel⟩ := models
  refine ⟨k,Function.Embedding.some.trans e.symm.toEmbedding,fun x y => ?_⟩
  simpa using (rel (e.symm (some x)) (e.symm (some y))).trans (by simpa using old x y)


/-- Deleting a minimum-degree vertex of any eleven-vertex triangle-free graph
with 21 edges produces an induced subgraph of a member of the 22-edge census.
Exactly one label of that member is absent from the embedding. -/
theorem twenty_one_delete_minimum (G : SimpleGraph V) (order : Fintype.card V = 11)
    (tri : G.CliqueFree 3) (count : G.edgeFinset.card = 21) :
    ∃ z : V, (∀ x, G.degree z ≤ G.degree x) ∧ G.degree z ≤ 3 ∧
      ∃ (k : Fin 698) (f : ↥(({z} : Set V)ᶜ : Set V) ↪ Fin 11) (hole : Fin 11),
        (∀ i, i ≠ hole ↔ ∃ x, f x = i) ∧
        ∀ x y, Erdos23Residual22Census.childAdj k (f x) (f y) = true ↔ G.Adj x.val y.val := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,least⟩ := G.exists_minimal_degree_vertex
  have small (x) : G.degree z ≤ G.degree x := least ▸ G.minDegree_le_degree x
  have avg := sum_le_sum (s := (univ : Finset V)) (fun x _ => small x)
  simp [G.sum_degrees_eq_twice_card_edges,order,count] at avg
  have dz : G.degree z ≤ 3 := by omega
  let S := ({z} : Set V)ᶜ
  let H := G.induce S
  have sz : Fintype.card S = 10 := by
    dsimp only [S]
    rw [Fintype.card_compl_set,order,Fintype.card_unique]
  have ht : H.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact tri _ (is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  have m : H.edgeFinset.card = G.edgeFinset.card - G.degree z :=
    (G.card_edgeFinset_induce_compl_singleton z).trans (G.card_edgeFinset_deleteIncidenceSet z)
  obtain ⟨k,f,model⟩ := parent_embedding H sz ht (by omega) (by omega)
  let used := (univ : Finset S).map f
  have sz' : used.card = 10 := by simp [used,sz]
  have one : (usedᶜ).card = 1 := by rw [card_compl,sz']; decide
  obtain ⟨hole,eq⟩ := card_eq_one.mp one
  refine ⟨z,small,dz,k,f,hole,fun i => ?_,model⟩
  have h := Finset.ext_iff.mp eq i
  simp only [mem_compl,mem_singleton] at h
  have h' : i ∈ used ↔ i ≠ hole := by simpa only [not_not] using not_congr h
  rw [← h']
  simp only [used,mem_map,mem_univ,true_and]
  rfl

#print axioms extend_to_edges
#print axioms extend_ten
#print axioms twenty_one_delete_minimum
#print axioms parent_embedding
#print axioms twenty_one_of_free_pair
#print axioms saturated_counterexample
end Erdos23ResidualCompletion
