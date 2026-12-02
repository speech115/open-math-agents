import StarCore86

/-! In the four-high branch, an isolated core vertex forces one missing
exclusive cross edge. A two-edge core on five vertices always has an isolate. -/
open Finset SimpleGraph
open scoped Classical

namespace Erdos23AdjacentNine.TwoEdge86
open private mask neighbor_independent FiveHighParts.induced_volume
  FiveHighParts.missing_cross from AdjacentNine
open private common_of_nonedge from FivePoint86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Maximality in a triangle-free graph forces equality when the neighbourhood
of a vertex outside a given neighbourhood is contained in it. -/
private theorem full_neighbourhood (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {z u : V} (outside : z∉G.neighborFinset u)
    (inside : G.neighborFinset z⊆G.neighborFinset u) :
    G.neighborFinset z=G.neighborFinset u := by
  apply Subset.antisymm inside
  intro x hx
  by_contra miss
  have ne : z≠x := fun eq => outside (eq ▸ hx)
  obtain ⟨w,zw,xw⟩ := common_of_nonedge G sat ne (fun edge => miss ((G.mem_neighborFinset _ _).mpr edge))
  exact neighbor_independent G sat.prop u x w hx (inside ((G.mem_neighborFinset _ _).mpr zw)) xw

/-- An isolated vertex in a core of at most three edges sees precisely the
five common neighbours and the endpoints of the single missing exclusive pair. -/
theorem isolated_neighbours (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    let F := S∩R
    let P := S \ R
    let Q := R \ S
    t≤3 → ∀ z∈K,(G.neighborFinset z∩K).card=0 →
      t=3 ∧ (∑ y∈Q,(G.neighborFinset y∩P).card)=15 ∧ G.degree z=7 ∧
      ∃ p∈P,∃ q∈Q,¬G.Adj p q ∧ G.neighborFinset z=F∪{p,q} := by
  classical
  intro A S R K t F P Q small z zk isolated
  let e := ∑ y∈Q,(G.neighborFinset y∩P).card
  have off := mem_compl.mp (mem_sdiff.mp zk).1
  have zS : z∉S := fun hz => off (mem_union_left R hz)
  have zR : z∉R := fun hz => off (mem_union_right S hz)
  have zlow : G.degree z≠9 := fun eq => (mem_sdiff.mp zk).2 (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have empty : G.neighborFinset z∩K=∅ := card_eq_zero.mp isolated
  have span : G.neighborFinset z⊆S∪R := by
    intro w hw
    by_contra outside
    have low : w∉A := by
      intro high
      have zw := (G.mem_neighborFinset _ _).mp hw
      have wz := (G.mem_neighborFinset _ _).mpr zw.symm
      rcases FivePoint86.two_types_at_pair G sat order mass cap four bad a b da db five w
        (mem_filter.mp high).2 with h|h
      · rw [h] at wz; exact zS wz
      · rw [h] at wz; exact zR wz
    have wk : w∈K := mem_sdiff.mpr ⟨mem_compl.mpr outside,low⟩
    exact notMem_empty w (empty ▸ mem_inter.mpr ⟨hw,wk⟩)
  have meets (u : V) (du : G.degree u=9) (T : Finset V) (outside : z∉G.neighborFinset u)
      (cover : G.neighborFinset z⊆G.neighborFinset u∪T) :
      (G.neighborFinset z∩T).Nonempty := by
    by_contra miss
    have sub : G.neighborFinset z⊆G.neighborFinset u := by
      intro x hx
      exact (mem_union.mp (cover hx)).elim id (fun ht => (miss ⟨x,mem_inter.mpr ⟨hx,ht⟩⟩).elim)
    have eq := congrArg Finset.card (full_neighbourhood G sat outside sub)
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at eq
    exact zlow (eq.trans du)
  have hitP := meets b db P zR (by
    intro x hx
    rcases mem_union.mp (span hx) with hs|hr
    · by_cases hr : x∈R
      · exact mem_union_left _ hr
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hs,hr⟩)
    · exact mem_union_left _ hr)
  have hitQ := meets a da Q zS (by
    intro x hx
    rcases mem_union.mp (span hx) with hs|hr
    · exact mem_union_left _ hs
    · by_cases hs : x∈S
      · exact mem_union_left _ hs
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hr,hs⟩))
  have p4 : P.card=4 := by
    have h := card_sdiff_add_card_inter S R
    change P.card+(S∩R).card=S.card at h
    rw [show (S∩R).card=5 from five,show S.card=9 from (G.card_neighborFinset_eq_degree _).trans da] at h
    omega
  have q4 : Q.card=4 := by
    have h := card_sdiff_add_card_inter R S
    rw [inter_comm R S] at h
    change Q.card+(S∩R).card=R.card at h
    rw [show (S∩R).card=5 from five,show R.card=9 from (G.card_neighborFinset_eq_degree _).trans db] at h
    omega
  let B : FiveHighParts V := ⟨S,R,∅,∅⟩
  have rect := (FiveHighParts.missing_cross G B sat.prop z).1
  let m := (G.neighborFinset z∩P).card
  let n := (G.neighborFinset z∩Q).card
  change e+m*n≤P.card*Q.card at rect
  rw [p4,q4] at rect
  have pm : 1≤m := card_pos.mpr hitP
  have qn : 1≤n := card_pos.mpr hitQ
  have lm : m≤m*n := by simpa using Nat.mul_le_mul_left m qn
  have ln : n≤m*n := by simpa using Nat.mul_le_mul_right n pm
  have budget := (FourEdgeCore86.sparse_core_budget G sat order mass cap four bad a b da db five).1
  change 2+(16-e)≤t at budget
  have m1 : (G.neighborFinset z∩P).card=1 := by change m=1; omega
  have n1 : (G.neighborFinset z∩Q).card=1 := by change n=1; omega
  obtain ⟨p,soleP⟩ := card_eq_one.mp m1
  obtain ⟨q,soleQ⟩ := card_eq_one.mp n1
  have ph : p∈G.neighborFinset z∩P := soleP.symm ▸ mem_singleton_self p
  have qh : q∈G.neighborFinset z∩Q := soleQ.symm ▸ mem_singleton_self q
  have pp := (mem_inter.mp ph).2
  have qq := (mem_inter.mp qh).2
  have getF := (FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five).2.2.2.2
  have fsub : F⊆G.neighborFinset z := by
    intro f hf
    by_contra no
    have noEdge : ¬G.Adj f z := fun edge => no ((G.mem_neighborFinset _ _).mpr edge.symm)
    obtain ⟨w,wk,_,zw⟩ := getF f hf z zk noEdge
    exact notMem_empty w (empty ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zw,wk⟩)
  have nb : G.neighborFinset z=F∪{p,q} := by
    apply Subset.antisymm
    · intro x hx
      by_cases both : x∈F
      · exact mem_union_left _ both
      apply mem_union_right
      have split : x∈P ∨ x∈Q := by
        have h := span hx
        simp only [F,mem_inter] at both
        simp only [mem_union] at h
        simp only [P,Q,mem_sdiff]; tauto
      rcases split with hp|hq
      · have h : x∈G.neighborFinset z∩P := mem_inter.mpr ⟨hx,hp⟩
        rw [soleP,mem_singleton] at h
        exact mem_insert.mpr (Or.inl h)
      · have h : x∈G.neighborFinset z∩Q := mem_inter.mpr ⟨hx,hq⟩
        rw [soleQ,mem_singleton] at h
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr h))
    · exact union_subset fsub (insert_subset (mem_inter.mp ph).1 (singleton_subset_iff.mpr (mem_inter.mp qh).1))
  have pq : p≠q := fun eq => (mem_sdiff.mp pp).2 (eq ▸ (mem_sdiff.mp qq).1)
  have dis : Disjoint F ({p,q} : Finset V) := by
    apply Finset.disjoint_left.mpr
    intro x xf pair
    rcases mem_insert.mp pair with rfl|h
    · exact (mem_sdiff.mp pp).2 (mem_inter.mp xf).2
    · rw [mem_singleton] at h; subst x
      exact (mem_sdiff.mp qq).2 (mem_inter.mp xf).1
  have degree := G.card_neighborFinset_eq_degree z
  rw [nb,card_union_of_disjoint dis,card_pair pq,show F.card=5 from five] at degree
  exact ⟨by omega,by change e=15; omega,by omega,p,pp,q,qq,
    neighbor_independent G sat.prop z p q (mem_inter.mp ph).1 (mem_inter.mp qh).1,nb⟩

#print axioms isolated_neighbours

/-- Every obstruction in this branch has exactly three core edges. -/
theorem three_edges (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    t=3 := by
  classical
  intro A S R K t
  rcases StarCore86.remaining_edges G sat order mass cap four bad a b da db five with two|three
  · change t=2 at two
    have fiveK := (FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five).1
    change K.card=5 at fiveK
    have vol := FiveHighParts.induced_volume G K
    change (∑ z∈K,(G.neighborFinset z∩K).card)=2*t at vol
    by_contra ne
    have positive (z) (zk : z∈K) : 1≤(G.neighborFinset z∩K).card := by
      by_contra! zero
      exact ne (isolated_neighbours G sat order mass cap four bad a b da db five
        (show t≤3 by omega) z zk (show (G.neighborFinset z∩K).card=0 by omega)).1
    have h := sum_le_sum positive
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one,fiveK] at h
    omega
  · exact three

#print axioms three_edges

/-- A two-edge core always admits the target cut. -/
theorem two_edge_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    t=2 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A S R K t two
  by_contra bad
  have three := three_edges G sat order mass cap four bad a b da db five
  change t=3 at three
  omega

#print axioms two_edge_cut

end Erdos23AdjacentNine.TwoEdge86
