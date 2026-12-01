import AdjacentNine

open Finset SimpleGraph Erdos23AdjacentNine
open scoped Classical

namespace Erdos23SparseOverlap
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem independent_neighbors (ht : G.CliqueFree 3) (a x y : V)
    (hx : x ∈ G.neighborFinset a) (hy : y ∈ G.neighborFinset a) : ¬ G.Adj x y :=
  fun xy => ht _ (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨(G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp hy,xy⟩)

omit [Fintype V] in
private theorem witness_of_nonedge (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {x y : V} (ne : x ≠ y) (non : ¬ G.Adj x y) : ∃ w, G.Adj x w ∧ G.Adj y w := by
  classical
  obtain ⟨s,ix,iy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat ne non
  have one : s.card=1 := by have v := cx.2; rw [card_insert_of_notMem ix] at v; omega
  obtain ⟨w,rfl⟩ := card_eq_one.mp one
  exact ⟨w,cx.1 (by simp) (by simp) (by simpa using ix),
    cy.1 (by simp) (by simp) (by simpa using iy)⟩

private theorem obstruction_independent_bound (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x ≤ 8)
    (bad : ¬ ∃ f : V → Bool, lossOn G univ f ≤ 34)
    (I : Finset V) (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : I.card ≤ 8 := by
  classical
  let δ (x : V) := 8-G.degree x
  have balance (S : Finset V) : (∑ x ∈ S, δ x)+(∑ x ∈ S, G.degree x)=S.card*8 := by
    have h := sum_congr (s₁ := S) rfl (fun x _ => show δ x + G.degree x=8 from Nat.sub_add_cancel (cap x))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using h
  have tot := balance univ
  rw [G.sum_degrees_eq_twice_card_edges,mass,card_univ,order] at tot
  have cut := independent_identity G I ind
  rw [mass] at cut
  have no : 34 < lossOn G univ (fun x => decide (x ∈ I)) := by
    by_contra! h; exact bad ⟨_,h⟩
  have all := balance I
  have lo := sum_le_sum_of_subset (f := δ) (subset_univ I)
  omega

/-- For two nonadjacent degree-seven vertices a,b put P=N(a) minus N(b)
and Q=N(b) minus N(a). Every vertex of either exclusive set has a neighbor
in the other set. If a seventeen-edge cut fails, the sum of the two
cross-degrees on each P-Q edge, plus the common-neighbor count, is at
least eight and cannot be nine. -/
theorem exclusive_profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87)
    (a b : V) (ab : a ≠ b) (non : ¬ G.Adj a b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (bad : ¬ ∃ f : V → Bool, lossOn G univ f ≤ 34) :
    let C := G.neighborFinset a ∩ G.neighborFinset b
    let P := G.neighborFinset a \ G.neighborFinset b
    let Q := G.neighborFinset b \ G.neighborFinset a
    (∀ p ∈ P, ∃ q ∈ Q, G.Adj p q) ∧ (∀ q ∈ Q, ∃ p ∈ P, G.Adj p q) ∧
    ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q →
      let n := (G.neighborFinset p ∩ Q).card + (G.neighborFinset q ∩ P).card + C.card
      8 ≤ n ∧ n ≠ 9 := by
  classical
  let N (x : V) := G.neighborFinset x
  let P := N a \ N b
  let Q := N b \ N a
  let C := N a ∩ N b
  let U := N a ∪ N b
  let Z := (insert a (insert b U))ᶜ
  have flip {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  have cross (v w : V) (nw : ¬ G.Adj v w) (x) (hx : x ∈ N v \ N w) :
      ∃ y ∈ N w \ N v, G.Adj x y := by
    obtain ⟨xv,xw⟩ := mem_sdiff.mp hx
    have ne : x ≠ w := fun e => nw (e ▸ (G.mem_neighborFinset _ _).mp xv)
    obtain ⟨y,xy,wy⟩ := witness_of_nonedge G sat ne (fun e => xw ((G.mem_neighborFinset _ _).mpr e.symm))
    exact ⟨y,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr wy,fun yv =>
      independent_neighbors G sat.prop v x y xv yv xy⟩,xy⟩
  refine ⟨cross a b non,fun q hq => ?_,?_⟩
  · obtain ⟨p,hp,qp⟩ := cross b a (fun e => non e.symm) q hq
    exact ⟨p,hp,qp.symm⟩
  intro p hp q hq pq
  change p ∈ P at hp
  change q ∈ Q at hq
  have au : a ∉ U := by simp [U,N,non,G.adj_comm b a]
  have bu : b ∉ U := by simp [U,N,non]
  have cardU := card_union_add_card_inter (N a) (N b)
  change U.card+C.card=(N a).card+(N b).card at cardU
  have sa : (N a).card=7 := (G.card_neighborFinset_eq_degree _).trans da
  have sb : (N b).card=7 := (G.card_neighborFinset_eq_degree _).trans db
  have zsize : Z.card=6+C.card := by
    have f : a ∉ insert b U := by simp [ab,au]
    simp only [Z,card_compl,card_insert_of_notMem f,card_insert_of_notMem bu,order]; omega
  have zm (x) : x ∈ Z ↔ x ≠ a ∧ x ≠ b ∧ x ∉ N a ∧ x ∉ N b := by
    simp [Z,U]
  have cap (x) : G.degree x ≤ 8 := by
    by_cases xa : x=a
    · rw [xa,da]; decide
    by_cases e : x=b
    · rw [e,db]; decide
    exact (others x xa e).le
  have alpha := obstruction_independent_bound G order mass cap bad
  have row (v w x : V) (vw : ¬ G.Adj v w) (hx : x ∈ N v \ N w)
      (ziff : ∀ y, y ∈ Z ↔ y ≠ v ∧ y ≠ w ∧ y ∉ N v ∧ y ∉ N w)
      (high : G.degree x=8) :
      (N x ∩ Z).card + (N x ∩ (N w \ N v)).card = 7 := by
    have xv := (mem_sdiff.mp hx).1
    have xw := (mem_sdiff.mp hx).2
    have eq : N x \ Z = insert v (N x ∩ (N w \ N v)) := by
      ext y
      constructor
      · intro h
        obtain ⟨yx,nz⟩ := mem_sdiff.mp h
        by_cases e : y=v
        · exact mem_insert.mpr (Or.inl e)
        have notw : y ≠ w := fun e => xw (flip.mp (e ▸ yx))
        have notv : y ∉ N v := fun yv => independent_neighbors G sat.prop v x y xv yv ((G.mem_neighborFinset _ _).mp yx)
        have yw : y ∈ N w := by
          by_contra no; exact nz ((ziff y).mpr ⟨e,notw,notv,no⟩)
        exact mem_insert_of_mem (mem_inter.mpr ⟨yx,mem_sdiff.mpr ⟨yw,notv⟩⟩)
      · intro h
        rcases mem_insert.mp h with e|m
        · subst y; exact mem_sdiff.mpr ⟨flip.mp xv,fun z => ((ziff v).mp z).1 rfl⟩
        · obtain ⟨yx,yq⟩ := mem_inter.mp m
          exact mem_sdiff.mpr ⟨yx,fun z => ((ziff y).mp z).2.2.2 (mem_sdiff.mp yq).1⟩
    have vf : v ∉ N x ∩ (N w \ N v) := fun m => vw (((G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_inter.mp m).2).1).symm)
    have add := card_sdiff_add_card_inter (N x) Z
    rw [eq,card_insert_of_notMem vf] at add
    have dx : (N x).card=8 := (G.card_neighborFinset_eq_degree _).trans high
    omega
  have highP := others p ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hp).1).ne.symm
    (fun e => non (e ▸ (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hp).1))
  have highQ := others q (fun e => non (e ▸ ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hq).1).symm))
    ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hq).1).ne.symm
  have rp := row a b p non hp zm highP
  have rq := row b a q (fun e => non e.symm) hq (fun y => by rw [zm]; tauto) highQ
  let D := N p ∪ N q
  let R := Z \ D
  have sep : Disjoint (N p) (N q) := Finset.disjoint_left.mpr fun x xp xq =>
    independent_neighbors G sat.prop p q x ((G.mem_neighborFinset _ _).mpr pq) xp ((G.mem_neighborFinset _ _).mp xq)
  have split := card_sdiff_add_card_inter Z D
  have decomp : Z ∩ D=(N p ∩ Z) ∪ (N q ∩ Z) := by ext x; simp only [D,mem_union,mem_inter]; tauto
  rw [decomp,card_union_of_disjoint (sep.mono inter_subset_left inter_subset_left)] at split
  change R.card + ((N p ∩ Z).card + (N q ∩ Z).card) = Z.card at split
  have residual : R.card + 8 = (N p ∩ Q).card + (N q ∩ P).card + C.card := by
    change (N p ∩ Z).card+(N p ∩ Q).card=7 at rp
    change (N q ∩ Z).card+(N q ∩ P).card=7 at rq
    omega
  have noOne : R.card ≠ 1 := by
    intro one
    obtain ⟨r,single⟩ := card_eq_one.mp one
    have rr : r ∈ R := single ▸ mem_singleton_self _
    obtain ⟨rz,rd⟩ := mem_sdiff.mp rr
    obtain ⟨ra,rb,rna,rnb⟩ := (zm r).mp rz
    have dr := others r ra rb
    have clean (j) (jr : j ∈ N r) : G.degree j=8 :=
      others j (fun e => rna (flip.mp (e ▸ jr))) (fun e => rnb (flip.mp (e ▸ jr)))
    have twin := local_twin_class G sat.prop (by decide : 0<8) cap alpha r dr clean
    rw [order] at twin
    have sub : univ.filter (fun x => N x=N r) ⊆ R := by
      intro x hx
      have e := (mem_filter.mp hx).2
      have size := (G.card_neighborFinset_eq_degree x).symm.trans ((congrArg Finset.card e).trans (G.card_neighborFinset_eq_degree r))
      rw [dr] at size
      have equiv (y) : x ∈ N y ↔ r ∈ N y := by rw [flip (x := x),flip (x := r),e]
      have ax : x ≠ a := fun h => by rw [h,da] at size; contradiction
      have bx : x ≠ b := fun h => by rw [h,db] at size; contradiction
      exact mem_sdiff.mpr ⟨(zm x).mpr ⟨ax,bx,fun m => rna ((equiv a).mp m),fun m => rnb ((equiv b).mp m)⟩,
        fun m => rd ((mem_union.mp m).elim (fun mp => mem_union_left _ ((equiv p).mp mp))
          (fun mq => mem_union_right _ ((equiv q).mp mq)))⟩
    have le := card_le_card sub
    change 3*8 ≤ 22+(univ.filter (fun x => N x=N r)).card at twin
    omega
  change 8 ≤ (N p ∩ Q).card+(N q ∩ P).card+C.card ∧ (N p ∩ Q).card+(N q ∩ P).card+C.card ≠ 9
  omega

private def row {n : ℕ} (m : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (univ.filter (fun j => m i j = true)).card
private def col {n : ℕ} (m : Fin n → Fin n → Bool) (j : Fin n) : ℕ :=
  (univ.filter (fun i => m i j = true)).card
private abbrev Fits {n : ℕ} (c : ℕ) (m : Fin n → Fin n → Bool) :=
  (∀ i, 0 < row m i) ∧ (∀ j, 0 < col m j) ∧
  ∀ i j, m i j = true → 8 ≤ row m i + col m j + c ∧ row m i + col m j + c ≠ 9
set_option maxHeartbeats 1000000 in
private theorem two : ¬ ∃ m : Fin 2 → Fin 2 → Bool, Fits 5 m := by decide +kernel
private abbrev ThreeShape (m : Fin 3 → Fin 3 → Bool) :=
  (∃ k : Fin 3 → Fin 3, Function.Injective k ∧ ∀ i j, m i j=true ↔ j ≠ k i) ∨ (∀ i j, m i j=true) ∨
  ∃ i j, ∀ x y, m x y=true ↔ x=i ∨ y=j
set_option maxHeartbeats 2000000 in
private theorem three : ∀ m : Fin 3 → Fin 3 → Bool, Fits 4 m → ThreeShape m := by decide +kernel

private theorem count_row {n : ℕ} (Q : Finset V) (r : Fin n ≃ Q) (x : V)
    (f : Fin n → Bool) (spec : ∀ j, f j=true ↔ G.Adj x (r j)) :
    (univ.filter (fun j => f j=true)).card = (G.neighborFinset x ∩ Q).card := by
  classical
  apply card_bij (fun j _ => (r j : V))
  · intro j hj
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((spec j).mp (mem_filter.mp hj).2),(r j).property⟩
  · intro i _ j _ h; exact r.injective (Subtype.ext h)
  · intro y hy
    let v : Q := ⟨y,(mem_inter.mp hy).2⟩
    refine ⟨r.symm v,mem_filter.mpr ⟨mem_univ _,(spec _).mpr ?_⟩,?_⟩
    · rw [r.apply_symm_apply]; exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    · simp [v]

private theorem matrix_profile (P Q : Finset V) {n c : ℕ} (ps : P.card=n) (qs : Q.card=n)
    (lp : ∀ p ∈ P, ∃ q ∈ Q, G.Adj p q) (rq : ∀ q ∈ Q, ∃ p ∈ P, G.Adj p q)
    (rule : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q →
      let k := (G.neighborFinset p ∩ Q).card + (G.neighborFinset q ∩ P).card + c
      8 ≤ k ∧ k ≠ 9) :
    ∃ (l : Fin n ≃ P) (r : Fin n ≃ Q) (m : Fin n → Fin n → Bool),
      (∀ i j, m i j=true ↔ G.Adj (l i) (r j)) ∧ Fits c m := by
  classical
  let l := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans ps)).symm
  let r := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans qs)).symm
  let m (i j : Fin n) := decide (G.Adj (l i) (r j))
  have spec (i j) : m i j=true ↔ G.Adj (l i) (r j) := by simp [m]
  have rr (i) : row m i=(G.neighborFinset (l i) ∩ Q).card := count_row G Q r _ _ (spec i)
  have cc (j) : col m j=(G.neighborFinset (r j) ∩ P).card := count_row G P l _ _
    (fun i => (spec i j).trans (G.adj_comm _ _))
  refine ⟨l,r,m,spec,?_,?_,?_⟩
  · intro i
    obtain ⟨q,hq,e⟩ := lp _ (l i).property
    rw [rr]; exact card_pos.mpr ⟨q,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hq⟩⟩
  · intro j
    obtain ⟨p,hp,e⟩ := rq _ (r j).property
    rw [cc]; exact card_pos.mpr ⟨p,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,hp⟩⟩
  · intro i j e
    rw [rr,cc]
    exact rule _ (l i).property _ (r j).property ((spec i j).mp e)

private theorem profile_of_count (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87)
    (a b : V) (ab : a ≠ b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    {c n : ℕ} (count : (G.neighborFinset a ∩ G.neighborFinset b).card=c)
    (pos : 0<c) (total : c+n=7) (bad : ¬ ∃ f : V → Bool, lossOn G univ f ≤ 34) :
    let P := G.neighborFinset a \ G.neighborFinset b
    let Q := G.neighborFinset b \ G.neighborFinset a
    ∃ (l : Fin n ≃ P) (r : Fin n ≃ Q) (m : Fin n → Fin n → Bool),
      (∀ i j, m i j=true ↔ G.Adj (l i) (r j)) ∧ Fits c m := by
  classical
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  have sa : A.card=7 := (G.card_neighborFinset_eq_degree _).trans da
  have sb : B.card=7 := (G.card_neighborFinset_eq_degree _).trans db
  change (A ∩ B).card=c at count
  obtain ⟨x,hx⟩ := card_pos.mp (pos.trans_eq count.symm)
  have non := independent_neighbors G sat.prop x a b
    ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1).symm)
    ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).2).symm)
  obtain ⟨lp,rq,rule⟩ := exclusive_profile G sat order mass a b ab non da db others bad
  have psize := card_sdiff_add_card_inter A B
  have qsize := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at qsize
  exact matrix_profile G (A \ B) (B \ A) (by omega) (by omega) lp rq
    (fun p hp q hq adj => by
      have h := rule p hp q hq adj
      change 8 ≤ _ + (A ∩ B).card ∧ _ + (A ∩ B).card ≠ 9 at h
      simpa only [count] using h)

/-- Five common neighbors of the two degree-seven vertices force a
seventeen-edge cut, regardless of how many distinct neighborhoods occur. -/
theorem five_common_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87)
    (a b : V) (ab : a ≠ b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=5) :
    ∃ f : V → Bool, lossOn G univ f ≤ 34 := by
  classical
  by_contra bad
  obtain ⟨_,_,m,_,h⟩ := profile_of_count G sat order mass a b ab da db others count
    (by decide) (show 5+2=7 by decide) bad
  exact two ⟨m,h⟩

/-- For four common neighbors the three-by-three exclusive bipartite graph
in a counterexample is a six-cycle, a complete bipartite graph, or all
edges through one distinguished vertex on each side. -/
theorem four_common_templates (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87)
    (a b : V) (ab : a ≠ b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=4) :
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
    let P := G.neighborFinset a \ G.neighborFinset b
    let Q := G.neighborFinset b \ G.neighborFinset a
    ∃ (l : Fin 3 ≃ P) (r : Fin 3 ≃ Q),
      (∃ k : Fin 3 → Fin 3, Function.Bijective k ∧ ∀ i j, G.Adj (l i) (r j) ↔ j ≠ k i) ∨
      (∀ i j, G.Adj (l i) (r j)) ∨
      ∃ i j, ∀ x y, G.Adj (l x) (r y) ↔ x=i ∨ y=j := by
  classical
  by_cases cut : ∃ f : V → Bool, lossOn G univ f ≤ 34
  · exact Or.inl cut
  right
  obtain ⟨l,r,m,spec,h⟩ := profile_of_count G sat order mass a b ab da db others count
    (by decide) (show 4+3=7 by decide) cut
  refine ⟨l,r,?_⟩
  rcases three m h with ⟨k,inj,pattern⟩|complete|⟨i,j,pattern⟩
  · exact Or.inl ⟨k,⟨inj,Finite.injective_iff_surjective.mp inj⟩,fun i j => (spec i j).symm.trans (pattern i j)⟩
  · exact Or.inr (Or.inl (fun i j => (spec i j).mp (complete i j)))
  · exact Or.inr (Or.inr ⟨i,j,fun x y => (spec x y).symm.trans (pattern x y)⟩)

/-- In H3 at 87 edges and maximum degree eight, a counterexample must
have two degree-seven vertices with at most four common neighbors. -/
theorem cap_eight_four_common (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x ≤ 8)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      ∃ a b : V, a ≠ b ∧ G.degree a=7 ∧ G.degree b=7 ∧
        (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 4 ∧
        ∀ x, x ≠ a → x ≠ b → G.degree x=8 := by
  classical
  obtain h|⟨a,b,ab,da,db,le,others⟩ := cap_eight_five_common_at_87 G sat order mass cap types
  · exact Or.inl h
  by_cases five : (G.neighborFinset a ∩ G.neighborFinset b).card=5
  · exact Or.inl (five_common_cut G sat order mass a b ab da db others five)
  · exact Or.inr ⟨a,b,ab,da,db,by omega,others⟩

#print axioms exclusive_profile
#print axioms five_common_cut
#print axioms four_common_templates
#print axioms cap_eight_four_common
end Erdos23SparseOverlap
