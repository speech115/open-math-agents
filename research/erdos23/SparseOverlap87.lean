import AdjacentNine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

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

private theorem exclusive_outside (ht : G.CliqueFree 3) (Z : Finset V) (v w x : V) (hx : x ∈ G.neighborFinset v \ G.neighborFinset w)
      (ziff : ∀ y, y ∈ Z ↔ y ≠ v ∧ y ≠ w ∧ y ∉ G.neighborFinset v ∧ y ∉ G.neighborFinset w)
      : G.neighborFinset x \ Z = insert v (G.neighborFinset x ∩ (G.neighborFinset w \ G.neighborFinset v)) := by
    classical
    have flip {s t : V} : s ∈ G.neighborFinset t ↔ t ∈ G.neighborFinset s := by simp [G.adj_comm]
    have xv := (mem_sdiff.mp hx).1
    have xw := (mem_sdiff.mp hx).2
    ext y
    constructor
    · intro h
      obtain ⟨yx,nz⟩ := mem_sdiff.mp h
      by_cases e : y=v
      · exact mem_insert.mpr (Or.inl e)
      have notw : y ≠ w := fun e => xw (flip.mp (e ▸ yx))
      have notv : y ∉ G.neighborFinset v := fun yv => independent_neighbors G ht v x y xv yv ((G.mem_neighborFinset _ _).mp yx)
      have yw : y ∈ G.neighborFinset w := by
        by_contra no; exact nz ((ziff y).mpr ⟨e,notw,notv,no⟩)
      exact mem_insert_of_mem (mem_inter.mpr ⟨yx,mem_sdiff.mpr ⟨yw,notv⟩⟩)
    · intro h
      rcases mem_insert.mp h with e|m
      · subst y; exact mem_sdiff.mpr ⟨flip.mp xv,fun z => ((ziff v).mp z).1 rfl⟩
      · obtain ⟨yx,yq⟩ := mem_inter.mp m
        exact mem_sdiff.mpr ⟨yx,fun z => ((ziff y).mp z).2.2.2 (mem_sdiff.mp yq).1⟩

private theorem exclusive_row (ht : G.CliqueFree 3) (Z : Finset V) (v w x : V) (vw : ¬ G.Adj v w) (hx : x ∈ G.neighborFinset v \ G.neighborFinset w)
      (ziff : ∀ y, y ∈ Z ↔ y ≠ v ∧ y ≠ w ∧ y ∉ G.neighborFinset v ∧ y ∉ G.neighborFinset w)
      (high : G.degree x=8) :
      (G.neighborFinset x ∩ Z).card + (G.neighborFinset x ∩ (G.neighborFinset w \ G.neighborFinset v)).card = 7 := by
    classical
    have eq := exclusive_outside G ht Z v w x hx ziff
    have vf : v ∉ G.neighborFinset x ∩ (G.neighborFinset w \ G.neighborFinset v) := fun m => vw (((G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_inter.mp m).2).1).symm)
    have add := card_sdiff_add_card_inter (G.neighborFinset x) Z
    rw [eq,card_insert_of_notMem vf] at add
    have dx : (G.neighborFinset x).card=8 := (G.card_neighborFinset_eq_degree _).trans high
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
  have highP := others p ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hp).1).ne.symm
    (fun e => non (e ▸ (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hp).1))
  have highQ := others q (fun e => non (e ▸ ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hq).1).symm))
    ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hq).1).ne.symm
  have rp := exclusive_row G sat.prop Z a b p non hp zm highP
  have rq := exclusive_row G sat.prop Z b a q (fun e => non e.symm) hq (fun y => by rw [zm]; tauto) highQ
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

/-- The ten vertices away from the two deficient vertices and both their
neighborhoods. Each exclusive vertex has seven neighbors in total across
this set and the opposite exclusive triple. -/
private theorem sparse_geometry (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (a b : V) (ab : a ≠ b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    {k : ℕ} (positive : 0 < k) (count : (G.neighborFinset a ∩ G.neighborFinset b).card=k) :
    let N := G.neighborFinset
    let P := N a \ N b
    let Q := N b \ N a
    let Z := (insert a (insert b (N a ∪ N b)))ᶜ
    ¬ G.Adj a b ∧ Z.card=6+k ∧
      (∀ p ∈ P, (N p ∩ Z).card+(N p ∩ Q).card=7) ∧
      (∀ q ∈ Q, (N q ∩ Z).card+(N q ∩ P).card=7) := by
  classical
  let N (x : V) := G.neighborFinset x
  let U := N a ∪ N b
  let Z := (insert a (insert b U))ᶜ
  obtain ⟨t,tm⟩ := card_pos.mp (show 0 < (N a ∩ N b).card by change 0 < (G.neighborFinset a ∩ G.neighborFinset b).card; omega)
  have non := independent_neighbors G ht t a b
    ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1).symm)
    ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).2).symm)
  have sa : (N a).card=7 := (G.card_neighborFinset_eq_degree _).trans da
  have sb : (N b).card=7 := (G.card_neighborFinset_eq_degree _).trans db
  have all := card_union_add_card_inter (N a) (N b)
  change U.card+(G.neighborFinset a ∩ G.neighborFinset b).card=(N a).card+(N b).card at all
  have au : a ∉ U := by simp [U,N,non,G.adj_comm b a]
  have bu : b ∉ U := by simp [U,N,non]
  have zm (x) : x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b := by simp [Z,U]
  refine ⟨non,?_,?_,?_⟩
  · change Z.card=6+k
    have f : a ∉ insert b U := by simp [ab,au]
    simp only [Z,card_compl,card_insert_of_notMem f,card_insert_of_notMem bu,order]; omega
  · intro p hp
    exact exclusive_row G ht Z a b p non hp zm (others p
      ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hp).1).ne.symm
      (fun e => non (e ▸ (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hp).1)))
  · intro q hq
    exact exclusive_row G ht Z b a q (fun e => non e.symm) hq (fun y => by rw [zm]; tauto)
      (others q (fun e => non (e ▸ ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hq).1).symm))
        ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hq).1).ne.symm)

private theorem four_geometry (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (a b : V) (ab : a ≠ b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=4) :
    let N := G.neighborFinset
    let P := N a \ N b
    let Q := N b \ N a
    let Z := (insert a (insert b (N a ∪ N b)))ᶜ
    ¬ G.Adj a b ∧ Z.card=10 ∧
      (∀ p ∈ P, (N p ∩ Z).card+(N p ∩ Q).card=7) ∧
      (∀ q ∈ Q, (N q ∩ Z).card+(N q ∩ P).card=7) :=
  sparse_geometry G ht order a b ab da db others (by decide : 0<4) count

private theorem complementary_rows (ht : G.CliqueFree 3) (Z : Finset V)
    {x y : V} (xy : G.Adj x y)
    (cover : (G.neighborFinset x ∩ Z).card+(G.neighborFinset y ∩ Z).card=Z.card) :
    G.neighborFinset x ∩ Z = Z \ (G.neighborFinset y ∩ Z) := by
  classical
  have inc : G.neighborFinset x ∩ Z ⊆ Z \ (G.neighborFinset y ∩ Z) := by
    intro t h
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun e =>
      independent_neighbors G ht x y t ((G.mem_neighborFinset _ _).mpr xy) (mem_inter.mp h).1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp e).1)⟩
  apply eq_of_subset_of_card_le inc
  rw [card_sdiff_of_subset inter_subset_right]; omega

/-- A six-cycle between the exclusive triples yields an independent nine-set
of total degree 71, hence a cut losing at most sixteen undirected edges. -/
theorem cycle_six_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (a b : V) (ab : a ≠ b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=4)
    (l : Fin 3 ≃ (G.neighborFinset a \ G.neighborFinset b : Finset V))
    (r : Fin 3 ≃ (G.neighborFinset b \ G.neighborFinset a : Finset V))
    (k : Fin 3 → Fin 3) (bij : Function.Bijective k)
    (edges : ∀ i j, G.Adj (l i) (r j) ↔ j ≠ k i) :
    ∃ f : V → Bool, lossOn G univ f ≤ 32 := by
  classical
  let N (x : V) := G.neighborFinset x
  let P := N a \ N b
  let Q := N b \ N a
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  let A (i : Fin 3) := N (l i) ∩ Z
  let B (j : Fin 3) := N (r j) ∩ Z
  obtain ⟨non,zsize,lp,rq⟩ := four_geometry G ht order a b ab da db others count
  change Z.card=10 at zsize
  have two (h : Fin 3) : (univ.filter (fun j : Fin 3 => j≠h)).card=2 := by
    rw [filter_ne',card_erase_of_mem (mem_univ _)]; decide
  have asize (i) : (A i).card=5 := by
    have c := count_row G Q r (l i) (fun j => decide (j≠k i)) (fun j => by simp [edges])
    simp only [decide_eq_true_eq,two] at c
    have row := lp (l i) (l i).property
    change (A i).card+(N (l i) ∩ Q).card=7 at row
    change 2=(N (l i) ∩ Q).card at c
    omega
  have bsize (j) : (B j).card=5 := by
    obtain ⟨h,rfl⟩ := bij.2 j
    have spec (i) : decide (i≠h)=true ↔ G.Adj (r (k h)) (l i) := by
      rw [G.adj_comm,edges]; simp [bij.1.eq_iff,ne_comm]
    have c := count_row G P l (r (k h)) (fun i => decide (i≠h)) spec
    simp only [decide_eq_true_eq,two] at c
    have row := rq (r (k h)) (r (k h)).property
    change (B (k h)).card+(N (r (k h)) ∩ P).card=7 at row
    change 2=(N (r (k h)) ∩ P).card at c
    omega
  have comp (i j) (ij : j ≠ k i) : A i=Z \ B j :=
    complementary_rows G ht Z ((edges i j).mpr ij) (by change (A i).card+(B j).card=Z.card; rw [asize,bsize,zsize])
  have third : ∀ u v : Fin 3, ∃ j, j ≠ u ∧ j ≠ v := by decide
  have same (i : Fin 3) : A 0 = A i := by
    obtain ⟨j,j0,ji⟩ := third (k 0) (k i)
    exact (comp 0 j j0).trans (comp i j ji).symm
  let X := A 0
  have xz : X ⊆ Z := inter_subset_right
  have zm (x) : x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b := by simp [Z]
  have notAcross (x) (xx : x ∈ X) (y) (yq : y ∈ Q) : ¬ G.Adj x y := by
    let j := r.symm ⟨y,yq⟩
    have ry : (r j : V) = y := congrArg Subtype.val (r.apply_symm_apply ⟨y,yq⟩)
    obtain ⟨u,uj,_⟩ := third j j
    obtain ⟨i,hi⟩ := bij.2 u
    have ij : j ≠ k i := fun e => uj (hi ▸ e.symm)
    have xA : x ∈ A i := same i ▸ xx
    have m := (mem_sdiff.mp (comp i j ij ▸ xA)).2
    exact fun xy => m (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (ry ▸ xy.symm),xz xx⟩)
  let T := X ∪ Q
  let S := insert a T
  have sep : Disjoint X Q := Finset.disjoint_left.mpr fun x xx xq =>
    ((zm x).mp (xz xx)).2.2.2 (mem_sdiff.mp xq).1
  have aq : a ∉ Q := fun h => non ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1).symm
  have fresh : a ∉ T := fun h => (mem_union.mp h).elim (fun ax => ((zm a).mp (xz ax)).1 rfl) aq
  have qs : Q.card=3 := by rw [← Fintype.card_coe Q]; exact (Fintype.card_congr r).symm.trans (Fintype.card_fin _)
  have ts : T.card=8 := by rw [show T=X∪Q from rfl,card_union_of_disjoint sep,qs,show X.card=5 from asize 0]
  have ti (x) (hx : x ∈ T) (y) (hy : y ∈ T) : ¬ G.Adj x y := by
    rcases mem_union.mp hx with xx|xq <;> rcases mem_union.mp hy with yx|yq
    · exact independent_neighbors G ht _ x y (mem_inter.mp xx).1 (mem_inter.mp yx).1
    · exact notAcross x xx y yq
    · exact fun adj => notAcross y yx x xq adj.symm
    · exact independent_neighbors G ht b x y (mem_sdiff.mp xq).1 (mem_sdiff.mp yq).1
  have no (x) (hx : x ∈ T) : ¬ G.Adj a x := by
    rcases mem_union.mp hx with xx|xq
    · exact fun ax => ((zm x).mp (xz xx)).2.2.1 ((G.mem_neighborFinset _ _).mpr ax)
    · exact fun ax => (mem_sdiff.mp xq).2 ((G.mem_neighborFinset _ _).mpr ax)
  have si (x) (hx : x ∈ S) (y) (hy : y ∈ S) : ¬ G.Adj x y := by
    rcases mem_insert.mp hx with e|h <;> rcases mem_insert.mp hy with f|m
    · subst x; subst y; exact G.loopless.irrefl _
    · subst x; exact no y m
    · subst y; exact fun adj => no x h adj.symm
    · exact ti x h y m
  have high (x) (hx : x ∈ T) : G.degree x=8 := by
    apply others x
    · exact fun e => fresh (e ▸ hx)
    · rcases mem_union.mp hx with xx|xq
      · exact ((zm x).mp (xz xx)).2.1
      · exact ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp xq).1).ne.symm
  have cut := independent_identity G S si
  have ds : (∑ x ∈ S, G.degree x)=71 := by
    rw [show S=insert a T from rfl,sum_insert fresh,da,sum_congr rfl high,sum_const,Nat.nsmul_eq_mul,ts]
  rw [ds,mass] at cut
  exact ⟨fun x => decide (x ∈ S),by omega⟩

#print axioms cycle_six_cut

private theorem rotate_cut (Y : Finset V) (colour : V → Bool)
    (proper : ∀ x y, G.Adj x y → (x ∈ Y ↔ y ∈ Y) → colour x ≠ colour y) :
    ∃ f : V → Bool, lossOn G univ f ≤ ∑ x ∈ Y, (G.neighborFinset x \ Y).card := by
  classical
  let other (x : V) := if x ∈ Y then !(colour x) else colour x
  let front (x y : V) : ℕ := if x ∈ Y ∧ G.Adj x y ∧ y ∉ Y then 1 else 0
  have point (x y) :
      ((if G.Adj x y ∧ colour x=colour y then 1 else 0) +
       (if G.Adj x y ∧ other x=other y then 1 else 0)) = front x y + front y x := by
    by_cases xy : G.Adj x y
    · have yx := xy.symm
      have same := proper x y xy
      by_cases hx : x ∈ Y <;> by_cases hy : y ∈ Y <;>
        cases cx : colour x <;> cases cy : colour y <;>
        simp_all [front,other]
    · simp [front,other,xy,show ¬ G.Adj y x from fun h => xy h.symm]
  let cost := ∑ x ∈ Y, (G.neighborFinset x \ Y).card
  have sumFront : (∑ x, ∑ y, front x y)=cost := by
    have row (x) : (∑ y, front x y)=if x∈Y then (G.neighborFinset x \ Y).card else 0 := by
      by_cases hx : x ∈ Y
      · simp only [front,hx,true_and,if_true,sum_boole,Nat.cast_id]
        exact congrArg Finset.card (by ext y; simp [and_comm])
      · simp [front,hx]
    simp only [sum_congr rfl (fun x _ => row x),sum_ite_mem,univ_inter,cost]
  have rev : (∑ x, ∑ y, front y x)=cost := by rw [sum_comm]; exact sumFront
  have eq : lossOn G univ colour+lossOn G univ other=cost+cost := by
    change (∑ x, ∑ y, if G.Adj x y ∧ colour x=colour y then (1:ℕ) else 0) +
      (∑ x, ∑ y, if G.Adj x y ∧ other x=other y then (1:ℕ) else 0)=_
    rw [← sum_add_distrib]
    have e (x) : (∑ y, if G.Adj x y ∧ colour x=colour y then (1:ℕ) else 0) +
        (∑ y, if G.Adj x y ∧ other x=other y then (1:ℕ) else 0) =
        (∑ y, front x y)+(∑ y, front y x) := by
      rw [← sum_add_distrib,← sum_add_distrib]; exact sum_congr rfl fun y _ => point x y
    rw [sum_congr rfl (fun x _ => e x),sum_add_distrib,sumFront,rev]
  by_cases h : lossOn G univ colour ≤ cost
  · exact ⟨colour,h⟩
  · exact ⟨other,by change lossOn G univ other ≤ cost; omega⟩

private def IndependentIn (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

private theorem rotate_cover (Y A B C D : Finset V) (outer : Yᶜ ⊆ A ∪ B) (inner : Y ⊆ C ∪ D)
    (ia : IndependentIn G A) (ib : IndependentIn G B) (ic : IndependentIn G C) (id' : IndependentIn G D) :
    ∃ f : V → Bool, lossOn G univ f ≤ ∑ x ∈ Y, (G.neighborFinset x \ Y).card := by
  classical
  apply rotate_cut G Y (fun x => if x ∈ Y then decide (x ∈ C) else decide (x ∈ A))
  intro x y xy side
  have split (U W : Finset V) (u : IndependentIn G U) (w : IndependentIn G W)
      (xm : x ∈ U ∪ W) (ym : y ∈ U ∪ W) : decide (x∈U) ≠ decide (y∈U) := by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · exact False.elim (u x hx y hy xy)
    · simp [hx,hy]
    · simp [hx,hy]
    · exact False.elim (w x ((mem_union.mp xm).resolve_left hx) y ((mem_union.mp ym).resolve_left hy) xy)
  by_cases hx : x ∈ Y
  · simpa only [hx,side.mp hx,if_true] using split C D ic id' (inner hx) (inner (side.mp hx))
  · have hy := side.not.mp hx
    simpa only [hx,hy,if_false] using split A B ia ib (outer (mem_compl.mpr hx)) (outer (mem_compl.mpr hy))

omit [Fintype V] in
private theorem independent_union (A B : Finset V) (ia : IndependentIn G A) (ib : IndependentIn G B)
    (apart : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : IndependentIn G (A ∪ B) := by
  intro x hx y hy
  rcases mem_union.mp hx with xa|xb <;> rcases mem_union.mp hy with ya|yb
  · exact ia x xa y ya
  · exact apart x xa y yb
  · exact fun h => apart y ya x xb h.symm
  · exact ib x xb y yb

set_option maxHeartbeats 1600000 in
/-- For the double star, two induced bipartite pieces meet in a boundary
of at most thirty edges. One orientation leaves at most fifteen edges. -/
theorem double_star_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (a b : V) (ab : a ≠ b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=4)
    (l : Fin 3 ≃ (G.neighborFinset a \ G.neighborFinset b : Finset V))
    (r : Fin 3 ≃ (G.neighborFinset b \ G.neighborFinset a : Finset V))
    (i j : Fin 3) (edges : ∀ s t, G.Adj (l s) (r t) ↔ s=i ∨ t=j) :
    ∃ f : V → Bool, lossOn G univ f ≤ 30 := by
  classical
  let N (x : V) := G.neighborFinset x
  let C := N a ∩ N b
  let P := N a \ N b
  let Q := N b \ N a
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  let A := N (l i) ∩ Z
  let B := N (r j) ∩ Z
  let R := Z \ (A ∪ B)
  let Y := insert a (insert b (C ∪ R))
  have nn {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  have zm (x) : x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b := by simp [Z]
  obtain ⟨non,zsize,lp,rq⟩ := four_geometry G ht order a b ab da db others count
  change Z.card=10 at zsize
  change C.card=4 at count
  have ps : P.card=3 := by rw [← Fintype.card_coe P]; exact (Fintype.card_congr l).symm.trans (Fintype.card_fin _)
  have qs : Q.card=3 := by rw [← Fintype.card_coe Q]; exact (Fintype.card_congr r).symm.trans (Fintype.card_fin _)
  have finiteL : ∀ s i j : Fin 3, (univ.filter (fun t : Fin 3 => decide (s=i ∨ t=j)=true)).card =
      if s=i then 3 else 1 := by decide
  have finiteR : ∀ t j i : Fin 3, (univ.filter (fun s : Fin 3 => decide (s=i ∨ t=j)=true)).card =
      if t=j then 3 else 1 := by decide
  have leftRow (s) : (N (l s) ∩ Z).card=if s=i then 4 else 6 := by
    have card := count_row G Q r (l s) (fun t => decide (s=i ∨ t=j)) (fun t => by simp [edges])
    have num := lp (l s) (l s).property
    change (N (l s) ∩ Z).card+(N (l s) ∩ Q).card=7 at num
    change _ = (N (l s) ∩ Q).card at card
    rw [finiteL] at card
    by_cases e : s=i <;> simp only [e,if_true,if_false] at card ⊢ <;> first | omega | (subst s; omega)
  have rightRow (t) : (N (r t) ∩ Z).card=if t=j then 4 else 6 := by
    have card := count_row G P l (r t) (fun s => decide (s=i ∨ t=j))
      (fun s => by rw [G.adj_comm,edges]; simp)
    have num := rq (r t) (r t).property
    change (N (r t) ∩ Z).card+(N (r t) ∩ P).card=7 at num
    change _ = (N (r t) ∩ P).card at card
    rw [finiteR] at card
    by_cases e : t=j <;> simp only [e,if_true,if_false] at card ⊢ <;> first | omega | (subst t; omega)
  have asz : A.card=4 := by simpa [A] using leftRow i
  have bsz : B.card=4 := by simpa [B] using rightRow j
  have sep : Disjoint A B := Finset.disjoint_left.mpr fun x xa xb =>
    independent_neighbors G ht _ _ _ ((G.mem_neighborFinset _ _).mpr ((edges i j).mpr (Or.inl rfl)))
      (mem_inter.mp xa).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xb).1)
  have rs : R.card=2 := by
    rw [show R=Z \ (A∪B) from rfl,card_sdiff_of_subset (union_subset inter_subset_right inter_subset_right),
      card_union_of_disjoint sep,zsize,asz,bsz]
  have diff (u : Fin 3) : ∃ v : Fin 3, v≠u := by revert u; decide
  obtain ⟨s,si⟩ := diff i
  obtain ⟨t,tj⟩ := diff j
  have leafL : N (l s) ∩ Z=Z \ B := complementary_rows G ht Z ((edges s j).mpr (Or.inr rfl))
    (by rw [leftRow,if_neg si,show (G.neighborFinset (r j) ∩ Z).card=4 from bsz,zsize])
  have leafR : N (r t) ∩ Z=Z \ A := complementary_rows G ht Z ((edges i t).mpr (Or.inl rfl)).symm
    (by rw [rightRow,if_neg tj,show (G.neighborFinset (l i) ∩ Z).card=4 from asz,zsize])
  have rz {x} (hx : x ∈ R) : x ∈ Z := (mem_sdiff.mp hx).1
  have noZ (x) (xr : x ∈ R) (y) (yz : y ∈ Z) : ¬ G.Adj x y := by
    have xn := (mem_sdiff.mp xr).2
    by_cases yb : y ∈ B
    · have ya : y ∉ A := fun h => Finset.disjoint_left.mp sep h yb
      have xm : x ∈ N (r t) ∩ Z := leafR ▸ mem_sdiff.mpr ⟨rz xr,fun h => xn (mem_union_left _ h)⟩
      have ym : y ∈ N (r t) ∩ Z := leafR ▸ mem_sdiff.mpr ⟨yz,ya⟩
      exact independent_neighbors G ht _ x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
    · have xm : x ∈ N (l s) ∩ Z := leafL ▸ mem_sdiff.mpr ⟨rz xr,fun h => xn (mem_union_right _ h)⟩
      have ym : y ∈ N (l s) ∩ Z := leafL ▸ mem_sdiff.mpr ⟨yz,yb⟩
      exact independent_neighbors G ht _ x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have ac : a ∉ C := fun h => G.loopless.irrefl a ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have bc : b ∉ C := fun h => G.loopless.irrefl b ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).2)
  have ar : a ∉ R := fun h => ((zm a).mp (rz h)).1 rfl
  have br : b ∉ R := fun h => ((zm b).mp (rz h)).2.1 rfl
  have cr : Disjoint C R := Finset.disjoint_left.mpr fun x xc xr => ((zm x).mp (rz xr)).2.2.1 (mem_inter.mp xc).1
  have loc (x) : x=a ∨ x=b ∨ x ∈ C ∨ x ∈ P ∨ x ∈ Q ∨ x ∈ Z := by
    simp only [C,P,Q,mem_sdiff,mem_inter,zm]; tauto
  let E := (P.erase (l i : V)) ∪ (Q.erase (r j : V))
  have small : E.card ≤ 4 := by
    have h := card_union_le (P.erase (l i : V)) (Q.erase (r j : V))
    rw [card_erase_of_mem (l i).property,card_erase_of_mem (r j).property,ps,qs] at h; exact h
  have extR (x) (xr : x ∈ R) : N x \ C ⊆ E := by
    intro y hy
    obtain ⟨yx,yc⟩ := mem_sdiff.mp hy
    have nx := (zm x).mp (rz xr)
    have xn := (mem_sdiff.mp xr).2
    rcases loc y with ya|yb|cc|yp|yq|yz
    · exact False.elim (nx.2.2.1 (nn.mp (ya ▸ yx)))
    · exact False.elim (nx.2.2.2 (nn.mp (yb ▸ yx)))
    · exact False.elim (yc cc)
    · apply mem_union_left; apply mem_erase.mpr
      exact ⟨fun eq => xn (mem_union_left _ (mem_inter.mpr ⟨nn.mp (eq ▸ yx),rz xr⟩)),yp⟩
    · apply mem_union_right; apply mem_erase.mpr
      exact ⟨fun eq => xn (mem_union_right _ (mem_inter.mpr ⟨nn.mp (eq ▸ yx),rz xr⟩)),yq⟩
    · exact False.elim (noZ x xr y yz ((G.mem_neighborFinset _ _).mp yx))
  have toC (x) (xr : x ∈ R) : C ⊆ N x := by
    have z := (zm x).mp (rz xr)
    have dx : (N x).card=8 := (G.card_neighborFinset_eq_degree _).trans (others _ z.1 z.2.1)
    have v := (card_le_card (extR x xr)).trans small
    have d := card_sdiff_add_card_inter (N x) C
    have same := eq_of_subset_of_card_le (show N x ∩ C ⊆ C from inter_subset_right)
      (show C.card ≤ (N x ∩ C).card by omega)
    exact same ▸ (show N x ∩ C ⊆ N x from inter_subset_left)
  let D := insert a (insert b R)
  have lowInd : IndependentIn G D := by
    intro x hx y hy
    simp only [D,mem_insert] at hx hy
    rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy
    · subst x; subst y; exact G.loopless.irrefl _
    · subst x; subst y; exact non
    · subst x; exact fun e => ((zm y).mp (rz hy)).2.2.1 ((G.mem_neighborFinset _ _).mpr e)
    · subst x; subst y; exact fun e => non e.symm
    · subst x; subst y; exact G.loopless.irrefl _
    · subst x; exact fun e => ((zm y).mp (rz hy)).2.2.2 ((G.mem_neighborFinset _ _).mpr e)
    · subst y; exact fun e => ((zm x).mp (rz hx)).2.2.1 ((G.mem_neighborFinset _ _).mpr e.symm)
    · subst y; exact fun e => ((zm x).mp (rz hx)).2.2.2 ((G.mem_neighborFinset _ _).mpr e.symm)
    · exact noZ x hx y (rz hy)
  have ip : IndependentIn G P := fun _ hx _ hy => independent_neighbors G ht a _ _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have iq : IndependentIn G Q := fun _ hx _ hy => independent_neighbors G ht b _ _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have ic : IndependentIn G C := fun _ hx _ hy => independent_neighbors G ht a _ _ (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have ia : IndependentIn G A := fun _ hx _ hy => independent_neighbors G ht _ _ _ (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have ib : IndependentIn G B := fun _ hx _ hy => independent_neighbors G ht _ _ _ (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have leftInd := independent_union G P B ip ib (fun x hx y hy => by
    let u := l.symm ⟨x,hx⟩
    have e : (l u : V)=x := congrArg Subtype.val (l.apply_symm_apply ⟨x,hx⟩)
    have edge := ((edges u j).mpr (Or.inr rfl)).symm
    exact independent_neighbors G ht (r j) x y ((G.mem_neighborFinset _ _).mpr (e ▸ edge)) (mem_inter.mp hy).1)
  have rightInd := independent_union G Q A iq ia (fun x hx y hy => by
    let v := r.symm ⟨x,hx⟩
    have e : (r v : V)=x := congrArg Subtype.val (r.apply_symm_apply ⟨x,hx⟩)
    have edge := (edges i v).mpr (Or.inl rfl)
    exact independent_neighbors G ht (l i) x y ((G.mem_neighborFinset _ _).mpr (e ▸ edge)) (mem_inter.mp hy).1)
  have ym (x) : x ∈ Y ↔ x=a ∨ x=b ∨ x ∈ C ∨ x ∈ R := by simp only [Y,mem_insert,mem_union]
  have outer : Yᶜ ⊆ (P ∪ B) ∪ (Q ∪ A) := by
    intro x hx
    have h := (ym x).not.mp (mem_compl.mp hx)
    rcases loc x with xa|xb|xc|xp|xq|xz
    · exact False.elim (h (Or.inl xa))
    · exact False.elim (h (Or.inr (Or.inl xb)))
    · exact False.elim (h (Or.inr (Or.inr (Or.inl xc))))
    · exact mem_union_left _ (mem_union_left _ xp)
    · exact mem_union_right _ (mem_union_left _ xq)
    · have m : x ∈ A ∪ B := by
        by_contra no; exact h (Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨xz,no⟩))))
      exact (mem_union.mp m).elim (fun xa => mem_union_right _ (mem_union_right _ xa))
        (fun xb => mem_union_left _ (mem_union_right _ xb))
  have inner : Y ⊆ C ∪ D := by intro x hx; have m := (ym x).mp hx; simp only [D,mem_union,mem_insert]; tauto
  obtain ⟨f,hf⟩ := rotate_cover G Y (P ∪ B) (Q ∪ A) C D outer inner leftInd rightInd ic lowInd
  let cost (x : V) := (N x \ Y).card
  change lossOn G univ f ≤ ∑ x ∈ Y, cost x at hf
  have boundA : cost a ≤ 3 := by
    have sub : N a \ Y ⊆ P := fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun xb =>
      (mem_sdiff.mp hx).2 ((ym x).mpr (Or.inr (Or.inr (Or.inl (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,xb⟩)))))⟩
    exact (card_le_card sub).trans_eq ps
  have boundB : cost b ≤ 3 := by
    have sub : N b \ Y ⊆ Q := fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun xa =>
      (mem_sdiff.mp hx).2 ((ym x).mpr (Or.inr (Or.inr (Or.inl (mem_inter.mpr ⟨xa,(mem_sdiff.mp hx).1⟩)))))⟩
    exact (card_le_card sub).trans_eq qs
  have boundR (x) (xr : x ∈ R) : cost x ≤ 4 := by
    apply LE.le.trans (card_le_card (s := N x \ Y) (t := E) ?_) small
    intro y hy
    exact extR x xr (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun yc => (mem_sdiff.mp hy).2 ((ym y).mpr (Or.inr (Or.inr (Or.inl yc))))⟩)
  have boundC (x) (xc : x ∈ C) : cost x ≤ 4 := by
    have dx : (N x).card=8 := (G.card_neighborFinset_eq_degree _).trans (others x
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp xc).1).ne.symm ((G.mem_neighborFinset _ _).mp (mem_inter.mp xc).2).ne.symm)
    have inc : D ⊆ N x ∩ Y := by
      intro y hy
      simp only [D,mem_insert] at hy
      rcases hy with ya|yb|yr
      · subst y; exact mem_inter.mpr ⟨nn.mp (mem_inter.mp xc).1,(ym _).mpr (Or.inl rfl)⟩
      · subst y; exact mem_inter.mpr ⟨nn.mp (mem_inter.mp xc).2,(ym _).mpr (Or.inr (Or.inl rfl))⟩
      · exact mem_inter.mpr ⟨nn.mp (toC y yr xc),(ym _).mpr (Or.inr (Or.inr (Or.inr yr)))⟩
    have dc : D.card=4 := by simp [D,ab,ar,br,rs]
    have lo := card_le_card inc
    have total := card_sdiff_add_card_inter (N x) Y
    change (N x \ Y).card ≤ 4; omega
  have rc := sum_le_sum boundR
  have cc := sum_le_sum boundC
  simp only [sum_const,Nat.nsmul_eq_mul,count,rs] at cc rc
  have looseA : a ∉ insert b (C ∪ R) := by simp [ab,ac,ar]
  have looseB : b ∉ C ∪ R := by simp [bc,br]
  rw [show Y=insert a (insert b (C∪R)) from rfl,sum_insert looseA,sum_insert looseB,sum_union cr] at hf
  exact ⟨f,by omega⟩

#print axioms double_star_cut

/-- At four common neighbors, the complete bipartite graph is the only
exclusive-triple pattern that still needs to be checked for a seventeen-edge cut. -/
theorem four_common_complete_or_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87)
    (a b : V) (ab : a ≠ b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=4) :
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      ∀ p ∈ G.neighborFinset a \ G.neighborFinset b, ∀ q ∈ G.neighborFinset b \ G.neighborFinset a, G.Adj p q := by
  classical
  obtain h|⟨l,r,pattern⟩ := four_common_templates G sat order mass a b ab da db others count
  · exact Or.inl h
  rcases pattern with ⟨k,bij,e⟩|all|⟨i,j,e⟩
  · obtain ⟨f,hf⟩ := cycle_six_cut G sat.prop order mass a b ab da db others count l r k bij e
    exact Or.inl ⟨f,hf.trans (by decide)⟩
  · right
    intro p hp q hq
    have h := all (l.symm ⟨p,hp⟩) (r.symm ⟨q,hq⟩)
    simpa only [Equiv.apply_symm_apply] using h
  · obtain ⟨f,hf⟩ := double_star_cut G sat.prop order a b ab da db others count l r i j e
    exact Or.inl ⟨f,hf.trans (by decide)⟩

#print axioms four_common_complete_or_cut
private theorem clean_fiber (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (a b : V) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x≠a → x≠b → G.degree x=8) (cap : ∀ x, G.degree x ≤ 8)
    (alpha : ∀ I, IndependentIn G I → I.card ≤ 8) (Z : Finset V)
    (zm : ∀ x, x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ G.neighborFinset a ∧ x ∉ G.neighborFinset b)
    (z : V) (zz : z ∈ Z) : 2 ≤ (Z.filter (fun x => G.neighborFinset x=G.neighborFinset z)).card := by
  classical
  let N (v : V) := G.neighborFinset v
  have alt {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  change ∀ x, x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b at zm
  change 2 ≤ (Z.filter (fun x => N x=N z)).card
  obtain ⟨za,zb,na,nb⟩ := (zm z).mp zz
  have dz := others z za zb
  have clean (j) (jz : j ∈ N z) := others j (fun e => na (alt.mp (e ▸ jz))) (fun e => nb (alt.mp (e ▸ jz)))
  have h := local_twin_class G ht (by decide : 0<8) cap alpha z dz clean
  rw [order] at h
  have sub : univ.filter (fun x => N x=N z) ⊆ Z.filter (fun x => N x=N z) := by
    intro x hx
    have e := (mem_filter.mp hx).2
    have d := (G.card_neighborFinset_eq_degree x).symm.trans ((congrArg Finset.card e).trans (G.card_neighborFinset_eq_degree z))
    rw [dz] at d
    have rel (y) : x ∈ N y ↔ z ∈ N y := by rw [alt (x := x),alt (x := z),e]
    exact mem_filter.mpr ⟨(zm x).mpr ⟨fun xa => by rw [xa,da] at d; contradiction,
      fun xb => by rw [xb,db] at d; contradiction,fun h => na ((rel a).mp h),fun h => nb ((rel b).mp h)⟩,e⟩
  have le := card_le_card sub
  change 3*8≤22+(univ.filter (fun x => N x=N z)).card at h; omega

private theorem complete_geometry (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (a b : V) (ab : a≠b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=4)
    (ok : ¬ ∃ f : V → Bool, lossOn G univ f ≤ 34) :
    let N (x : V) := G.neighborFinset x
    let P := N a \ N b
    let Q := N b \ N a
    let Z := (insert a (insert b (N a ∪ N b)))ᶜ
    (∀ p ∈ P, ∀ q ∈ Q, G.Adj p q) →
    ¬G.Adj a b ∧ Z.card=10 ∧ P.card=3 ∧ Q.card=3 ∧
    (∀ I, IndependentIn G I → I.card≤8) ∧
    (∀ z ∈ Z, 2 ≤ (Z.filter (fun x => N x=N z)).card) ∧
    (∀ p ∈ P, (N p ∩ Z).card=4) ∧ (∀ q ∈ Q, (N q ∩ Z).card=4) := by
  classical
  let N (v : V) := G.neighborFinset v
  let P := N a \ N b
  let Q := N b \ N a
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  let S (v : V) := N v ∩ Z
  change (∀ p ∈ P, ∀ q ∈ Q, G.Adj p q) → _
  intro full
  obtain ⟨non,zsize,lp,rq⟩ := four_geometry G ht order a b ab da db others count
  change Z.card=10 at zsize
  have alt {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  have zm (x) : x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b := by simp [Z]
  have ps : P.card=3 := by
    have h := card_sdiff_add_card_inter (N a) (N b)
    have ha := (G.card_neighborFinset_eq_degree a).trans da
    change P.card+(G.neighborFinset a ∩ G.neighborFinset b).card=(G.neighborFinset a).card at h; omega
  have qs : Q.card=3 := by
    have h := card_sdiff_add_card_inter (N b) (N a)
    rw [inter_comm (N b) (N a)] at h
    have hb := (G.card_neighborFinset_eq_degree b).trans db
    change Q.card+(G.neighborFinset a ∩ G.neighborFinset b).card=(G.neighborFinset b).card at h; omega
  have cap (x) : G.degree x ≤ 8 := by
    by_cases xa : x=a
    · rw [xa,da]; decide
    by_cases xb : x=b
    · rw [xb,db]; decide
    exact (others x xa xb).le
  have alpha := obstruction_independent_bound G order mass cap ok
  have fiber (z) (zz : z ∈ Z) : 2 ≤ (Z.filter (fun x => N x=N z)).card :=
    clean_fiber G ht order a b da db others cap alpha Z zm z zz
  have psplit (p) (hp : p ∈ P) : N p ∩ Q=Q := inter_eq_right.mpr fun q hq => (G.mem_neighborFinset _ _).mpr (full p hp q hq)
  have qsplit (q) (hq : q ∈ Q) : N q ∩ P=P := inter_eq_right.mpr fun p hp => (G.mem_neighborFinset _ _).mpr (full p hp q hq).symm
  have fourP (p) (hp : p ∈ P) : (S p).card=4 := by
    have h := lp p hp
    change (S p).card+(N p ∩ Q).card=7 at h; rw [psplit p hp,qs] at h; omega
  have fourQ (q) (hq : q ∈ Q) : (S q).card=4 := by
    have h := rq q hq
    change (S q).card+(N q ∩ P).card=7 at h; rw [qsplit q hq,ps] at h; omega
  exact ⟨non,zsize,ps,qs,alpha,fiber,fourP,fourQ⟩

/-- In the remaining complete template, failure of the cut forces all
three exclusive neighbors on at least one side to be twins. -/
theorem complete_triple_twins (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (a b : V) (ab : a ≠ b) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=4) :
    let N := G.neighborFinset
    let P := N a \ N b
    let Q := N b \ N a
    (∀ p ∈ P, ∀ q ∈ Q, G.Adj p q) →
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      (∀ x ∈ P, ∀ y ∈ P, N x=N y) ∨ (∀ x ∈ Q, ∀ y ∈ Q, N x=N y) := by
  classical
  let N (v : V) := G.neighborFinset v
  let P := N a \ N b
  let Q := N b \ N a
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  let S (v : V) := N v ∩ Z
  let U := P.biUnion S
  let W := Q.biUnion S
  change (∀ p ∈ P, ∀ q ∈ Q, G.Adj p q) → (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
    (∀ x ∈ P, ∀ y ∈ P, N x=N y) ∨ (∀ x ∈ Q, ∀ y ∈ Q, N x=N y)
  intro full
  by_cases ok : ∃ f : V → Bool, lossOn G univ f ≤ 34
  · exact Or.inl ok
  right
  obtain ⟨non,zsize,ps,qs,alpha,fiber,fourP,fourQ⟩ :=
    complete_geometry G ht order mass a b ab da db others count ok full
  change Z.card=10 at zsize
  change P.card=3 at ps
  change Q.card=3 at qs
  change ∀ z ∈ Z, 2 ≤ (Z.filter (fun x => N x=N z)).card at fiber
  change ∀ p ∈ P, (S p).card=4 at fourP
  change ∀ q ∈ Q, (S q).card=4 at fourQ
  have alt {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  have zm (x) : x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b := by simp [Z]
  have dis : Disjoint U W := Finset.disjoint_left.mpr fun z hz hw => by
    obtain ⟨p,hp,sp⟩ := mem_biUnion.mp hz
    obtain ⟨q,hq,sq⟩ := mem_biUnion.mp hw
    exact independent_neighbors G ht p q z ((G.mem_neighborFinset _ _).mpr (full p hp q hq))
      (mem_inter.mp sp).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp sq).1)
  have only (T : Finset V) (four : ∀ p ∈ T, (S p).card=4) (small : (T.biUnion S).card ≤ 5)
      (x) (hx : x ∈ T) (y) (hy : y ∈ T) : S x=S y := by
    apply eq_of_subset_of_card_le _ (by rw [four x hx,four y hy])
    intro z zx
    by_contra zy
    have zz := (mem_inter.mp zx).2
    have without : z ∉ N y := fun h => zy (mem_inter.mpr ⟨h,zz⟩)
    have inc : Z.filter (fun t => N t=N z) ⊆ T.biUnion S \ S y := by
      intro t tm
      obtain ⟨tz,e⟩ := mem_filter.mp tm
      have rel (v) : t ∈ N v ↔ z ∈ N v := by rw [alt (x := t),alt (x := z),e]
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨(rel x).mpr (mem_inter.mp zx).1,tz⟩⟩,
        fun ty => without ((rel y).mp (mem_inter.mp ty).1)⟩
    have sub : S y ⊆ T.biUnion S := fun t tm => mem_biUnion.mpr ⟨y,hy,tm⟩
    have size := card_le_card inc
    rw [card_sdiff_of_subset sub,four y hy] at size
    have large := fiber z zz; omega
  have room : U.card+W.card≤10 := by
    rw [← card_union_of_disjoint dis,← zsize]
    apply card_le_card
    intro x hx
    rcases mem_union.mp hx with h|h <;> obtain ⟨_,_,m⟩ := mem_biUnion.mp h <;> exact (mem_inter.mp m).2
  have reconstruct (u v : V) (T H : Finset V) (spec : ∀ x ∈ T, S x=H)
      (other : Finset V) (oSize : other.card=3) (four : H.card=4)
      (high : ∀ x ∈ T, G.degree x=8) (ux : ∀ x ∈ T, u ∈ N x)
      (ow : ∀ x ∈ T, other ⊆ N x) (away : other ⊆ N v)
      (uv : ¬G.Adj u v) (outU : u ∉ Z) (outV : ∀ z ∈ Z, z ∉ N v) :
      ∀ x ∈ T, ∀ y ∈ T, N x=N y := by
    intro x hx y hy
    have hz : H ⊆ Z := spec x hx ▸ (show S x ⊆ Z from inter_subset_right)
    have oh : Disjoint other H := Finset.disjoint_left.mpr fun t to' th => outV t (hz th) (away to')
    have fresh : u ∉ other ∪ H := fun h => (mem_union.mp h).elim
      (fun m => uv ((G.mem_neighborFinset _ _).mp (away m)).symm) (fun m => outU (hz m))
    have sz : (insert u (other∪H)).card=8 := by rw [card_insert_of_notMem fresh,card_union_of_disjoint oh,oSize,four]
    have eq (p) (hp : p ∈ T) : insert u (other∪H)=N p := by
      apply eq_of_subset_of_card_le
      · intro t tm
        rcases mem_insert.mp tm with e|m
        · exact e ▸ ux p hp
        · exact (mem_union.mp m).elim (fun o => ow p hp o) (fun h => (mem_inter.mp (show t ∈ S p from spec p hp ▸ h)).1)
      · rw [sz]; exact ((G.card_neighborFinset_eq_degree p).trans (high p hp)).le
    exact (eq x hx).symm.trans (eq y hy)
  by_cases small : U.card≤5
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0<P.card by omega)
    exact Or.inl (reconstruct a b P (S x) (fun p hp => only P fourP small p hp x hx) Q qs (fourP x hx)
      (fun p hp => others p ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hp).1).ne.symm
        (fun e => non (e ▸ (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hp).1)))
      (fun p hp => alt.mp (mem_sdiff.mp hp).1) (fun p hp q hq => (G.mem_neighborFinset _ _).mpr (full p hp q hq))
      (fun _ h => (mem_sdiff.mp h).1) non (fun h => ((zm a).mp h).1 rfl) (fun z h => ((zm z).mp h).2.2.2))
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0<Q.card by omega)
    exact Or.inr (reconstruct b a Q (S x) (fun q hq => only Q fourQ (show W.card≤5 by omega) q hq x hx) P ps (fourQ x hx)
      (fun q hq => others q (fun e => non (e ▸ ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hq).1).symm))
        ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hq).1).ne.symm)
      (fun q hq => alt.mp (mem_sdiff.mp hq).1) (fun q hq p hp => (G.mem_neighborFinset _ _).mpr (full p hp q hq).symm)
      (fun _ h => (mem_sdiff.mp h).1) (fun e => non e.symm) (fun h => ((zm b).mp h).2.1 rfl) (fun z h => ((zm z).mp h).2.2.1))

#print axioms complete_triple_twins

section FiveVertex

private abbrev bitCount (b : Bool) : ℕ := if b then 1 else 0

private abbrev degree4 (a b c d : Bool) := bitCount a + bitCount b + bitCount c + bitCount d

private abbrev emptyTriple (a b c : Bool) := bitCount (!a && !b && !c)

private theorem five_bits : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
    let d0 := degree4 e01 e02 e03 e04
    let d1 := degree4 e01 e12 e13 e14
    let d2 := degree4 e02 e12 e23 e24
    let d3 := degree4 e03 e13 e23 e34
    let d4 := degree4 e04 e14 e24 e34
    8 ≤ d0+d1+d2+d3+d4 → d0 ≤ 3 → d1 ≤ 3 → d2 ≤ 3 → d3 ≤ 3 → d4 ≤ 3 →
    emptyTriple e01 e02 e12 + emptyTriple e01 e03 e13 +
    emptyTriple e01 e04 e14 + emptyTriple e02 e03 e23 +
    emptyTriple e02 e04 e24 + emptyTriple e03 e04 e34 +
    emptyTriple e12 e13 e23 + emptyTriple e12 e14 e24 +
    emptyTriple e13 e14 e34 + emptyTriple e23 e24 e34 ≤ 2 := by decide +kernel

/-- Four or more edges on five vertices of maximum degree three allow
at most two different independent triples. -/
theorem five_vertex_independent_triples (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj]
    (mass : 8 ≤ ∑ i, H.degree i) (cap : ∀ i, H.degree i ≤ 3) :
    ((univ.powersetCard 3).filter (fun s => ∀ i ∈ s, ∀ j ∈ s, ¬ H.Adj i j)).card ≤ 2 := by
  let indep (s : Finset (Fin 5)) := ∀ i ∈ s, ∀ j ∈ s, ¬ H.Adj i j
  have vertices : (univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
  have sum5 (w : Fin 5 → ℕ) : ∑ i, w i = w 0+(w 1+(w 2+(w 3+w 4))) := by
    rw [vertices]
    simp +decide
  have family : (univ : Finset (Fin 5)).powersetCard 3 = {{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4}} := by decide
  have neighbors (i) : H.degree i = ∑ j : Fin 5, (if H.Adj i j then 1 else 0 : ℕ) := by
    classical
    rw [← H.card_neighborFinset_eq_degree, Finset.sum_boole]
    congr 1
    ext j
    simp
  have bound := five_bits (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3)) (decide (H.Adj 0 4)) (decide (H.Adj 1 2)) (decide (H.Adj 1 3)) (decide (H.Adj 1 4)) (decide (H.Adj 2 3)) (decide (H.Adj 2 4)) (decide (H.Adj 3 4))
  simp only [sum5] at mass
  dsimp only [degree4, emptyTriple, bitCount] at bound
  simp only [decide_eq_true_eq] at bound
  have edges := bound (by simpa [Nat.add_assoc, neighbors, sum5, H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 3 0, H.adj_comm 4 0, H.adj_comm 2 1, H.adj_comm 3 1, H.adj_comm 4 1, H.adj_comm 3 2, H.adj_comm 4 2, H.adj_comm 4 3] using mass)
    (by simpa [Nat.add_assoc, neighbors, sum5, H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 3 0, H.adj_comm 4 0, H.adj_comm 2 1, H.adj_comm 3 1, H.adj_comm 4 1, H.adj_comm 3 2, H.adj_comm 4 2, H.adj_comm 4 3] using cap 0)
    (by simpa [Nat.add_assoc, neighbors, sum5, H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 3 0, H.adj_comm 4 0, H.adj_comm 2 1, H.adj_comm 3 1, H.adj_comm 4 1, H.adj_comm 3 2, H.adj_comm 4 2, H.adj_comm 4 3] using cap 1)
    (by simpa [Nat.add_assoc, neighbors, sum5, H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 3 0, H.adj_comm 4 0, H.adj_comm 2 1, H.adj_comm 3 1, H.adj_comm 4 1, H.adj_comm 3 2, H.adj_comm 4 2, H.adj_comm 4 3] using cap 2)
    (by simpa [Nat.add_assoc, neighbors, sum5, H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 3 0, H.adj_comm 4 0, H.adj_comm 2 1, H.adj_comm 3 1, H.adj_comm 4 1, H.adj_comm 3 2, H.adj_comm 4 2, H.adj_comm 4 3] using cap 3)
    (by simpa [Nat.add_assoc, neighbors, sum5, H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 3 0, H.adj_comm 4 0, H.adj_comm 2 1, H.adj_comm 3 1, H.adj_comm 4 1, H.adj_comm 3 2, H.adj_comm 4 2, H.adj_comm 4 3] using cap 4)
  change ((univ.powersetCard 3).filter indep).card ≤ 2
  rw [family]
  have filter_sum (s : Finset (Finset (Fin 5))) : (s.filter indep).card =
      ∑ t ∈ s, (if indep t then 1 else 0 : ℕ) := (Finset.sum_boole (R := ℕ) indep s).symm
  rw [filter_sum]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at edges
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  simpa +decide [and_assoc,and_left_comm,and_comm,indep, Nat.add_assoc, Finset.sum_insert, Finset.sum_singleton, H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 3 0, H.adj_comm 4 0, H.adj_comm 2 1, H.adj_comm 3 1, H.adj_comm 4 1, H.adj_comm 3 2, H.adj_comm 4 2, H.adj_comm 4 3] using edges
#print axioms five_vertex_independent_triples

/-- On ten vertices made up of five pairs of equal open neighborhoods,
six-neighbor rows of a triangle-free graph realize at most two patterns if
the induced graph has at least sixteen edges and internal degrees at most seven. -/
theorem paired_core_six_rows
    (ht : G.CliqueFree 3) (Z C : Finset V)
    (five : (Z.image (fun x => G.neighborFinset x)).card=5)
    (pair : ∀ z ∈ Z, (Z.filter (fun x => G.neighborFinset x=G.neighborFinset z)).card=2)
    (mass : 32 ≤ ∑ z ∈ Z, (G.neighborFinset z ∩ Z).card)
    (cap : ∀ z ∈ Z, (G.neighborFinset z ∩ Z).card ≤ 7)
    (six : ∀ c ∈ C, (G.neighborFinset c ∩ Z).card=6) :
    (C.image (fun c => G.neighborFinset c ∩ Z)).card ≤ 2 := by
  classical
  let N (x : V) := G.neighborFinset x
  let J := Z.image N
  let g : Fin 5 ≃ J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans five)).symm
  have witness (i : Fin 5) : ∃ z ∈ Z, N z=(g i).val := mem_image.mp (g i).property
  choose rep inside spec using witness
  let label (x : V) := if h : x ∈ Z then g.symm ⟨N x,mem_image_of_mem _ h⟩ else 0
  have label_iff (x) (hx : x ∈ Z) (i) : label x=i ↔ N x=N (rep i) := by
    simp only [label,dif_pos hx,spec]
    constructor
    · intro e
      exact congrArg Subtype.val ((g.apply_symm_apply _).symm.trans (congrArg g e))
    · intro e
      exact g.symm_apply_eq.mpr (Subtype.ext e)
  have fiber (i) : (Z.filter (fun x => label x=i)).card=2 := by
    rw [← pair (rep i) (inside i)]
    congr 1
    ext x
    simp only [mem_filter]
    exact and_congr_right fun hx => label_iff x hx i
  have sum_pairs (w : V → ℕ) (h : ∀ x ∈ Z, ∀ i, label x=i → w x=w (rep i)) :
      (∑ x ∈ Z, w x) = 2 * ∑ i, w (rep i) := by
    have grouped := sum_fiberwise_of_maps_to (s := Z) (t := univ) (g := label)
      (fun _ _ => mem_univ _) w
    rw [← grouped, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (fun x hx => h x (mem_filter.mp hx).1 i (mem_filter.mp hx).2),
      sum_const, Nat.nsmul_eq_mul, fiber]
  let row (v : V) := univ.filter (fun i : Fin 5 => G.Adj v (rep i))
  have same (v x : V) (hx : x ∈ Z) (i) (e : label x=i) :
      G.Adj v x ↔ G.Adj v (rep i) := by
    rw [G.adj_comm v x, G.adj_comm v (rep i), ← G.mem_neighborFinset, ← G.mem_neighborFinset]
    change v ∈ N x ↔ v ∈ N (rep i)
    rw [(label_iff x hx i).mp e]
  have rowcount (v : V) : (N v ∩ Z).card=2*(row v).card := by
    have folded := sum_pairs (fun x => if G.Adj v x then 1 else 0)
      (fun x hx i e => by rw [same v x hx i e])
    simp only [Finset.sum_boole,Nat.cast_id] at folded
    have fin : Z.filter (fun x => G.Adj v x)=N v ∩ Z := by ext x; simp [N,and_comm]
    simpa only [fin,row] using folded
  let H := G.comap rep
  have hdeg (i) : H.degree i=(row (rep i)).card := by
    rw [← H.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp [H,row]
  have folded := sum_pairs (fun z => (N z ∩ Z).card) (fun x hx i e => by rw [(label_iff x hx i).mp e])
  have dh : (∑ x ∈ Z, (N x ∩ Z).card) = 4 * ∑ i, H.degree i := by
    rw [folded]
    simp_rw [rowcount, ← hdeg]
    rw [← mul_sum]; omega
  have high : 8 ≤ ∑ i, H.degree i := by change 32 ≤ ∑ z ∈ Z, (N z ∩ Z).card at mass; omega
  have low (i) : H.degree i ≤ 3 := by
    have b := cap (rep i) (inside i)
    change (N (rep i) ∩ Z).card ≤ 7 at b
    rw [rowcount, ← hdeg] at b; omega
  have bound := five_vertex_independent_triples H high low
  let allowed := ((univ : Finset (Fin 5)).powersetCard 3).filter
      (fun s => ∀ i ∈ s, ∀ j ∈ s, ¬ H.Adj i j)
  have sub : C.image row ⊆ allowed := by
    intro s hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    have n := six v hv
    change (N v ∩ Z).card=6 at n
    rw [rowcount] at n
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,?_⟩
    intro i hi j hj edge
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,edge⟩)
  let lift (s : Finset (Fin 5)) := Z.filter (fun z => label z ∈ s)
  have lift_row (v) : lift (row v)=N v ∩ Z := by
    ext z
    simp only [lift,row,mem_filter,mem_univ,true_and,mem_inter]
    constructor
    · rintro ⟨hz,h⟩
      exact ⟨(G.mem_neighborFinset _ _).mpr ((same v z hz _ rfl).mpr h),hz⟩
    · rintro ⟨h,hz⟩
      exact ⟨hz,(same v z hz _ rfl).mp ((G.mem_neighborFinset _ _).mp h)⟩
  have eq : (C.image row).image lift=C.image (fun v => N v ∩ Z) := by simp [image_image,Function.comp_def,lift_row]
  change (C.image (fun v => N v ∩ Z)).card ≤ 2
  rw [← eq]
  exact card_image_le.trans ((card_le_card sub).trans bound)

#print axioms paired_core_six_rows

end FiveVertex

private theorem shared_row (ht : G.CliqueFree 3) (a b : V) (ab : a≠b)
    (others : ∀ x, x≠a → x≠b → G.degree x=8) (Z : Finset V)
    (zm : ∀ z, z ∈ Z ↔ z≠a ∧ z≠b ∧ z ∉ G.neighborFinset a ∧ z ∉ G.neighborFinset b) :
    ∀ c ∈ G.neighborFinset a ∩ G.neighborFinset b,
      G.neighborFinset c=insert a (insert b (G.neighborFinset c ∩ Z)) ∧
      (G.neighborFinset c ∩ Z).card=6 := by
  classical
  let N (v : V) := G.neighborFinset v
  let C := N a ∩ N b
  let S (v : V) := N v ∩ Z
  have alt {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  change ∀ x, x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b at zm
  have cext (c) (hc : c ∈ C) : N c=insert a (insert b (S c)) := by
    ext z
    constructor
    · intro h
      by_cases za : z=a
      · simp [za]
      by_cases zb : z=b
      · simp [zb]
      have away (v) (m : c ∈ N v) : z ∉ N v := fun n => independent_neighbors G ht v c z m n ((G.mem_neighborFinset _ _).mp h)
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_inter.mpr
        ⟨h,(zm z).mpr ⟨za,zb,away a (mem_inter.mp hc).1,away b (mem_inter.mp hc).2⟩⟩))))
    · intro h
      rcases mem_insert.mp h with e|m
      · exact e ▸ alt.mp (mem_inter.mp hc).1
      rcases mem_insert.mp m with e|m
      · exact e ▸ alt.mp (mem_inter.mp hc).2
      · exact (mem_inter.mp m).1
  have c6 (c) (hc : c ∈ C) : (S c).card=6 := by
    have degree := (G.card_neighborFinset_eq_degree c).trans (others c
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hc).1).ne.symm
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hc).2).ne.symm)
    change (N c).card=8 at degree
    have az : a ∉ S c := fun h => ((zm a).mp (mem_inter.mp h).2).1 rfl
    have bz : b ∉ S c := fun h => ((zm b).mp (mem_inter.mp h).2).2.1 rfl
    rw [cext c hc,card_insert_of_notMem (by simpa using And.intro ab az),
      card_insert_of_notMem bz] at degree
    omega
  exact fun c hc => ⟨cext c hc,c6 c hc⟩

private theorem complete_oriented_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (a b : V) (ab : a≠b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=4)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (full : ∀ p ∈ G.neighborFinset a \ G.neighborFinset b,
      ∀ q ∈ G.neighborFinset b \ G.neighborFinset a, G.Adj p q)
    (twins : ∀ p ∈ G.neighborFinset a \ G.neighborFinset b,
      ∀ t ∈ G.neighborFinset a \ G.neighborFinset b, G.neighborFinset p=G.neighborFinset t) :
    ∃ f : V → Bool, lossOn G univ f ≤ 34 := by
  classical
  by_contra ok
  have ht := sat.prop
  let N (x : V) := G.neighborFinset x
  let P := N a \ N b
  let Q := N b \ N a
  let C := N a ∩ N b
  let K : Finset V := {a,b}
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  let S (x : V) := N x ∩ Z
  obtain ⟨non,zsize,ps,qs,alpha,fiber,fourP,fourQ⟩ :=
    complete_geometry G ht order mass a b ab da db others count ok full
  change Z.card=10 at zsize
  change P.card=3 at ps
  change Q.card=3 at qs
  change ∀ z ∈ Z, 2 ≤ (Z.filter (fun x => N x=N z)).card at fiber
  change ∀ p ∈ P, (S p).card=4 at fourP
  change ∀ q ∈ Q, (S q).card=4 at fourQ
  have alt {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  have zm (x) : x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b := by simp [Z]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<P.card by omega)
  let A := S p
  let B := Z \ A
  let F (v : V) := Z.filter (fun x => N x=N v)
  have asize : A.card=4 := fourP p hp
  have bsize : B.card=6 := by
    change (Z \ (N p ∩ Z)).card=6
    rw [card_sdiff_of_subset inter_subset_right, zsize, fourP p hp]
  have sq_sub (q) (hq : q ∈ Q) : S q ⊆ B := by
    intro z hz
    refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun za => ?_⟩
    exact independent_neighbors G ht p q z ((G.mem_neighborFinset _ _).mpr (full p hp q hq))
      (mem_inter.mp za).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)
  have edge : ∃ x ∈ B, ∃ y ∈ B, G.Adj x y := by
    by_contra! no
    have ip : IndependentIn G P := fun x hx y hy =>
      independent_neighbors G ht a x y (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
    have cross (x) (hx : x ∈ P) (y) (hy : y ∈ B) : ¬ G.Adj x y := by
      intro xy
      apply (mem_sdiff.mp hy).2
      refine mem_inter.mpr ⟨?_,(mem_sdiff.mp hy).1⟩
      rw [← (show N x=N p from twins x hx p hp)]
      exact (G.mem_neighborFinset _ _).mpr xy
    have dis : Disjoint P B := Finset.disjoint_left.mpr fun x hx h =>
      ((zm x).mp (mem_sdiff.mp h).1).2.2.1 (mem_sdiff.mp hx).1
    have large := alpha (P∪B) (independent_union G P B ip no cross)
    rw [card_union_of_disjoint dis,ps,bsize] at large
    omega
  obtain ⟨x,hx,y,hy,edge⟩ := edge
  have omitted (q) (hq : q ∈ Q) (v) (hv : v ∈ B) (miss : ¬G.Adj q v) :
      B \ S q = F v := by
    have vz := (mem_sdiff.mp hv).1
    have inc : F v ⊆ B \ S q := by
      intro t h
      obtain ⟨tz,eq⟩ := mem_filter.mp h
      have same (u) : t ∈ N u ↔ v ∈ N u := by rw [alt (x:=t),alt (x:=v),eq]
      have va : v ∉ N p := fun m => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨m,vz⟩)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨tz,fun c => va ((same p).mp (mem_inter.mp c).1)⟩,
        fun c => miss ((G.mem_neighborFinset _ _).mp ((same q).mp (mem_inter.mp c).1))⟩
    symm
    apply eq_of_subset_of_card_le inc
    rw [card_sdiff_of_subset (sq_sub q hq),bsize,fourQ q hq]
    exact fiber v vz
  have qrows (q) (hq : q ∈ Q) : S q=B \ F x ∨ S q=B \ F y := by
    have restore (v) (e : B \ S q=F v) : S q=B \ F v := by
      rw [← e]; ext z; simp only [mem_sdiff]; constructor
      · intro m; exact ⟨sq_sub q hq m,fun h => h.2 m⟩
      · tauto
    by_cases ex : G.Adj q x
    · have ey : ¬G.Adj q y := fun ey => independent_neighbors G ht q x y
          ((G.mem_neighborFinset _ _).mpr ex) ((G.mem_neighborFinset _ _).mpr ey) edge
      exact Or.inr (restore y (omitted q hq y hy ey))
    · exact Or.inl (restore x (omitted q hq x hx ex))
  have qext (q) (hq : q ∈ Q) : N q=insert b (P ∪ S q) := by
    ext z
    constructor
    · intro h
      by_cases zb : z=b
      · exact mem_insert.mpr (Or.inl zb)
      have nb : z ∉ N b := fun m => independent_neighbors G ht b q z (mem_sdiff.mp hq).1 m ((G.mem_neighborFinset _ _).mp h)
      by_cases na : z ∈ N a
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨na,nb⟩))))
      have za : z≠a := fun e => (mem_sdiff.mp hq).2 (alt.mp (e ▸ h))
      exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (mem_inter.mpr ⟨h,(zm z).mpr ⟨za,zb,na,nb⟩⟩))))
    · intro h
      rcases mem_insert.mp h with e|m
      · exact e ▸ alt.mp (mem_sdiff.mp hq).1
      rcases mem_union.mp m with m|m
      · exact (G.mem_neighborFinset _ _).mpr (full z m q hq).symm
      · exact (mem_inter.mp m).1
  have qn : (Q.image N).card ≤ 2 := by
    let u := insert b (P ∪ (B \ F x))
    let v := insert b (P ∪ (B \ F y))
    have inc : Q.image N ⊆ {u,v} := by
      intro t h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      rw [qext q hq]
      rcases qrows q hq with e|e <;> rw [e] <;> simp [u,v]
    exact (card_le_card inc).trans (card_insert_le _ _ |>.trans (by simp))
  have pn : (P.image N).card ≤ 1 := Finset.card_le_one.mpr (by
    intro s hs t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact twins v hv w hw)
  have cext (c) (hc : c ∈ C) : N c=insert a (insert b (S c)) :=
    (shared_row G ht a b ab others Z zm c hc).1
  have c6 (c) (hc : c ∈ C) : (S c).card=6 := (shared_row G ht a b ab others Z zm c hc).2
  have image_c : C.image N ⊆ (C.image S).image (fun t => insert a (insert b t)) := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,mem_image_of_mem S hc,(cext c hc).symm⟩
  let J := Z.image N
  let weight (t : Finset V) := (Z.filter (fun v => N v=t)).card
  have minw (t) (tm : t ∈ J) : 2 ≤ weight t := by obtain ⟨z,zz,rfl⟩ := mem_image.mp tm; exact fiber z zz
  have total := sum_fiberwise_of_maps_to (s := Z) (t := J) (g := N)
    (fun x hx => mem_image_of_mem _ hx) (fun _ => (1:ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,zsize] at total
  change ∑ t ∈ J, weight t=10 at total
  have minsum := sum_le_sum minw
  rw [sum_const,Nat.nsmul_eq_mul,total] at minsum
  have part : (((K∪P)∪Q)∪C)∪Z = univ := by ext z; simp [K,P,Q,C,Z]; tauto
  have cs := count
  change C.card=4 at cs
  have csbound : (C.image S).card ≤ 4 := card_image_le.trans cs.le
  have csall : (C.image N).card ≤ (C.image S).card := (card_le_card image_c).trans card_image_le
  have kn : (K.image N).card ≤ 2 := card_image_le.trans (by simp [K,ab])
  have fulltypes : (univ.image N).card ≤ (K.image N).card + (P.image N).card +
      (Q.image N).card + (C.image N).card + J.card := by
    rw [← part]
    simp only [image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)
  change 14 ≤ (univ.image N).card at types
  have five : J.card=5 := by omega
  have four : (C.image S).card=4 := by omega
  have pair (z) (zz : z ∈ Z) : (F z).card=2 := by
    have m : N z ∈ J := mem_image_of_mem _ zz
    have sum0 := sum_erase_add J weight m
    have low := sum_le_sum (s := J.erase (N z)) (fun t h => minw t (mem_of_mem_erase h))
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem m,five] at low
    rw [total] at sum0
    have q := minw _ m
    change weight (N z)=2; omega
  have small (z) (zz : z ∈ Z) : (S z).card ≤ 7 := by
    obtain ⟨za,zb,na,_⟩ := (zm z).mp zz
    obtain ⟨w,zw,aw⟩ := witness_of_nonedge G sat za
      (fun e => na ((G.mem_neighborFinset _ _).mpr e.symm))
    have inside : S z ⊆ (N z).erase w := by
      intro t h
      refine mem_erase.mpr ⟨?_,(mem_inter.mp h).1⟩
      intro eq
      exact ((zm t).mp (mem_inter.mp h).2).2.2.1 ((G.mem_neighborFinset _ _).mpr (eq ▸ aw))
    have le := card_le_card inside
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr zw),G.card_neighborFinset_eq_degree,others z za zb] at le
    exact le
  have inc (v) : (S v).card=∑ z ∈ Z, (if G.Adj v z then 1 else 0 : ℕ) := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext z
    simp [S,N,and_comm]
  have back (z) : (∑ v, (if G.Adj v z then 1 else 0 : ℕ))=G.degree z := by
    rw [sum_boole,Nat.cast_id,← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [G.adj_comm]
  have all : (∑ v, (S v).card)=80 := by
    simp_rw [inc]
    rw [sum_comm]
    simp_rw [back]
    rw [sum_congr rfl (fun z hz => others z ((zm z).mp hz).1 ((zm z).mp hz).2.1),
      sum_const,Nat.nsmul_eq_mul,zsize]
  let d (v : V) := (S v).card
  have unionBound (T U : Finset V) : (∑ v ∈ T∪U, d v) ≤ (∑ v ∈ T, d v)+(∑ v ∈ U, d v) := by
    have eq := sum_union_inter (s₁:=T) (s₂:=U) (f:=d)
    omega
  have kz (k) (hk : k ∈ K) : d k=0 := by
    have nil : S k=∅ := eq_empty_iff_forall_notMem.mpr fun z h => by
      have zz := (zm z).mp (mem_inter.mp h).2
      rcases (show k=a ∨ k=b by simpa [K] using hk) with rfl|rfl
      · exact zz.2.2.1 (mem_inter.mp h).1
      · exact zz.2.2.2 (mem_inter.mp h).1
    simp [d,nil]
  have mk : (∑ v ∈ K, d v)=0 := sum_eq_zero kz
  have mp : (∑ v ∈ P, d v)=12 := by rw [sum_congr rfl fourP,sum_const,Nat.nsmul_eq_mul,ps]
  have mq : (∑ v ∈ Q, d v)=12 := by rw [sum_congr rfl fourQ,sum_const,Nat.nsmul_eq_mul,qs]
  have mc : (∑ v ∈ C, d v)=24 := by rw [sum_congr rfl c6,sum_const,Nat.nsmul_eq_mul,cs]
  have u1 := unionBound K P
  have u2 := unionBound (K∪P) Q
  have u3 := unionBound ((K∪P)∪Q) C
  have u4 := unionBound (((K∪P)∪Q)∪C) Z
  rw [part] at u4
  change (∑ v, d v)=80 at all
  have inner : 32 ≤ ∑ v ∈ Z, d v := by omega
  have bound := paired_core_six_rows G ht Z C five pair inner small c6
  change (C.image S).card ≤ 2 at bound
  omega

/-- With at least fourteen distinct open neighborhoods, the four-common-neighbor
case of the 87-edge degree-seven/eight profile admits a seventeen-edge cut. -/
theorem four_common_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (a b : V) (ab : a≠b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=4)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ f : V → Bool, lossOn G univ f ≤ 34 := by
  obtain ok|full := four_common_complete_or_cut G sat order mass a b ab da db others count
  · exact ok
  rcases complete_triple_twins G sat.prop order mass a b ab da db others count full with ok|h|h
  · exact ok
  · exact complete_oriented_cut G sat order mass a b ab da db others count types full h
  · exact complete_oriented_cut G sat order mass b a ab.symm db da (fun x xb xa => others x xa xb)
      (by rwa [inter_comm]) types (fun q hq p hp => (full p hp q hq).symm) h

theorem cap_eight_three_common (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x ≤ 8)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      ∃ a b : V, a≠b ∧ G.degree a=7 ∧ G.degree b=7 ∧
        (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 3 ∧
        ∀ x, x≠a → x≠b → G.degree x=8 := by
  obtain ok|⟨a,b,ab,da,db,le,others⟩ := cap_eight_four_common G sat order mass cap types
  · exact Or.inl ok
  by_cases eq : (G.neighborFinset a ∩ G.neighborFinset b).card=4
  · exact Or.inl (four_common_cut G sat order mass a b ab da db others eq types)
  · exact Or.inr ⟨a,b,ab,da,db,by omega,others⟩

#print axioms four_common_cut
#print axioms cap_eight_three_common

private theorem incidence_swap (A B : Finset V) :
    (∑ x ∈ A, (G.neighborFinset x ∩ B).card) = ∑ y ∈ B, (G.neighborFinset y ∩ A).card := by
  classical
  have row (T : Finset V) (x) : (G.neighborFinset x ∩ T).card =
      ∑ y ∈ T, (if G.Adj x y then 1 else 0 : ℕ) := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext y
    simp [and_comm]
  simp_rw [row]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [G.adj_comm x y]

private theorem small_fiber_block (Z T : Finset V) (size : T.card≤3)
    (fiber : ∀ x ∈ T, 2 ≤ (Z.filter (fun y => G.neighborFinset y=G.neighborFinset x)).card)
    (closed : ∀ x ∈ T, ∀ y ∈ Z, G.neighborFinset y=G.neighborFinset x → y ∈ T) :
    ∀ x ∈ T, ∀ y ∈ T, G.neighborFinset x=G.neighborFinset y := by
  classical
  let F (x : V) := Z.filter (fun y => G.neighborFinset y=G.neighborFinset x)
  intro x hx y hy
  by_contra ne
  have sub (t) (ht : t ∈ T) : F t ⊆ T := fun z m => closed t ht z (mem_filter.mp m).1 (mem_filter.mp m).2
  have dis : Disjoint (F x) (F y) := disjoint_left.mpr fun z lx ly =>
    ne ((mem_filter.mp lx).2.symm.trans (mem_filter.mp ly).2)
  have le := card_le_card (union_subset (sub x hx) (sub y hy))
  rw [card_union_of_disjoint dis] at le
  have xx : 2 ≤ (F x).card := fiber x hx
  have yy : 2 ≤ (F y).card := fiber y hy
  omega

private theorem seven_cross_types (ht : G.CliqueFree 3) (a b : V) (Z : Finset V)
    (ziff : ∀ x, x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ G.neighborFinset a ∧ x ∉ G.neighborFinset b)
    (zsize : Z.card=9) :
    let N (x : V) := G.neighborFinset x
    let P := N a \ N b
    let Q := N b \ N a
    let r (x : V) := (N x ∩ Q).card
    let s (y : V) := (N y ∩ P).card
    P.card=4 → Q.card=4 →
    (∀ x ∈ P, 0 < r x) → (∀ y ∈ Q, 0 < s y) →
    (∀ x ∈ P, ∀ y ∈ Q, G.Adj x y → 5 ≤ r x + s y) →
    (∀ x ∈ P, (N x ∩ Z).card+r x=7) → (∀ y ∈ Q, (N y ∩ Z).card+s y=7) →
    (∑ x ∈ P, r x)=7 → (P.image N).card ≤ 2 := by
  classical
  let N (x : V) := G.neighborFinset x
  let P := N a \ N b
  let Q := N b \ N a
  let S (x : V) := N x ∩ Z
  let r (x : V) := (N x ∩ Q).card
  let s (y : V) := (N y ∩ P).card
  dsimp only
  intro ps qs rp sq rule left right total
  change P.card=4 at ps
  change Q.card=4 at qs
  change ∀ x ∈ P, 0 < r x at rp
  change ∀ y ∈ Q, 0 < s y at sq
  change (∑ x ∈ P, r x)=7 at total
  have totalQ : (∑ y ∈ Q, s y)=7 := (incidence_swap G Q P).trans total
  have leaf (T : Finset V) (d : V → ℕ) (sz : T.card=4) (pos : ∀ t ∈ T, 0<d t)
      (sum : (∑ t ∈ T, d t)=7) : ∃ t ∈ T, d t=1 := by
    by_contra! h
    have lower := sum_le_sum (s:=T) (f:=fun _ => 2) (g:=d) (fun t hh => by have := h t hh; have := pos t hh; omega)
    rw [sum_const,Nat.nsmul_eq_mul,sz,sum] at lower; omega
  obtain ⟨y,hy,one⟩ := leaf Q s qs sq totalQ
  obtain ⟨p,pp⟩ := card_pos.mp (show 0 < (N y ∩ P).card from sq y hy)
  obtain ⟨yp,hp⟩ := mem_inter.mp pp
  have xp := rule p hp y hy ((G.mem_neighborFinset _ _).mp yp).symm
  change 5 ≤ r p+s y at xp
  have full : r p=4 := by have ub : r p ≤ Q.card := card_le_card inter_subset_right; omega
  have all1 (x) (hx : x ∈ P.erase p) : r x=1 := by
    have eq := sum_erase_add P r hp
    rw [total,full] at eq
    have eq2 := sum_erase_add (P.erase p) r hx
    have lo := sum_le_sum (s:=(P.erase p).erase x) (f:=fun _ => 1) (g:=r) (fun t hh => rp t (mem_of_mem_erase (mem_of_mem_erase hh)))
    rw [sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem hx,card_erase_of_mem hp,ps] at lo
    have := rp x (mem_of_mem_erase hx)
    omega
  obtain ⟨x0,h0,o0⟩ := leaf P r ps rp total
  obtain ⟨q,qq⟩ := card_pos.mp (show 0 < (N x0 ∩ Q).card from rp x0 h0)
  obtain ⟨xq,hq⟩ := mem_inter.mp qq
  have rq := rule x0 h0 q hq ((G.mem_neighborFinset _ _).mp xq)
  change 5 ≤ r x0+s q at rq
  have sq4 : s q=4 := by have ub : s q ≤ P.card := card_le_card inter_subset_right; omega
  have colAll : N q ∩ P=P := eq_of_subset_of_card_le inter_subset_right (by change P.card ≤ s q; omega)
  have eqN (x) (hx : x ∈ P.erase p) : N x = insert a ({q} ∪ (Z \ S q)) := by
    have m := mem_of_mem_erase hx
    have xq := (G.mem_neighborFinset _ _).mp ((inter_eq_right.mp colAll) m)
    have oneRow : N x ∩ Q={q} := by
      symm; apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xq.symm,hq⟩))
      simpa [r] using (all1 x hx).le
    have row := left x m
    have col := right q hq
    change (S x).card+r x=7 at row
    change (S q).card+s q=7 at col
    have comp := complementary_rows G ht Z xq.symm (by change (S x).card+(S q).card=Z.card; have := all1 x hx; omega)
    have outer := exclusive_outside G ht Z a b x m ziff
    change N x \ Z=insert a (N x ∩ Q) at outer
    rw [oneRow] at outer
    have whole := sdiff_union_inter (N x) Z
    rw [outer,comp] at whole
    simpa [S,insert_union] using whole.symm
  have inc : P.image N ⊆ {N p, insert a ({q} ∪ (Z \ S q))} := by
    intro t hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    by_cases h : x=p
    · simp [h]
    · rw [eqN x (mem_erase.mpr ⟨h,hx⟩)]; simp
  exact (card_le_card inc).trans ((card_insert_le _ _).trans (by simp))

private theorem ten_cross_impossible (P Q : Finset V) (ps : P.card=4) (qs : Q.card=4)
    (rows : ∀ x ∈ P, (G.neighborFinset x ∩ Q).card=1 ∨ (G.neighborFinset x ∩ Q).card=4)
    (cols : ∀ x ∈ Q, (G.neighborFinset x ∩ P).card=1 ∨ (G.neighborFinset x ∩ P).card=4)
    (total : (∑ x ∈ P, (G.neighborFinset x ∩ Q).card)=10) : False := by
  classical
  let N (x : V) := G.neighborFinset x
  let r (x : V) := (N x ∩ Q).card
  let s (x : V) := (N x ∩ P).card
  change (∑ x ∈ P, r x)=10 at total
  have rev : (∑ y ∈ Q, s y)=10 := (incidence_swap G Q P).trans total
  have leaf : ∃ q ∈ Q, s q=1 := by
    by_contra! no
    have eq (q) (hq : q ∈ Q) : s q=4 := (cols q hq).resolve_left (no q hq)
    rw [sum_congr rfl eq,sum_const,Nat.nsmul_eq_mul,qs] at rev
    omega
  obtain ⟨q,hq,sq⟩ := leaf
  obtain ⟨p,single⟩ := card_eq_one.mp sq
  have hp : p ∈ P := (mem_inter.mp (single ▸ mem_singleton_self _)).2
  have other (x) (hx : x ∈ P.erase p) : r x=1 := by
    rcases rows x (mem_of_mem_erase hx) with one|high
    · exact one
    have eq : N x ∩ Q=Q := eq_of_subset_of_card_le inter_subset_right (by rw [qs]; exact high.ge)
    have adj := (G.mem_neighborFinset _ _).mp ((inter_eq_right.mp eq) hq)
    have xp : x ∈ N q ∩ P := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,mem_of_mem_erase hx⟩
    rw [single] at xp
    exact False.elim ((mem_erase.mp hx).1 (mem_singleton.mp xp))
  have eq := sum_erase_add P r hp
  rw [sum_congr rfl other,sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hp,ps,total] at eq
  have ub : r p ≤ 4 := (card_le_card inter_subset_right).trans qs.le
  omega

/-- Three common neighbors of the two degree-seven vertices suffice for the
seventeen-edge cut under the fourteen-neighborhood hypothesis. -/
theorem three_common_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (a b : V) (ab : a≠b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=3)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ f : V → Bool, lossOn G univ f ≤ 34 := by
  classical
  by_contra bad
  have ht := sat.prop
  let N (x : V) := G.neighborFinset x
  let P := N a \ N b
  let Q := N b \ N a
  let C := N a ∩ N b
  let K : Finset V := {a,b}
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  let S (v : V) := N v ∩ Z
  let r (x : V) := (N x ∩ Q).card
  let s (y : V) := (N y ∩ P).card
  let E := ∑ x ∈ P, r x
  have ec : (∑ y ∈ Q, s y)=E := incidence_swap G Q P
  have cs : C.card=3 := count
  obtain ⟨non,zs,left,right⟩ := sparse_geometry G ht order a b ab da db others (by decide : 0<3) count
  change Z.card=9 at zs
  change ∀ x ∈ P, (S x).card+r x=7 at left
  change ∀ y ∈ Q, (S y).card+s y=7 at right
  have zm (x) : x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b := by simp [Z]
  have alt {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  have sa : (N a).card=7 := (G.card_neighborFinset_eq_degree _).trans da
  have sb : (N b).card=7 := (G.card_neighborFinset_eq_degree _).trans db
  have ps : P.card=4 := by
    have h := card_sdiff_add_card_inter (N a) (N b)
    change P.card+C.card=(N a).card at h; omega
  have qs : Q.card=4 := by
    have h := card_sdiff_add_card_inter (N b) (N a)
    rw [inter_comm (N b) (N a)] at h
    change Q.card+C.card=(N b).card at h; omega
  have cap (x) : G.degree x ≤ 8 := by
    by_cases xa : x=a
    · rw [xa,da]; decide
    by_cases xb : x=b
    · rw [xb,db]; decide
    exact (others x xa xb).le
  have alpha := obstruction_independent_bound G order mass cap bad
  have fiber := clean_fiber G ht order a b da db others cap alpha Z zm
  change ∀ z ∈ Z, 2 ≤ (Z.filter (fun x => N x=N z)).card at fiber
  obtain ⟨lp,rq,compat⟩ := exclusive_profile G sat order mass a b ab non da db others bad
  have rp (x) (hx : x ∈ P) : 0<r x := by
    obtain ⟨y,hy,xy⟩ := lp x hx
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,hy⟩⟩
  have sq (y) (hy : y ∈ Q) : 0<s y := by
    obtain ⟨x,hx,xy⟩ := rq y hy
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,hx⟩⟩
  have rule (x) (hx : x ∈ P) (y) (hy : y ∈ Q) (xy : G.Adj x y) : 5≤r x+s y := by
    have z := (compat x hx y hy xy).1
    change 8≤r x+s y+C.card at z; omega
  have c6 (c) (hc : c ∈ C) : (S c).card=6 := (shared_row G ht a b ab others Z zm c hc).2
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<C.card by omega)
  let A := S c
  -- A common neighbor sees six of the nine clean vertices. The other three form one twin class.
  let D := Z \ A
  have asize : A.card=6 := c6 c hc
  have ds : D.card=3 := by
    change (Z \ (N c ∩ Z)).card=3
    rw [card_sdiff_of_subset inter_subset_right,zs,c6 c hc]
  have daz : D ⊆ Z := sdiff_subset
  have az : A ⊆ Z := inter_subset_right
  have relate {x y : V} (eq : N x=N y) (v) : x ∈ N v ↔ y ∈ N v := by rw [alt (x:=x),alt (x:=y),eq]
  have dclosed (x) (hx : x ∈ D) (y) (hy : y ∈ Z) (eq : N y=N x) : y ∈ D := by
    exact mem_sdiff.mpr ⟨hy,fun m => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(relate eq c).mp (mem_inter.mp m).1,daz hx⟩)⟩
  have dt (x) (hx : x ∈ D) (y) (hy : y ∈ D) : N x=N y :=
    small_fiber_block G Z D ds.le (fun z hz => fiber z (daz hz)) dclosed x hx y hy
  have id : IndependentIn G D := by
    intro x hx y hy e
    have m : y ∈ N x := (G.mem_neighborFinset _ _).mpr e
    rw [dt x hx y hy] at m
    exact G.loopless.irrefl y ((G.mem_neighborFinset _ _).mp m)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0<D.card by omega)
  let W := S d
  let k := W.card
  have wA : W ⊆ A := by
    intro z h
    by_contra no
    exact id d hd z (mem_sdiff.mpr ⟨(mem_inter.mp h).2,no⟩) ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have decZ : D ∪ A=Z := sdiff_union_of_subset az
  have dj : Disjoint D A := sdiff_disjoint
  have rowD (x) (hx : x ∈ D) : S x=W := by unfold S W; rw [dt x hx d hd]
  have rowA (x) (hx : x ∈ A) : S x=N x ∩ D := by
    ext z; constructor
    · intro h
      refine mem_inter.mpr ⟨(mem_inter.mp h).1,mem_sdiff.mpr ⟨(mem_inter.mp h).2,?_⟩⟩
      intro m
      exact independent_neighbors G ht c x z (mem_inter.mp hx).1 (mem_inter.mp m).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    · intro h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,daz (mem_inter.mp h).2⟩
  have innerD (x) (hx : x ∈ D) : N x ∩ A=W := by
    ext z
    rw [← rowD x hx]
    exact ⟨fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,az (mem_inter.mp h).2⟩,
      fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,wA (rowD x hx ▸ h)⟩⟩
  have innerA : (∑ x ∈ A, (S x).card)=3*k := by
    rw [sum_congr rfl (fun x hx => congrArg Finset.card (rowA x hx)),incidence_swap G A D,
      sum_congr rfl (fun x hx => congrArg Finset.card (innerD x hx)),sum_const,Nat.nsmul_eq_mul,ds]
  have inner : (∑ x ∈ Z, (S x).card)=6*k := by
    rw [← decZ,sum_union dj,sum_congr rfl (fun x hx => congrArg Finset.card (rowD x hx)),innerA,
      sum_const,Nat.nsmul_eq_mul,ds]
    change 3*k+3*k=6*k; omega
  have all : (∑ v, (S v).card)=72 := by
    change (∑ v, (G.neighborFinset v ∩ Z).card)=72
    rw [incidence_swap G univ Z]
    simp only [inter_univ,G.card_neighborFinset_eq_degree]
    rw [sum_congr rfl (fun z hz => others z ((zm z).mp hz).1 ((zm z).mp hz).2.1),sum_const,Nat.nsmul_eq_mul,zs]
  have sumsP := sum_congr (s₁:=P) rfl left
  have sumsQ := sum_congr (s₁:=Q) rfl right
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,ps] at sumsP
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,qs,ec] at sumsQ
  change (∑ x ∈ P, (S x).card)+E=4*7 at sumsP
  have part : (((K∪P)∪Q)∪C)∪Z=univ := by ext z; simp [K,P,Q,C,Z]; tauto
  have outside (x) (hx : x ∈ K) : x ∉ N a ∧ x ∉ N b := by
    have ba : ¬ G.Adj b a := fun h => non h.symm
    rcases (show x=a ∨ x=b by simpa [K] using hx) with e|e <;> rw [e] <;> simp [N,non,ba]
  have dis1 : Disjoint K P := disjoint_left.mpr fun x hk hp => (outside x hk).1 (mem_sdiff.mp hp).1
  have dis2 : Disjoint (K∪P) Q := disjoint_left.mpr fun x hx hq => (mem_union.mp hx).elim
    (fun h => (outside x h).2 (mem_sdiff.mp hq).1) (fun h => (mem_sdiff.mp hq).2 (mem_sdiff.mp h).1)
  have dis3 : Disjoint ((K∪P)∪Q) C := disjoint_left.mpr fun x hx hc => (mem_union.mp hx).elim
    (fun h => (mem_union.mp h).elim (fun hk => (outside x hk).1 (mem_inter.mp hc).1)
      (fun hp => (mem_sdiff.mp hp).2 (mem_inter.mp hc).2)) (fun hq => (mem_sdiff.mp hq).2 (mem_inter.mp hc).1)
  have dis4 : Disjoint (((K∪P)∪Q)∪C) Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    obtain ⟨xa,xb,na,nb⟩ := (zm x).mp hz
    simp [K,P,Q,C,xa,xb,na,nb] at hx
  have zeroK (x) (hx : x ∈ K) : (S x).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z h
    obtain ⟨_,_,na,nb⟩ := (zm z).mp (mem_inter.mp h).2
    rcases (show x=a ∨ x=b by simpa [K] using hx) with rfl|rfl
    · exact na (mem_inter.mp h).1
    · exact nb (mem_inter.mp h).1
  rw [← part,sum_union dis4,sum_union dis3,sum_union dis2,sum_union dis1,sum_eq_zero zeroK,
    sum_congr rfl c6,sum_const,Nat.nsmul_eq_mul,cs,inner] at all
  -- Count incidences between the nine clean vertices and each part of the graph.
  have equation : E=1+3*k := by omega
  have wclosed (x) (hx : x ∈ W) (y) (hy : y ∈ Z) (eq : N y=N x) : y ∈ W :=
    mem_inter.mpr ⟨(relate eq d).mpr (mem_inter.mp hx).1,hy⟩
  have minE := sum_le_sum (s:=P) (f:=fun _ => 1) (g:=r) rp
  rw [sum_const,Nat.nsmul_eq_mul,mul_one,ps] at minE
  change 4≤E at minE
  have kp : 0<k := by omega
  obtain ⟨w,hw⟩ := card_pos.mp kp
  have wsub : Z.filter (fun x => N x=N w) ⊆ W := fun x hx => wclosed w hw x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have lower : 2≤k := (fiber w (az (wA hw))).trans (card_le_card wsub)
  -- Four clean neighbors at the triple would force a missing two-by-two rectangle between P and Q.
  have upper : k≤3 := by
    by_contra! big
    have avoid (t) (tc : t ∈ C) : d ∉ N t := by
      intro adj
      have inc : W ⊆ Z \ S t := by
        intro v hv
        exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2,fun m => independent_neighbors G ht d t v
          (alt.mp adj) (mem_inter.mp hv).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
      have le := card_le_card inc
      rw [card_sdiff_of_subset (show S t ⊆ Z from inter_subset_right),zs,c6 t tc] at le
      change W.card>3 at big; omega
    have bound (v : V) (vdeg : (N v).card=7) (out : ∀ x ∈ D, x ∉ N v) : 2 ≤ (N d ∩ N v).card := by
      let T := N v \ N d
      have it : IndependentIn G T := fun x hx y hy => independent_neighbors G ht v x y (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
      have dij : Disjoint D T := disjoint_left.mpr fun x hx ht => out x hx (mem_sdiff.mp ht).1
      have h := alpha (D∪T) (independent_union G D T id it (fun x hx y hy edge => by
        apply (mem_sdiff.mp hy).2
        rw [← dt x hx d hd]
        exact (G.mem_neighborFinset _ _).mpr edge))
      rw [card_union_of_disjoint dij,ds] at h
      have e := card_sdiff_add_card_inter (N v) (N d)
      rw [inter_comm (N v) (N d),vdeg] at e
      change T.card+(N d ∩ N v).card=7 at e; omega
    let I := N d ∩ P
    let J := N d ∩ Q
    have cutA : N d ∩ N a=I := by
      ext x; constructor
      · intro h
        refine mem_inter.mpr ⟨(mem_inter.mp h).1,mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun nb => ?_⟩⟩
        exact avoid x (mem_inter.mpr ⟨(mem_inter.mp h).2,nb⟩) (alt.mp (mem_inter.mp h).1)
      · intro h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
    have cutB : N d ∩ N b=J := by
      ext x; constructor
      · intro h
        refine mem_inter.mpr ⟨(mem_inter.mp h).1,mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun na => ?_⟩⟩
        exact avoid x (mem_inter.mpr ⟨na,(mem_inter.mp h).2⟩) (alt.mp (mem_inter.mp h).1)
      · intro h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
    have il : 2≤I.card := cutA ▸ bound a sa (fun x hx => ((zm x).mp (daz hx)).2.2.1)
    have jl : 2≤J.card := cutB ▸ bound b sb (fun x hx => ((zm x).mp (daz hx)).2.2.2)
    have lrow (x) (hx : x ∈ I) : r x≤2 := by
      have inc : N x ∩ Q ⊆ Q \ J := fun t hh => mem_sdiff.mpr ⟨(mem_inter.mp hh).2,fun hj =>
        independent_neighbors G ht d x t (mem_inter.mp hx).1 (mem_inter.mp hj).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hh).1)⟩
      have le := card_le_card inc
      rw [card_sdiff_of_subset (show J ⊆ Q from inter_subset_right),qs] at le
      change r x ≤ 4-J.card at le; omega
    have split := sum_sdiff (f:=r) (show I ⊆ P from inter_subset_right)
    have bi := sum_le_sum lrow
    have bo := sum_le_sum (s:=P \ I) (f:=r) (g:=fun _ => 4) (fun x _ => (card_le_card inter_subset_right).trans qs.le)
    rw [sum_const,Nat.nsmul_eq_mul] at bi
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset (show I ⊆ P from inter_subset_right),ps] at bo
    change (∑ x ∈ P \ I,r x)+(∑ x ∈ I,r x)=E at split
    have ile : I.card≤4 := (card_le_card (show I ⊆ P from inter_subset_right)).trans ps.le
    omega
  -- At k=3 all clean neighborhoods are unions of triples. At k=2 there are just seven cross edges.
  by_cases three : k=3
  · let R := A \ W
    have rs : R.card=3 := by rw [show R=A\W from rfl,card_sdiff_of_subset wA,asize]; change 6-k=3; omega
    have rz : R ⊆ Z := fun _ hm => az (mem_sdiff.mp hm).1
    have rclosed (x) (hx : x ∈ R) (y) (hy : y ∈ Z) (eq : N y=N x) : y ∈ R := by
      refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨(relate eq c).mpr (mem_inter.mp (mem_sdiff.mp hx).1).1,hy⟩,?_⟩
      exact fun yw => (mem_sdiff.mp hx).2 (wclosed y yw x (rz hx) eq.symm)
    have wt := small_fiber_block G Z W three.le (fun x hx => fiber x (az (wA hx))) wclosed
    have rt := small_fiber_block G Z R rs.le (fun x hx => fiber x (rz hx)) rclosed
    have binary (T : Finset V) (size : T.card=3) (tw : ∀ x ∈ T, ∀ y ∈ T, N x=N y) (v) :
        3 ∣ (N v ∩ T).card := by
      by_cases empty : N v ∩ T=∅
      · simp [empty]
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
      have eq : N v ∩ T=T := inter_eq_right.mpr fun y hy =>
        (relate (tw y hy x (mem_inter.mp hx).2) v).mpr (mem_inter.mp hx).1
      rw [eq,size]
    have wholeW : R ∪ W=A := sdiff_union_of_subset wA
    have div3 (v) : 3 ∣ (S v).card := by
      have partition (L B : Finset V) (dis : Disjoint L B) : (N v ∩ (L∪B)).card =
          (N v ∩ L).card+(N v ∩ B).card := by
        rw [inter_union_distrib_left,card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]
      have g : (S v).card=(N v ∩ D).card+((N v ∩ R).card+(N v ∩ W).card) := by
        change (N v ∩ Z).card=_
        rw [← decZ,partition D A dj,← wholeW,partition R W sdiff_disjoint]
      rw [g]
      exact dvd_add (binary D ds dt v) (dvd_add (binary R rs rt v) (binary W three wt v))
    have digits (n m : ℕ) (sum : n+m=7) (range : m≤4) (pos : 0<m) (div : 3∣n) : m=1 ∨ m=4 := by omega
    exact ten_cross_impossible G P Q ps qs
      (fun v hv => digits _ _ (left v hv) ((card_le_card inter_subset_right).trans qs.le) (rp v hv) (div3 v))
      (fun v hv => digits _ _ (right v hv) ((card_le_card inter_subset_right).trans ps.le) (sq v hv) (div3 v))
      (show E=10 by omega)
  · have seven : E=7 := by omega
    have ptypes := seven_cross_types G ht a b Z zm zs ps qs rp sq rule left right seven
    have qtypes := seven_cross_types G ht b a Z (fun x => by rw [zm]; tauto) zs qs ps sq rp
      (fun q hq p hp e => by simpa [Nat.add_comm] using rule p hp q hq e.symm) right left (ec.trans seven)
    change (P.image N).card ≤ 2 at ptypes
    change (Q.image N).card ≤ 2 at qtypes
    let J := Z.image N
    have grouped := sum_fiberwise_of_maps_to (s:=Z) (t:=J) (g:=N) (fun x h => mem_image_of_mem _ h) (fun _ => (1:ℕ))
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one,zs] at grouped
    have min (t) (tm : t ∈ J) : 2 ≤ (Z.filter (fun x => N x=t)).card := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp tm; exact fiber x hx
    have small := sum_le_sum min
    rw [sum_const,Nat.nsmul_eq_mul,grouped] at small
    have kn : (K.image N).card ≤ 2 := card_image_le.trans (by simp [K,ab])
    have cn : (C.image N).card ≤ 3 := card_image_le.trans cs.le
    have t : (univ.image N).card ≤ (K.image N).card+(P.image N).card+(Q.image N).card+(C.image N).card+J.card := by
      rw [← part]; simp only [image_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)
    change 14 ≤ (univ.image N).card at types
    omega

/-- At 87 edges and maximum degree eight, an obstruction to the
seventeen-edge cut has a deficient pair with at most two common neighbors. -/
theorem cap_eight_two_common (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x ≤ 8)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      ∃ a b : V, a≠b ∧ G.degree a=7 ∧ G.degree b=7 ∧
        (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2 ∧
        ∀ x, x≠a → x≠b → G.degree x=8 := by
  obtain ok|⟨a,b,ab,da,db,le,others⟩ := cap_eight_three_common G sat order mass cap types
  · exact Or.inl ok
  by_cases eq : (G.neighborFinset a ∩ G.neighborFinset b).card=3
  · exact Or.inl (three_common_cut G sat order mass a b ab da db others eq types)
  · exact Or.inr ⟨a,b,ab,da,db,by omega,others⟩

#print axioms three_common_cut
#print axioms cap_eight_two_common

/-- Between the two exclusive sets, saturation forces adjacency whenever
the two clean neighborhoods are disjoint. -/
theorem exclusive_iff_disjoint (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (a b p q : V) (hp : p ∈ G.neighborFinset a \ G.neighborFinset b)
    (hq : q ∈ G.neighborFinset b \ G.neighborFinset a) :
    let N (x : V) := G.neighborFinset x
    let Z := (insert a (insert b (N a ∪ N b)))ᶜ
    G.Adj p q ↔ Disjoint (N p ∩ Z) (N q ∩ Z) := by
  classical
  let N (x : V) := G.neighborFinset x
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  change G.Adj p q ↔ Disjoint (N p ∩ Z) (N q ∩ Z)
  have flip {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun z l r => independent_neighbors G sat.prop p q z
      ((G.mem_neighborFinset _ _).mpr h) (mem_inter.mp l).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp r).1)
  · intro dis
    by_contra no
    have pq : p≠q := fun e => (mem_sdiff.mp hq).2 (e ▸ (mem_sdiff.mp hp).1)
    obtain ⟨z,pz,qz⟩ := witness_of_nonedge G sat pq no
    have za : z≠a := fun e => (mem_sdiff.mp hq).2 ((G.mem_neighborFinset _ _).mpr (e ▸ qz.symm))
    have zb : z≠b := fun e => (mem_sdiff.mp hp).2 ((G.mem_neighborFinset _ _).mpr (e ▸ pz.symm))
    have na : z ∉ N a := fun h => independent_neighbors G sat.prop a p z (mem_sdiff.mp hp).1 h pz
    have nb : z ∉ N b := fun h => independent_neighbors G sat.prop b q z (mem_sdiff.mp hq).1 h qz
    have zz : z ∈ Z := by simp [Z,za,zb,na,nb]
    exact Finset.disjoint_left.mp dis (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pz,zz⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qz,zz⟩)

omit [Fintype V] in
private theorem odd_total_full (P : Finset V) (r : V → ℕ)
    (total : (∑ x ∈ P, r x)=15)
    (values : ∀ x ∈ P, r x=1 ∨ r x=2 ∨ r x=4 ∨ r x=5) :
    ∃ x ∈ P, r x=1 ∨ r x=5 := by
  classical
  by_contra! no
  have even (x) (hx : x ∈ P) : 2 ∣ r x := by
    have h := values x hx
    have hn := no x hx
    omega
  have h := Finset.dvd_sum even
  rw [total] at h
  omega

omit [Fintype V] in
private theorem no_one_four_total (T : Finset V) (f : V → ℕ) (size : T.card=5)
    (total : (∑ x ∈ T, f x)=15) (values : ∀ x ∈ T, f x=1 ∨ f x=4) : False := by
  classical
  have eq (x) (hx : x ∈ T) : f x=1+3*(if f x=4 then 1 else 0) := by
    rcases values x hx with e|e <;> simp [e]
  rw [sum_congr rfl eq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,size,← mul_sum] at total
  omega

#print axioms exclusive_iff_disjoint

private noncomputable def incidences (T U : Finset V) : ℕ :=
  ∑ x ∈ T, (G.neighborFinset x ∩ U).card

private theorem loss_two_sides (L R : Finset V) (apart : Disjoint L R) :
    lossOn G (L∪R) (fun x => decide (x ∈ L)) = incidences G L L+incidences G R R := by
  classical
  let cost (x y : V) : ℕ := if G.Adj x y ∧ (decide (x∈L) : Bool)=decide (y∈L) then 1 else 0
  have row (T : Finset V) (x) : (∑ y ∈ T, if G.Adj x y then 1 else 0 : ℕ)=(G.neighborFinset x ∩ T).card := by
    rw [sum_boole,Nat.cast_id]
    congr 1; ext y; simp [and_comm]
  have left (x) (hx : x ∈ L) : (∑ y ∈ L∪R,cost x y)=(G.neighborFinset x ∩ L).card := by
    rw [sum_union apart,← row]
    have eq := sum_congr (s₁:=L) rfl (fun y hy => show cost x y=(if G.Adj x y then 1 else 0) by simp [cost,hx,hy])
    rw [eq,sum_eq_zero (s:=R) (fun y hy => by simp [cost,hx,Finset.disjoint_right.mp apart hy])]
    omega
  have right (x) (hx : x ∈ R) : (∑ y ∈ L∪R,cost x y)=(G.neighborFinset x ∩ R).card := by
    have nx := Finset.disjoint_right.mp apart hx
    rw [sum_union apart,← row,sum_eq_zero (fun y (hy : y∈L) => by simp [cost,nx,hy]),zero_add]
    exact sum_congr rfl fun y hy => by simp [cost,nx,Finset.disjoint_right.mp apart hy]
  change (∑ x ∈ L∪R, ∑ y ∈ L∪R,cost x y)=_
  rw [sum_union apart,sum_congr rfl left,sum_congr rfl right]
  rfl

private theorem side_cost (A B : Finset V) (ab : Disjoint A B)
    (ia : IndependentIn G A) (ib : IndependentIn G B) :
    incidences G (A∪B) (A∪B)=2*incidences G A B := by
  classical
  have self (T : Finset V) (ind : IndependentIn G T) (x) (hx : x ∈ T) : G.neighborFinset x ∩ T=∅ :=
    eq_empty_iff_forall_notMem.mpr fun y h => ind x hx y (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have left (x) (hx : x ∈ A) : (G.neighborFinset x ∩ (A∪B)).card=(G.neighborFinset x ∩ B).card := by
    rw [inter_union_distrib_left,self A ia x hx,empty_union]
  have right (x) (hx : x ∈ B) : (G.neighborFinset x ∩ (A∪B)).card=(G.neighborFinset x ∩ A).card := by
    rw [inter_union_distrib_left,self B ib x hx,union_empty]
  unfold incidences
  rw [sum_union ab,sum_congr rfl left,sum_congr rfl right,incidence_swap G B A]
  omega

set_option maxHeartbeats 1200000 in
private theorem middles_cut (ht : G.CliqueFree 3) (a b : V) (ab : a≠b)
    (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (non : ¬ G.Adj a b) (count : (G.neighborFinset a ∩ G.neighborFinset b).card=2) :
    let N (x : V) := G.neighborFinset x
    let P := N a \ N b
    let Q := N b \ N a
    let Z := (insert a (insert b (N a ∪ N b)))ᶜ
    let S (x : V) := N x ∩ Z
    ∀ p ∈ P, ∀ q ∈ Q, ∀ i ∈ P, ∀ j ∈ Q,
    P.card=5 → Q.card=5 → Z.card=8 → G.Adj p q →
    (N p ∩ Q).card=3 → (N q ∩ P).card=3 →
    (S p).card=4 → (S q).card=4 → (S i).card=2 → (S j).card=2 →
    (∀ x ∈ P, G.Adj x j) → (∀ y ∈ Q, G.Adj i y) →
    ∃ f : V → Bool, lossOn G univ f ≤ 32 := by
  classical
  let N (x : V) := G.neighborFinset x
  let P := N a \ N b
  let Q := N b \ N a
  let C := N a ∩ N b
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  let S (x : V) := N x ∩ Z
  dsimp only
  intro p hp q hq i hi j hj ps qs zs pq pr qr up vq si sj fj fi
  let U := S p
  let W := S q
  change P.card=5 at ps
  change Q.card=5 at qs
  change Z.card=8 at zs
  change U.card=4 at up
  change W.card=4 at vq
  have sep (x y) (e : G.Adj x y) : Disjoint (S x) (S y) :=
    Finset.disjoint_left.mpr fun z h m => independent_neighbors G ht x y z ((G.mem_neighborFinset _ _).mpr e)
      (mem_inter.mp h).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have uw : Disjoint U W := sep p q pq
  have cover : U∪W=Z := eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    (by rw [card_union_of_disjoint uw,up,vq,zs])
  have comp (X Y T : Finset V) (cov : X∪Y=Z) (ss : T ⊆ Z) (dis : Disjoint X T) : T ⊆ Y := by
    intro z hz
    have m := ss hz
    rw [← cov] at m
    exact (mem_union.mp m).resolve_left (Finset.disjoint_right.mp dis hz)
  have budget (T L : Finset V) (u v t : V) (ts : T.card=5) (ls : L.card=4)
      (sz : (S v).card=2) (sub : S v ⊆ L) (lZ : L ⊆ Z) (row : L=S u)
      (num : (N u ∩ T).card=3) (full : ∀ x ∈ T, G.Adj x v) (fresh : t ∉ T)
      (away : ∀ z ∈ L, z ∉ N t) : incidences G (insert t T) L ≤ 4 := by
    have val (x) (hx : x ∈ T) : (N x ∩ L).card ≤ 2 := by
      have inc : N x ∩ L ⊆ L \ S v := fun z h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,
        Finset.disjoint_left.mp (sep x v (full x hx)) (mem_inter.mpr ⟨(mem_inter.mp h).1,lZ (mem_inter.mp h).2⟩)⟩
      have le := card_le_card inc
      rw [card_sdiff_of_subset sub,ls,sz] at le; exact le
    have zero (x) (hx : x ∈ T∩N u) : N x ∩ L=∅ := eq_empty_iff_forall_notMem.mpr fun z h =>
      Finset.disjoint_left.mp (sep x u ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).2).symm)
        (mem_inter.mpr ⟨(mem_inter.mp h).1,lZ (mem_inter.mp h).2⟩) (row ▸ (mem_inter.mp h).2)
    have split := sum_sdiff (f:=fun x => (N x ∩ L).card) (show T ∩ N u ⊆ T from inter_subset_left)
    have outside : T \ (T ∩ N u)=T \ N u := by ext x; simp
    have wt := sum_le_sum (s:=T \ N u) (f:=fun x => (N x ∩ L).card) (g:=fun _ => 2) (fun x h => val x (mem_sdiff.mp h).1)
    have nk := card_sdiff_add_card_inter T (N u)
    rw [inter_comm T (N u),num,ts] at nk
    rw [outside,sum_eq_zero (s:=T∩N u) (fun x hx => by rw [zero x hx,card_empty])] at split
    rw [sum_const,Nat.nsmul_eq_mul] at wt
    have empty : N t ∩ L=∅ := eq_empty_iff_forall_notMem.mpr fun z h => away z (mem_inter.mp h).2 (mem_inter.mp h).1
    change (∑ x ∈ insert t T,(N x ∩ L).card)≤4
    rw [sum_insert fresh,empty,card_empty]; omega
  have zm (z) : z ∈ Z ↔ z≠a ∧ z≠b ∧ z ∉ N a ∧ z ∉ N b := by simp [Z]
  have sju := sep p j (fj p hp)
  have siw := sep q i (fi q hq).symm
  have bP : b ∉ P := fun h => non ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
  have aQ : a ∉ Q := fun h => non ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1).symm
  have cost1 := budget P W q j b ps vq sj (comp U W (S j) cover inter_subset_right sju)
    inter_subset_right rfl qr fj bP (fun z h => ((zm z).mp (mem_inter.mp h).2).2.2.2)
  have cost2 := budget Q U p i a qs up si (comp W U (S i) (by rwa [union_comm]) inter_subset_right siw)
    inter_subset_right rfl pr (fun y h => (fi y h).symm) aQ (fun z h => ((zm z).mp (mem_inter.mp h).2).2.2.1)
  let L := insert b P ∪ W
  let R := insert a Q ∪ U
  have iw (v) : IndependentIn G (S v) := fun x hx y hy => independent_neighbors G ht v x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have lifted (v t : V) : IndependentIn G (insert t (N v \ N t)) := by
    intro x hx y hy
    rcases mem_insert.mp hx with e|m <;> rcases mem_insert.mp hy with f|n
    · subst x; subst y; exact G.loopless.irrefl _
    · subst x; exact fun h => (mem_sdiff.mp n).2 ((G.mem_neighborFinset _ _).mpr h)
    · subst y; exact fun h => (mem_sdiff.mp m).2 ((G.mem_neighborFinset _ _).mpr h.symm)
    · exact independent_neighbors G ht v x y (mem_sdiff.mp m).1 (mem_sdiff.mp n).1
  have leftDis : Disjoint (insert b P) W := Finset.disjoint_left.mpr (by
    intro x hx h; have z := (zm x).mp (mem_inter.mp h).2
    rcases mem_insert.mp hx with e|m
    · exact z.2.1 e
    · exact z.2.2.1 (mem_sdiff.mp m).1)
  have rightDis : Disjoint (insert a Q) U := Finset.disjoint_left.mpr (by
    intro x hx h; have z := (zm x).mp (mem_inter.mp h).2
    rcases mem_insert.mp hx with e|m
    · exact z.1 e
    · exact z.2.2.2 (mem_sdiff.mp m).1)
  have lr : Disjoint L R := Finset.disjoint_left.mpr (by
    intro x hx hr
    rcases mem_union.mp hx with l|w <;> rcases mem_union.mp hr with r|u
    · rcases mem_insert.mp l with e|p <;> rcases mem_insert.mp r with f|q
      · exact ab (f.symm.trans e)
      · exact ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp q).1).ne (e.symm)
      · exact ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp p).1).ne (f.symm)
      · exact (mem_sdiff.mp q).2 (mem_sdiff.mp p).1
    · exact Finset.disjoint_left.mp (show Disjoint (insert b P) U from
        Finset.disjoint_left.mpr (fun x h z => (mem_insert.mp h).elim ((zm x).mp (mem_inter.mp z).2).2.1
          (fun hp => ((zm x).mp (mem_inter.mp z).2).2.2.1 (mem_sdiff.mp hp).1))) l u
    · exact (mem_insert.mp r).elim ((zm x).mp (mem_inter.mp w).2).1
        (fun h => ((zm x).mp (mem_inter.mp w).2).2.2.2 (mem_sdiff.mp h).1)
    · exact Finset.disjoint_right.mp uw w u)
  have total : (L∪R)∪C=univ := by
    ext x
    have cov : x ∈ U ∨ x ∈ W ↔ x ∈ Z := by rw [← mem_union,cover]
    simp only [L,R,P,Q,C,mem_union,mem_insert,mem_sdiff,mem_inter,mem_univ,iff_true]
    have h := zm x
    clear * - cov h
    tauto
  have apart : Disjoint (L∪R) C := Finset.disjoint_left.mpr (by
    intro x h m
    obtain ⟨ma,mb⟩ := mem_inter.mp m
    rcases mem_union.mp h with l|r
    · rcases mem_union.mp l with h|z
      · rcases mem_insert.mp h with e|hp
        · exact ((G.mem_neighborFinset _ _).mp mb).ne e.symm
        · exact (mem_sdiff.mp hp).2 mb
      · exact ((zm x).mp (mem_inter.mp z).2).2.2.1 ma
    · rcases mem_union.mp r with h|z
      · rcases mem_insert.mp h with e|hq
        · exact ((G.mem_neighborFinset _ _).mp ma).ne e.symm
        · exact (mem_sdiff.mp hq).2 ma
      · exact ((zm x).mp (mem_inter.mp z).2).2.2.2 mb)
  obtain ⟨f,le⟩ := extend_cut G (L∪R) C (fun x => decide (x∈L)) apart
  have dl : incidences G L L=2*incidences G (insert b P) W := side_cost G _ _ leftDis (lifted a b) (iw q)
  have dr : incidences G R R=2*incidences G (insert a Q) U := side_cost G _ _ rightDis (lifted b a) (iw p)
  have degree (x) (hx : x ∈ C) : 2*(G.degree x/2)=8 := by
    rw [others x ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1).ne.symm
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).2).ne.symm]
  rw [total,loss_two_sides G L R lr,dl,dr,sum_congr rfl degree,sum_const,Nat.nsmul_eq_mul,show C.card=2 from count] at le
  exact ⟨f,by omega⟩

omit [Fintype V] in
private theorem degree_counts (T : Finset V) (f : V → ℕ) (size : T.card=5)
    (spec : ∀ x ∈ T, f x=1 ∨ f x=3 ∨ f x=5) :
    let n (d : ℕ) := (T.filter (fun x => f x=d)).card
    n 1+n 3+n 5=5 ∧ n 1+3*n 3+5*n 5=∑ x ∈ T,f x := by
  classical
  let flag (d : ℕ) (x : V) : ℕ := if f x=d then 1 else 0
  have count (d) : (∑ x ∈ T, flag d x)=(T.filter (fun x => f x=d)).card := by simp [flag]
  have a (x) (hx : x ∈ T) : flag 1 x+flag 3 x+flag 5 x=1 := by rcases spec x hx with e|e|e <;> simp [flag,e]
  have b (x) (hx : x ∈ T) : flag 1 x+3*flag 3 x+5*flag 5 x=f x := by rcases spec x hx with e|e|e <;> simp [flag,e]
  have u := sum_congr rfl a
  have v := sum_congr rfl b
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,size,count] at u
  simp only [sum_add_distrib,← mul_sum,count] at v
  exact ⟨u,v⟩

/-- Pairwise distinct closed two-sets in a set B use two vertices each. -/
private theorem two_sets_bound (Z B : Finset V) (family : Finset (Finset V))
    (inside : B ⊆ Z) (fiber : ∀ z ∈ Z, 2 ≤ (Z.filter (fun x => G.neighborFinset x=G.neighborFinset z)).card)
    (sub : ∀ t ∈ family, t ⊆ B) (two : ∀ t ∈ family, t.card=2)
    (closed : ∀ t ∈ family, ∀ z ∈ t, ∀ x ∈ Z, G.neighborFinset x=G.neighborFinset z → x ∈ t) :
    2*family.card≤B.card := by
  classical
  have sep : (family : Set (Finset V)).PairwiseDisjoint id := by
    intro t ht u hu ne
    apply Finset.disjoint_left.mpr
    intro z zt zu
    let F := Z.filter (fun x => G.neighborFinset x=G.neighborFinset z)
    have le : 2≤F.card := fiber z (inside (sub t ht zt))
    have eq (w) (hw : w ∈ family) (zw : z ∈ w) : F=w := eq_of_subset_of_card_le
      (fun x h => closed w hw z zw x (mem_filter.mp h).1 (mem_filter.mp h).2) (by rw [two w hw]; exact le)
    exact ne ((eq t ht zt).symm.trans (eq u hu zu))
  have inc : family.biUnion id ⊆ B := by
    intro x m; obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m; exact sub t ht xt
  have h := card_le_card inc
  rw [card_biUnion sep] at h
  change (∑ t ∈ family,t.card)≤B.card at h
  rw [sum_congr rfl two,sum_const,Nat.nsmul_eq_mul] at h
  omega

private theorem no_middle_row_types (P Q Z : Finset V) (r s : V → ℕ) (S : V → Finset V)
    (zs : Z.card=8) (sub : ∀ x, S x ⊆ Z)
    (fiber : ∀ z ∈ Z, 2 ≤ (Z.filter (fun x => G.neighborFinset x=G.neighborFinset z)).card)
    (same : ∀ x ∈ Z, ∀ y ∈ Z, G.neighborFinset x=G.neighborFinset y → ∀ v, x ∈ S v ↔ y ∈ S v)
    (pr : ∀ p ∈ P, (S p).card+r p=7) (qs : ∀ q ∈ Q, (S q).card+s q=7)
    (pVals : ∀ p ∈ P, r p=1 ∨ r p=5) (qVals : ∀ q ∈ Q, s q=3 ∨ s q=5)
    (pf : (P.filter (fun x => r x=5)).card=3) (qf : (Q.filter (fun x => s x=5)).card=1)
    (avoid : ∀ x ∈ P, ∀ y ∈ Q, r x=5 ∨ s y=5 → Disjoint (S x) (S y)) :
    (P.image S).card+(Q.image S).card≤6 := by
  classical
  let F := P.filter (fun x => r x=5)
  let M := Q.filter (fun x => s x=3)
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < (Q.filter (fun x => s x=5)).card by omega)
  obtain ⟨jq,sj⟩ := mem_filter.mp mj
  have single := card_le_one.mp qf.le
  have pj := qs j jq
  have sizeJ : (S j).card=2 := by omega
  have inclP : P.image S ⊆ insert (Z \ S j) (F.image S) := by
    intro t m; obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    rcases pVals x hx with l|f
    · have z := pr x hx
      have inc : S x ⊆ Z \ S j := fun v h => mem_sdiff.mpr ⟨sub x h,Finset.disjoint_left.mp (avoid x hx j jq (Or.inr sj)) h⟩
      have eq := eq_of_subset_of_card_le inc (by rw [card_sdiff_of_subset (sub j),zs,sizeJ]; omega)
      exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hx,f⟩))
  have inclQ : Q.image S ⊆ insert (S j) (M.image S) := by
    intro t m; obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    rcases qVals x hx with mid|high
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hx,mid⟩))
    · exact mem_insert.mpr (Or.inl (congrArg S (single x (mem_filter.mpr ⟨hx,high⟩) j mj)))
  have pbound := (card_le_card inclP).trans (card_insert_le _ _)
  have qbound := (card_le_card inclQ).trans (card_insert_le _ _)
  obtain ⟨i,mi⟩ := card_pos.mp (show 0<F.card from pf ▸ (by decide : 0<3))
  have ip := (mem_filter.mp mi).1
  have ri := (mem_filter.mp mi).2
  have isize : (S i).card=2 := by have h := pr i ip; omega
  let B := Z \ S i
  have bs : B.card=6 := by change (Z \ S i).card=6; rw [card_sdiff_of_subset (sub i),zs,isize]
  have subB (x) (hx : x ∈ Q) : S x ⊆ B := fun y m =>
    mem_sdiff.mpr ⟨sub x m,Finset.disjoint_right.mp (avoid i ip x hx (Or.inl ri)) m⟩
  have sz (x) (hx : x ∈ M) : (S x).card=4 := by
    obtain ⟨h,m⟩ := mem_filter.mp hx; have u := qs x h; omega
  by_cases one : (F.image S).card≤1
  · let omitRow (x : V) := B \ S x
    let family := M.image omitRow
    have bound := two_sets_bound G Z B family sdiff_subset fiber
      (by intro t h; obtain ⟨_,_,rfl⟩ := mem_image.mp h; exact sdiff_subset)
      (by intro t h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h; change (B \ S x).card=2
          rw [card_sdiff_of_subset (subB x (mem_filter.mp hx).1),bs,sz x hx])
      (by intro t ht z hz y hy eq
          obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
          obtain ⟨zb,no⟩ := mem_sdiff.mp hz
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,fun m => (mem_sdiff.mp zb).2 ((same y hy z (mem_sdiff.mp zb).1 eq i).mp m)⟩,
            fun m => no ((same y hy z (mem_sdiff.mp zb).1 eq x).mp m)⟩)
    have inc : M.image S ⊆ family.image (fun t => B \ t) := by
      intro t m; obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      refine mem_image.mpr ⟨_,mem_image_of_mem omitRow hx,?_⟩
      ext z; simp only [omitRow,mem_sdiff]
      have h := subB x (mem_filter.mp hx).1
      constructor
      · tauto
      · exact fun h' => ⟨h h',fun v => v.2 h'⟩
    have le := (card_le_card inc).trans card_image_le
    omega
  · obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1<(F.image S).card by omega)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have two (t) (ht : t ∈ F) : (S t).card=2 := by
      obtain ⟨h,f⟩ := mem_filter.mp ht; have u := pr t h; omega
    have dis : Disjoint (S x) (S y) := by
      apply Finset.disjoint_left.mpr
      intro z zx zy
      let T := Z.filter (fun t => G.neighborFinset t=G.neighborFinset z)
      have lo : 2≤T.card := fiber z (sub x zx)
      have eq (t) (ht : t ∈ F) (zt : z ∈ S t) : T=S t := eq_of_subset_of_card_le
        (fun w m => (same w (mem_filter.mp m).1 z (sub t zt) (mem_filter.mp m).2 t).mpr zt) (by rw [two t ht]; exact lo)
      exact ne ((eq x hx zx).symm.trans (eq y hy zy))
    have pair := card_union_of_disjoint dis
    rw [two x hx,two y hy] at pair
    have only (t) (ht : t ∈ M) : S t=Z \ (S x ∪ S y) := by
      have inc : S t ⊆ Z \ (S x ∪ S y) := fun z h => mem_sdiff.mpr ⟨sub t h,fun m =>
        (mem_union.mp m).elim
          (fun zx => Finset.disjoint_left.mp (avoid x (mem_filter.mp hx).1 t (mem_filter.mp ht).1 (Or.inl (mem_filter.mp hx).2)) zx h)
          (fun zy => Finset.disjoint_left.mp (avoid y (mem_filter.mp hy).1 t (mem_filter.mp ht).1 (Or.inl (mem_filter.mp hy).2)) zy h)⟩
      exact eq_of_subset_of_card_le inc (by rw [card_sdiff_of_subset (union_subset (sub x) (sub y)),zs,pair,sz t ht])
    have mBound : (M.image S).card≤1 := Finset.card_le_one.mpr (by
      intro v hv w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      exact (only i hi).trans (only j hj).symm)
    have fBound : (F.image S).card≤3 := card_image_le.trans pf.le
    omega

set_option maxHeartbeats 2400000 in
/-- If the seventeen-edge cut fails at overlap two, each omitted clean pair
sees four clean vertices, the exclusive sets have seventeen edges between them, and at most thirteen neighborhood types occur. -/
theorem two_common_obstruction (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (a b : V) (ab : a≠b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=2) :
    let N (x : V) := G.neighborFinset x
    let Z := (insert a (insert b (N a ∪ N b)))ᶜ
    let E := ∑ x ∈ N a \ N b, (N x ∩ (N b \ N a)).card
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      ∀ c ∈ N a ∩ N b, ∀ d ∈ Z \ (N c ∩ Z),
        let k := (N d ∩ Z).card
        k=4 ∧ E=17 ∧ (univ.image N).card≤13 := by
  classical
  dsimp only
  by_cases bad : ∃ f : V → Bool, lossOn G univ f ≤ 34
  · exact Or.inl bad
  right
  intro c hc d hd
  have ht := sat.prop
  let N (x : V) := G.neighborFinset x
  let P := N a \ N b
  let Q := N b \ N a
  let C := N a ∩ N b
  let K : Finset V := {a,b}
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  let S (v : V) := N v ∩ Z
  let r (x : V) := (N x ∩ Q).card
  let s (y : V) := (N y ∩ P).card
  let E := ∑ x ∈ P, r x
  have ec : (∑ y ∈ Q, s y)=E := incidence_swap G Q P
  have cs : C.card=2 := count
  obtain ⟨non,zs,left,right⟩ := sparse_geometry G ht order a b ab da db others (by decide : 0<2) count
  change Z.card=8 at zs
  change ∀ x ∈ P, (S x).card+r x=7 at left
  change ∀ y ∈ Q, (S y).card+s y=7 at right
  have zm (x) : x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b := by simp [Z]
  have alt {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  have sa : (N a).card=7 := (G.card_neighborFinset_eq_degree _).trans da
  have sb : (N b).card=7 := (G.card_neighborFinset_eq_degree _).trans db
  have ps : P.card=5 := by
    have h := card_sdiff_add_card_inter (N a) (N b)
    change P.card+C.card=(N a).card at h; omega
  have qs : Q.card=5 := by
    have h := card_sdiff_add_card_inter (N b) (N a)
    rw [inter_comm (N b) (N a)] at h
    change Q.card+C.card=(N b).card at h; omega
  have cap (x) : G.degree x ≤ 8 := by
    by_cases xa : x=a
    · rw [xa,da]; decide
    by_cases xb : x=b
    · rw [xb,db]; decide
    exact (others x xa xb).le
  have alpha := obstruction_independent_bound G order mass cap bad
  have fiber := clean_fiber G ht order a b da db others cap alpha Z zm
  change ∀ z ∈ Z, 2 ≤ (Z.filter (fun x => N x=N z)).card at fiber
  obtain ⟨lp,rq,compat⟩ := exclusive_profile G sat order mass a b ab non da db others bad
  have rp (x) (hx : x ∈ P) : 0<r x := by
    obtain ⟨y,hy,xy⟩ := lp x hx
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,hy⟩⟩
  have sq (y) (hy : y ∈ Q) : 0<s y := by
    obtain ⟨x,hx,xy⟩ := rq y hy
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,hx⟩⟩
  have rule (x) (hx : x ∈ P) (y) (hy : y ∈ Q) (xy : G.Adj x y) : 6≤r x+s y := by
    have z := (compat x hx y hy xy).1
    change 8≤r x+s y+C.card at z; omega
  have c6 (c) (hc : c ∈ C) : (S c).card=6 := (shared_row G ht a b ab others Z zm c hc).2
  change c ∈ C at hc
  let A := S c
  -- The two clean vertices omitted by the common neighbor form one twin class.
  let D := Z \ A
  have asize : A.card=6 := c6 c hc
  have ds : D.card=2 := by
    change (Z \ (N c ∩ Z)).card=2
    rw [card_sdiff_of_subset inter_subset_right,zs,c6 c hc]
  have daz : D ⊆ Z := sdiff_subset
  have az : A ⊆ Z := inter_subset_right
  have relate {x y : V} (eq : N x=N y) (v) : x ∈ N v ↔ y ∈ N v := by rw [alt (x:=x),alt (x:=y),eq]
  have dclosed (x) (hx : x ∈ D) (y) (hy : y ∈ Z) (eq : N y=N x) : y ∈ D := by
    exact mem_sdiff.mpr ⟨hy,fun m => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(relate eq c).mp (mem_inter.mp m).1,daz hx⟩)⟩
  have dt (x) (hx : x ∈ D) (y) (hy : y ∈ D) : N x=N y :=
    small_fiber_block G Z D (by omega) (fun z hz => fiber z (daz hz)) dclosed x hx y hy
  have id : IndependentIn G D := by
    intro x hx y hy e
    have m : y ∈ N x := (G.mem_neighborFinset _ _).mpr e
    rw [dt x hx y hy] at m
    exact G.loopless.irrefl y ((G.mem_neighborFinset _ _).mp m)
  change d ∈ D at hd
  let W := S d
  let k := W.card
  have wA : W ⊆ A := by
    intro z h
    by_contra no
    exact id d hd z (mem_sdiff.mpr ⟨(mem_inter.mp h).2,no⟩) ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have decZ : D ∪ A=Z := sdiff_union_of_subset az
  have dj : Disjoint D A := sdiff_disjoint
  have rowD (x) (hx : x ∈ D) : S x=W := by unfold S W; rw [dt x hx d hd]
  have rowA (x) (hx : x ∈ A) : S x=N x ∩ D := by
    ext z; constructor
    · intro h
      refine mem_inter.mpr ⟨(mem_inter.mp h).1,mem_sdiff.mpr ⟨(mem_inter.mp h).2,?_⟩⟩
      intro m
      exact independent_neighbors G ht c x z (mem_inter.mp hx).1 (mem_inter.mp m).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    · intro h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,daz (mem_inter.mp h).2⟩
  have innerD (x) (hx : x ∈ D) : N x ∩ A=W := by
    ext z
    rw [← rowD x hx]
    exact ⟨fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,az (mem_inter.mp h).2⟩,
      fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,wA (rowD x hx ▸ h)⟩⟩
  have innerA : (∑ x ∈ A, (S x).card)=2*k := by
    rw [sum_congr rfl (fun x hx => congrArg Finset.card (rowA x hx)),incidence_swap G A D,
      sum_congr rfl (fun x hx => congrArg Finset.card (innerD x hx)),sum_const,Nat.nsmul_eq_mul,ds]
  have inner : (∑ x ∈ Z, (S x).card)=4*k := by
    rw [← decZ,sum_union dj,sum_congr rfl (fun x hx => congrArg Finset.card (rowD x hx)),innerA,
      sum_const,Nat.nsmul_eq_mul,ds]
    change 2*k+2*k=4*k; omega
  have all : (∑ v, (S v).card)=64 := by
    change (∑ v, (G.neighborFinset v ∩ Z).card)=64
    rw [incidence_swap G univ Z]
    simp only [inter_univ,G.card_neighborFinset_eq_degree]
    rw [sum_congr rfl (fun z hz => others z ((zm z).mp hz).1 ((zm z).mp hz).2.1),sum_const,Nat.nsmul_eq_mul,zs]
  have sumsP := sum_congr (s₁:=P) rfl left
  have sumsQ := sum_congr (s₁:=Q) rfl right
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,ps] at sumsP
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,qs,ec] at sumsQ
  change (∑ x ∈ P, (S x).card)+E=5*7 at sumsP
  have part : (((K∪P)∪Q)∪C)∪Z=univ := by ext z; simp [K,P,Q,C,Z]; tauto
  have outside (x) (hx : x ∈ K) : x ∉ N a ∧ x ∉ N b := by
    have ba : ¬ G.Adj b a := fun h => non h.symm
    rcases (show x=a ∨ x=b by simpa [K] using hx) with e|e <;> rw [e] <;> simp [N,non,ba]
  have dis1 : Disjoint K P := disjoint_left.mpr fun x hk hp => (outside x hk).1 (mem_sdiff.mp hp).1
  have dis2 : Disjoint (K∪P) Q := disjoint_left.mpr fun x hx hq => (mem_union.mp hx).elim
    (fun h => (outside x h).2 (mem_sdiff.mp hq).1) (fun h => (mem_sdiff.mp hq).2 (mem_sdiff.mp h).1)
  have dis3 : Disjoint ((K∪P)∪Q) C := disjoint_left.mpr fun x hx hc => (mem_union.mp hx).elim
    (fun h => (mem_union.mp h).elim (fun hk => (outside x hk).1 (mem_inter.mp hc).1)
      (fun hp => (mem_sdiff.mp hp).2 (mem_inter.mp hc).2)) (fun hq => (mem_sdiff.mp hq).2 (mem_inter.mp hc).1)
  have dis4 : Disjoint (((K∪P)∪Q)∪C) Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    obtain ⟨xa,xb,na,nb⟩ := (zm x).mp hz
    simp [K,P,Q,C,xa,xb,na,nb] at hx
  have zeroK (x) (hx : x ∈ K) : (S x).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z h
    obtain ⟨_,_,na,nb⟩ := (zm z).mp (mem_inter.mp h).2
    rcases (show x=a ∨ x=b by simpa [K] using hx) with rfl|rfl
    · exact na (mem_inter.mp h).1
    · exact nb (mem_inter.mp h).1
  rw [← part,sum_union dis4,sum_union dis3,sum_union dis2,sum_union dis1,sum_eq_zero zeroK,
    sum_congr rfl c6,sum_const,Nat.nsmul_eq_mul,cs,inner] at all
  -- Count incidences between the nine clean vertices and each part of the graph.
  have equation : E=9+2*k := by omega
  change k=4 ∧ E=17 ∧ (univ.image N).card≤13
  have wclosed (x) (hx : x ∈ W) (y) (hy : y ∈ Z) (eq : N y=N x) : y ∈ W :=
    mem_inter.mpr ⟨(relate eq d).mpr (mem_inter.mp hx).1,hy⟩
  let R := A \ W
  have rz : R ⊆ Z := fun x h => az (mem_sdiff.mp h).1
  have rs : R.card=6-k := by change (A \ W).card=6-k; rw [card_sdiff_of_subset wA,asize]
  have rclosed (x) (hx : x ∈ R) (y) (hy : y ∈ Z) (eq : N y=N x) : y ∈ R := by
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨(relate eq c).mpr (mem_inter.mp (mem_sdiff.mp hx).1).1,hy⟩,?_⟩
    exact fun yw => (mem_sdiff.mp hx).2 (wclosed y yw x (rz hx) eq.symm)
  have noSingle (T : Finset V) (inside : T ⊆ Z)
      (closed : ∀ x ∈ T, ∀ y ∈ Z, N y=N x → y ∈ T) : T.card≠1 := by
    intro one
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.card by omega)
    have inc : Z.filter (fun y => N y=N x) ⊆ T := fun y hm => closed x hx y (mem_filter.mp hm).1 (mem_filter.mp hm).2
    have h := (fiber x (inside hx)).trans (card_le_card inc)
    omega
  have nw : k≠1 := noSingle W (wA.trans az) wclosed
  have nr := noSingle R rz rclosed
  have lim : k≤6 := (card_le_card wA).trans asize.le
  have nz : k≠0 := by
    intro zero
    have ine : IndependentIn G Z := by
      intro x hx y hy e
      have val := single_le_sum (s:=Z) (f:=fun z => (S z).card) (fun _ _ => Nat.zero_le _) hx
      have pos : 0<(S x).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hy⟩⟩
      omega
    have add : IndependentIn G (insert a Z) := by
      intro x hx y hy
      rcases mem_insert.mp hx with e|h <;> rcases mem_insert.mp hy with f|m
      · subst x; subst y; exact G.loopless.irrefl _
      · subst x; exact fun h => ((zm y).mp m).2.2.1 ((G.mem_neighborFinset _ _).mpr h)
      · subst y; exact fun h' => ((zm x).mp h).2.2.1 ((G.mem_neighborFinset _ _).mpr h'.symm)
      · exact ine x h y m
    have ub := alpha _ add
    rw [card_insert_of_notMem (fun h => ((zm a).mp h).1 rfl),zs] at ub
    omega
  have partAdj (x) (hx : x ∈ P) (y) (hy : y ∈ Q) : G.Adj x y ↔ Disjoint (S x) (S y) :=
    exclusive_iff_disjoint G sat a b x y hx hy
  have ru (x) : r x≤5 := (card_le_card inter_subset_right).trans qs.le
  have su (x) : s x≤5 := (card_le_card inter_subset_right).trans ps.le
  have fullP (x) (hx : r x=5) (y) (hy : y ∈ Q) : G.Adj x y := by
    have eq : N x ∩ Q=Q := eq_of_subset_of_card_le inter_subset_right (by change Q.card≤r x; omega)
    exact (G.mem_neighborFinset _ _).mp ((inter_eq_right.mp eq) hy)
  have fullQ (y) (hy : s y=5) (x) (hx : x ∈ P) : G.Adj x y := by
    have eq : N y ∩ P=P := eq_of_subset_of_card_le inter_subset_right (by change P.card≤s y; omega)
    exact ((G.mem_neighborFinset _ _).mp ((inter_eq_right.mp eq) hx)).symm
  have noSix : k≠6 := by
    intro six
    have wa : W=A := eq_of_subset_of_card_le wA (by change A.card≤k; omega)
    have avoid (t) (tc : t ∈ C) : d ∉ N t := by
      intro adj
      have inc : W ⊆ Z \ S t := by
        intro v hv
        exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2,fun m => independent_neighbors G ht d t v
          (alt.mp adj) (mem_inter.mp hv).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
      have le := card_le_card inc
      rw [card_sdiff_of_subset (show S t ⊆ Z from inter_subset_right),zs,c6 t tc] at le
      change k≤8-6 at le; omega
    obtain ⟨dza,dzb,na,nb⟩ := (zm d).mp (daz hd)
    obtain ⟨x,dx,ax⟩ := witness_of_nonedge G sat dza (fun e => na ((G.mem_neighborFinset _ _).mpr e.symm))
    obtain ⟨y,dy,by'⟩ := witness_of_nonedge G sat dzb (fun e => nb ((G.mem_neighborFinset _ _).mpr e.symm))
    have xp : x ∈ P := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ax,fun h =>
      avoid x (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax,h⟩) ((G.mem_neighborFinset _ _).mpr dx.symm)⟩
    have yq : y ∈ Q := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr by',fun h =>
      avoid y (mem_inter.mpr ⟨h,(G.mem_neighborFinset _ _).mpr by'⟩) ((G.mem_neighborFinset _ _).mpr dy.symm)⟩
    have inc : S x ⊆ D := fun t tm => mem_sdiff.mpr ⟨(mem_inter.mp tm).2,fun ta =>
      independent_neighbors G ht d x t ((G.mem_neighborFinset _ _).mpr dx) (mem_inter.mp (show t ∈ W from wa.symm ▸ ta)).1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1)⟩
    have lim := card_le_card inc
    have hh := left x xp
    exact independent_neighbors G ht d x y ((G.mem_neighborFinset _ _).mpr dx) ((G.mem_neighborFinset _ _).mpr dy)
      (fullP x (by have := ru x; omega) y yq)
  have noThree : k≠3 := by
    intro three
    have wt := small_fiber_block G Z W (show W.card≤3 from three.le) (fun x hx => fiber x (az (wA hx))) wclosed
    have rt := small_fiber_block G Z R (by omega) (fun x hx => fiber x (rz hx)) rclosed
    have block (T : Finset V) (tw : ∀ x ∈ T, ∀ y ∈ T, N x=N y) (v) :
        N v ∩ T=∅ ∨ N v ∩ T=T := by
      by_cases empty : N v ∩ T=∅
      · exact Or.inl empty
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
      exact Or.inr (inter_eq_right.mpr fun y hy =>
        (relate (tw y hy x (mem_inter.mp hx).2) v).mpr (mem_inter.mp hx).1)
    have splitW : R∪W=A := sdiff_union_of_subset wA
    have sumrow (v) : (S v).card=(N v ∩ D).card+(N v ∩ R).card+(N v ∩ W).card := by
      have add (L B : Finset V) (dis : Disjoint L B) : (N v ∩ (L∪B)).card =
          (N v ∩ L).card+(N v ∩ B).card := by
        rw [inter_union_distrib_left,card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]
      change (N v ∩ Z).card=_
      rw [← decZ,add D A dj,← splitW,add R W sdiff_disjoint,Nat.add_assoc]
    have shape (v) : ((S v).card ≠ 4) ∧ ((S v).card=2 → D ⊆ N v) := by
      have u := sumrow v
      have wsize : W.card=3 := three
      rcases block D dt v with h|h <;> rcases block R rt v with j|j <;> rcases block W wt v with l|l <;>
        rw [h,j,l] at u <;> try simp only [card_empty] at u <;> constructor
      all_goals first | (exact inter_eq_right.mp h) | (intro hh; exact inter_eq_right.mp h) | omega
    have smallP (x) (hx : x ∈ P) : r x=1 ∨ r x=2 ∨ r x=4 ∨ r x=5 := by
      have l := left x hx; have v := (shape x).1; have := rp x hx; have := ru x; omega
    have smallQ (y) (hy : y ∈ Q) : s y=1 ∨ s y=2 ∨ s y=4 ∨ s y=5 := by
      have l := right y hy; have v := (shape y).1; have := sq y hy; have := su y; omega
    have notBoth (x) (hx : x ∈ P) (y) (hy : y ∈ Q) (h : r x=5) (j : s y=5) : False := by
      have u := left x hx
      have v := right y hy
      have xd := (shape x).2 (by omega) hd
      have yd := (shape y).2 (by omega) hd
      exact independent_neighbors G ht d x y (alt.mp xd) (alt.mp yd) (fullP x h y hy)
    have rule7 (x) (hx : x ∈ P) (y) (hy : y ∈ Q) (xy : G.Adj x y) : r x+s y≠7 := by
      have ne := (compat x hx y hy xy).2
      change r x+s y+C.card≠9 at ne; omega
    have eqP : (∑ x ∈ P,r x)=15 := show E=15 by omega
    have eqQ : (∑ y ∈ Q,s y)=15 := by omega
    have noP (x) (hx : x ∈ P) (f : r x=5) : False :=
      no_one_four_total Q s qs eqQ (fun y hy => by
        have n := rule7 x hx y hy (fullP x f y hy)
        rcases smallQ y hy with h|h|h|h
        · exact Or.inl h
        · omega
        · exact Or.inr h
        · exact False.elim (notBoth x hx y hy f h))
    have noQ (y) (hy : y ∈ Q) (f : s y=5) : False :=
      no_one_four_total P r ps eqP (fun x hx => by
        have n := rule7 x hx y hy (fullQ y f x hx)
        rcases smallP x hx with h|h|h|h
        · exact Or.inl h
        · omega
        · exact Or.inr h
        · exact False.elim (notBoth x hx y hy h f))
    obtain ⟨x,hx,h|h⟩ := odd_total_full P r eqP smallP
    · obtain ⟨y,hy,e⟩ := lp x hx
      have u := rule x hx y hy e
      exact noQ y hy (by have := su y; omega)
    · exact noP x hx h
  have kinds : k=2 ∨ k=4 := by clear * - lim nz nw nr noThree noSix rs; omega
  clear noThree noSix nz nw nr lim sumsP sumsQ all inner innerA innerD rowA rowD dis1 dis2 dis3 dis4 zeroK outside
  have eKinds : E=13 ∨ E=17 := by omega
  have evenBlock (T : Finset V) (tz : T ⊆ Z) (n : T.card=2 ∨ T.card=4)
      (closed : ∀ x ∈ T, ∀ y ∈ Z, N y=N x → y ∈ T) (v) : 2 ∣ (N v ∩ T).card := by
    have lo := noSingle (N v ∩ T) ((inter_subset_right).trans tz)
      (fun x hx y hy eq => mem_inter.mpr ⟨(relate eq v).mpr (mem_inter.mp hx).1,closed x (mem_inter.mp hx).2 y hy eq⟩)
    have hi := noSingle (T \ N v) (sdiff_subset.trans tz) (fun x hx y hy eq =>
      mem_sdiff.mpr ⟨closed x (mem_sdiff.mp hx).1 y hy eq,fun m => (mem_sdiff.mp hx).2 ((relate eq v).mp m)⟩)
    have t := card_sdiff_add_card_inter T (N v)
    rw [inter_comm T (N v)] at t
    omega
  have rzsplit : R∪W=A := sdiff_union_of_subset wA
  have ev (v) : 2 ∣ (S v).card := by
    have add (L B : Finset V) (dis : Disjoint L B) : (N v ∩ (L∪B)).card =
        (N v ∩ L).card+(N v ∩ B).card := by
      rw [inter_union_distrib_left,card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]
    change 2 ∣ (N v ∩ Z).card
    rw [← decZ,add D A dj,← rzsplit,add R W sdiff_disjoint]
    exact dvd_add (evenBlock D daz (Or.inl ds) dclosed v)
      (dvd_add (evenBlock R rz (by clear * - rs kinds; rcases kinds with h|h <;> rw [h] at rs <;> omega) rclosed v) (evenBlock W (wA.trans az) kinds wclosed v))
  have rv (x) (hx : x ∈ P) : r x=1 ∨ r x=3 ∨ r x=5 := by have := ev x; have := left x hx; have := rp x hx; have := ru x; omega
  have sv (y) (hy : y ∈ Q) : s y=1 ∨ s y=3 ∨ s y=5 := by have := ev y; have := right y hy; have := sq y hy; have := su y; omega
  let np (n : ℕ) := (P.filter (fun x => r x=n)).card
  let nq (n : ℕ) := (Q.filter (fun x => s x=n)).card
  obtain ⟨pc,pt⟩ := degree_counts P r ps rv
  obtain ⟨qc,qt⟩ := degree_counts Q s qs sv
  change np 1+np 3+np 5=5 at pc
  change np 1+3*np 3+5*np 5=E at pt
  change nq 1+nq 3+nq 5=5 at qc
  change nq 1+3*nq 3+5*nq 5=∑ y ∈ Q,s y at qt
  rw [ec] at qt
  have wp (n) (h : 0<np n) : ∃ x ∈ P, r x=n := by
    obtain ⟨x,h⟩ := card_pos.mp h; exact ⟨x,mem_filter.mp h⟩
  have wq (n) (h : 0<nq n) : ∃ x ∈ Q, s x=n := by
    obtain ⟨x,h⟩ := card_pos.mp h; exact ⟨x,mem_filter.mp h⟩
  have pp : 0<np 5 := by
    by_cases large : E=17
    · clear * - pc pt large; omega
    obtain ⟨y,hy,h⟩ := wq 1 (by clear * - qc qt large eKinds; omega)
    obtain ⟨x,hx,xy⟩ := rq y hy
    have rr := rule x hx y hy xy
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by have := ru x; omega⟩⟩
  have qq : 0<nq 5 := by
    by_cases large : E=17
    · clear * - qc qt large; omega
    obtain ⟨x,hx,h⟩ := wp 1 (by clear * - pc pt large eKinds; omega)
    obtain ⟨y,hy,xy⟩ := lp x hx
    have rr := rule x hx y hy xy
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,by have := su y; omega⟩⟩
  obtain ⟨i,hi,ri⟩ := wp 5 pp
  obtain ⟨j,hj,sj⟩ := wq 5 qq
  have noMid (x) (hx : x ∈ P) (y) (hy : y ∈ Q) (mx : r x=3) (my' : s y=3) : ¬ G.Adj x y := by
    intro xy
    have ux := left x hx; have uy := right y hy
    have ui := left i hi; have uj := right j hj
    obtain ⟨f,v⟩ := middles_cut G ht a b ab others non count x hx y hy i hi j hj ps qs zs xy mx my'
      (show (S x).card=4 by omega) (show (S y).card=4 by omega) (show (S i).card=2 by omega) (show (S j).card=2 by omega)
      (fun v hv => fullQ j sj v hv) (fun v hv => fullP i ri v hv)
    exact bad ⟨f,v.trans (by decide)⟩
  have qpBound (x) (hx : x ∈ P) (low : r x=1) : nq 5≤1 := by
    have inc : Q.filter (fun y => s y=5) ⊆ N x ∩ Q := fun y h => mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr (fullQ y (mem_filter.mp h).2 x hx),(mem_filter.mp h).1⟩
    exact (card_le_card inc).trans low.le
  have pqBound (y) (hy : y ∈ Q) (low : s y=1) : np 5≤1 := by
    have inc : P.filter (fun x => r x=5) ⊆ N y ∩ P := fun x h => mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr (fullP x (mem_filter.mp h).2 y hy).symm,(mem_filter.mp h).1⟩
    exact (card_le_card inc).trans low.le
  have qCount (x) (hx : x ∈ P) (mid : r x=3) : nq 5=3 := by
    have eq : N x ∩ Q=Q.filter (fun y => s y=5) := by
      ext y; constructor
      · intro m
        obtain ⟨xy,hy⟩ := mem_inter.mp m
        have adj := (G.mem_neighborFinset _ _).mp xy
        have h := rule x hx y hy adj
        have ne : s y≠3 := fun e => noMid x hx y hy mid e adj
        exact mem_filter.mpr ⟨hy,by have := sv y hy; omega⟩
      · exact fun h => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (fullQ y (mem_filter.mp h).2 x hx),(mem_filter.mp h).1⟩
    change (Q.filter _).card=3; rw [← eq]; exact mid
  have pCount (y) (hy : y ∈ Q) (mid : s y=3) : np 5=3 := by
    have eq : N y ∩ P=P.filter (fun x => r x=5) := by
      ext x; constructor
      · intro m
        obtain ⟨yx,hx⟩ := mem_inter.mp m
        have adj := ((G.mem_neighborFinset _ _).mp yx).symm
        have h := rule x hx y hy adj
        have ne : r x≠3 := fun e => noMid x hx y hy e mid adj
        exact mem_filter.mpr ⟨hx,by have := rv x hx; omega⟩
      · exact fun h => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (fullP x (mem_filter.mp h).2 y hy).symm,(mem_filter.mp h).1⟩
    change (P.filter _).card=3; rw [← eq]; exact mid
  have shapes : (np 3=0 ∧ np 5=3 ∧ nq 1=0 ∧ nq 5=1) ∨ (nq 3=0 ∧ nq 5=3 ∧ np 1=0 ∧ np 5=1) := by
    by_cases pm : 0<np 3
    · obtain ⟨x,hx,h⟩ := wp 3 pm
      have full := qCount x hx h
      obtain ⟨y,hy,low⟩ := wq 1 (by clear * - qc qt full eKinds; omega)
      have pb := pqBound y hy low
      exact Or.inr (by clear * - pc pt qc qt full pb eKinds; omega)
    · obtain ⟨x,hx,low⟩ := wp 1 (by clear * - pc pt pm eKinds; omega)
      have qb := qpBound x hx low
      obtain ⟨y,hy,qm⟩ := wq 3 (by clear * - qc qt qb eKinds; omega)
      have pb := pCount y hy qm
      exact Or.inl (by clear * - pc pt qc qt qb pb pm eKinds; omega)
  have E17 : E=17 := by clear * - pc pt qc qt shapes; rcases shapes with h|h <;> omega
  have k4 : k=4 := by omega
  have typeFromRows (T U : Finset V) (v w : V) (sets : T=N v \ N w)
      (op : U=N w \ N v) (zm' : ∀ x, x ∈ Z ↔ x≠v ∧ x≠w ∧ x ∉ N v ∧ x ∉ N w)
      (spec : ∀ x ∈ T, ∀ y ∈ U, G.Adj x y ↔ Disjoint (S x) (S y)) : (T.image N).card≤(T.image S).card := by
    let restore (t : Finset V) := insert v ((U.filter (fun y => Disjoint t (S y)))∪t)
    have inc : T.image N ⊆ (T.image S).image restore := by
      intro t m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      have out := exclusive_outside G ht Z v w x (sets ▸ hx) zm'
      change N x \ Z=insert v (N x ∩ (N w \ N v)) at out
      rw [← op] at out
      have eq : N x ∩ U=U.filter (fun y => Disjoint (S x) (S y)) := by
        ext y
        simp only [mem_inter,mem_filter]
        exact ⟨fun ⟨h,hy⟩ => ⟨hy,(spec x hx y hy).mp ((G.mem_neighborFinset _ _).mp h)⟩,
          fun ⟨hy,h⟩ => ⟨(G.mem_neighborFinset _ _).mpr ((spec x hx y hy).mpr h),hy⟩⟩
      have whole := sdiff_union_inter (N x) Z
      rw [out,eq,insert_union] at whole
      exact mem_image.mpr ⟨_,mem_image_of_mem S hx,whole⟩
    exact (card_le_card inc).trans card_image_le
  have ppRows := typeFromRows P Q a b rfl rfl zm partAdj
  have qqRows := typeFromRows Q P b a rfl rfl (fun x => by rw [zm]; clear * -; tauto)
    (fun y hy x hx => (G.adj_comm _ _).trans ((partAdj x hx y hy).trans disjoint_comm))
  have pNot (n) (absent : np n=0) (x) (hx : x ∈ P) : r x≠n := fun h => by
    have pos : 0<np n := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩; omega
  have qNot (n) (absent : nq n=0) (y) (hy : y ∈ Q) : s y≠n := fun h => by
    have pos : 0<nq n := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,h⟩⟩; omega
  have sameZ (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) (eq : N x=N y) (v) : x ∈ S v ↔ y ∈ S v := by
    simp only [S,mem_inter,hx,hy,and_true]; exact relate eq v
  have avoidFull (x) (hx : x ∈ P) (y) (hy : y ∈ Q) (h : r x=5 ∨ s y=5) : Disjoint (S x) (S y) :=
    (partAdj x hx y hy).mp (h.elim (fun e => fullP x e y hy) (fun e => fullQ y e x hx))
  have rowTypes : (P.image S).card+(Q.image S).card≤6 := by
    rcases shapes with ⟨pm,ph,ql,qh⟩|⟨qm,qh,pl,ph⟩
    · exact no_middle_row_types G P Q Z r s S zs (fun _ => inter_subset_right) fiber sameZ left right
        (fun x hx => by have := pNot 3 pm x hx; have := rv x hx; omega)
        (fun y hy => (sv y hy).resolve_left (qNot 1 ql y hy)) ph qh avoidFull
    · rw [Nat.add_comm]
      exact no_middle_row_types G Q P Z s r S zs (fun _ => inter_subset_right) fiber sameZ right left
        (fun x hx => by have := qNot 3 qm x hx; have := sv x hx; omega)
        (fun y hy => (rv y hy).resolve_left (pNot 1 pl y hy)) qh ph
        (fun y hy x hx h => (avoidFull x hx y hy h.symm).symm)
  have avoidD (t) (tc : t ∈ C) : d ∉ N t := by
    intro adj
    have inc : W ⊆ Z \ S t := fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2,fun m =>
      independent_neighbors G ht d t v (alt.mp adj) (mem_inter.mp hv).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
    have le := card_le_card inc
    rw [card_sdiff_of_subset (show S t ⊆ Z from inter_subset_right),zs,c6 t tc] at le
    change k≤8-6 at le; omega
  have uniqueC (t) (ht' : t ∈ C) : S t=A := by
    apply eq_of_subset_of_card_le _ (by rw [c6 t ht',asize])
    intro z h
    by_contra no
    have dz := dt z (mem_sdiff.mpr ⟨(mem_inter.mp h).2,no⟩) d hd
    exact avoidD t ht' ((relate dz t).mp (mem_inter.mp h).1)
  have ctype : (C.image N).card ≤ 1 := Finset.card_le_one.mpr (by
    intro v m w n
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    obtain ⟨w,hw,rfl⟩ := mem_image.mp n
    have l : N v=insert a (insert b (S v)) := (shared_row G ht a b ab others Z zm v hv).1
    have r' : N w=insert a (insert b (S w)) := (shared_row G ht a b ab others Z zm w hw).1
    rw [l,r',uniqueC v hv,uniqueC w hw])
  let J := Z.image N
  have grouped := sum_fiberwise_of_maps_to (s:=Z) (t:=J) (g:=N) (fun x h => mem_image_of_mem _ h) (fun _ => (1:ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,zs] at grouped
  have min (t) (tm : t ∈ J) : 2 ≤ (Z.filter (fun x => N x=t)).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp tm; exact fiber x hx
  have small := sum_le_sum min
  rw [sum_const,Nat.nsmul_eq_mul,grouped] at small
  have kn : (K.image N).card ≤ 2 := card_image_le.trans (by simp [K,ab])
  have t : (univ.image N).card ≤ (K.image N).card+(P.image N).card+(Q.image N).card+(C.image N).card+J.card := by
    rw [← part]; simp only [image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)
  exact ⟨k4,E17,by omega⟩

#print axioms two_common_obstruction

/-- With two common neighbors of the degree-seven pair, fourteen distinct
open neighborhoods force a cut losing at most seventeen edges. -/
theorem two_common_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (a b : V) (ab : a≠b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=2)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ f : V → Bool, lossOn G univ f ≤ 34 := by
  classical
  obtain ok|h := two_common_obstruction G sat order mass a b ab da db others count
  · exact ok
  let N (x : V) := G.neighborFinset x
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  have zs : Z.card=8 := (sparse_geometry G sat.prop order a b ab da db others (by decide : 0<2) count).2.1
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<(N a ∩ N b).card from count ▸ (by decide : 0<2))
  have ziff (z) : z ∈ Z ↔ z≠a ∧ z≠b ∧ z ∉ N a ∧ z ∉ N b := by simp [Z]
  have six : (N c ∩ Z).card=6 := (shared_row G sat.prop a b ab others Z ziff c hc).2
  obtain ⟨d,hd⟩ := card_pos.mp (show 0<(Z \ (N c ∩ Z)).card by rw [card_sdiff_of_subset inter_subset_right,zs,six]; decide)
  have low := (h c hc d hd).2.2
  omega

theorem cap_eight_one_common (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x ≤ 8)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      ∃ a b : V, a≠b ∧ G.degree a=7 ∧ G.degree b=7 ∧
        (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 ∧
        ∀ x, x≠a → x≠b → G.degree x=8 := by
  obtain ok|⟨a,b,ab,da,db,le,others⟩ := cap_eight_two_common G sat order mass cap types
  · exact Or.inl ok
  by_cases eq : (G.neighborFinset a ∩ G.neighborFinset b).card=2
  · exact Or.inl (two_common_cut G sat order mass a b ab da db others eq types)
  · exact Or.inr ⟨a,b,ab,da,db,by omega,others⟩

#print axioms two_common_cut
#print axioms cap_eight_one_common

/-- With exactly one common neighbor, that vertex misses a singleton in
the clean seven-set. A cut obstruction would put a second twin in it. -/
theorem one_common_cut (ht : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (a b : V) (ab : a≠b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (count : (G.neighborFinset a ∩ G.neighborFinset b).card=1) :
    ∃ f : V → Bool, lossOn G univ f ≤ 34 := by
  classical
  by_contra bad
  let N (x : V) := G.neighborFinset x
  let Z := (insert a (insert b (N a ∪ N b)))ᶜ
  have ziff (z) : z ∈ Z ↔ z≠a ∧ z≠b ∧ z ∉ N a ∧ z ∉ N b := by simp [Z]
  have zs : Z.card=7 := (sparse_geometry G ht order a b ab da db others (by decide : 0<1) count).2.1
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<(N a ∩ N b).card from count ▸ (by decide : 0<1))
  have six : (N c ∩ Z).card=6 := (shared_row G ht a b ab others Z ziff c hc).2
  have one : (Z \ (N c ∩ Z)).card=1 := by rw [card_sdiff_of_subset inter_subset_right,zs,six]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(Z \ (N c ∩ Z)).card by omega)
  have zz := (mem_sdiff.mp hz).1
  have cap (x) : G.degree x≤8 := by
    by_cases e : x=a
    · rw [e,da]; decide
    by_cases f : x=b
    · rw [f,db]; decide
    exact (others x e f).le
  have twins := clean_fiber G ht order a b da db others cap (obstruction_independent_bound G order mass cap bad) Z ziff z zz
  have alt {x y : V} : x ∈ N y ↔ y ∈ N x := by simp [N,G.adj_comm]
  have sub : Z.filter (fun x => N x=N z) ⊆ Z \ (N c ∩ Z) := by
    intro x h
    obtain ⟨xz,eq⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨xz,fun m => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨?_,zz⟩)⟩
    exact alt.mpr (eq ▸ alt.mp (mem_inter.mp m).1)
  change 2≤(Z.filter (fun x => N x=N z)).card at twins
  have ub := card_le_card sub
  omega

/-- The remaining 87-edge obstruction with maximum degree eight must
have adjacent degree-seven vertices. -/
theorem cap_eight_adjacent_sevens (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x ≤ 8)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      ∃ a b : V, G.Adj a b ∧ G.degree a=7 ∧ G.degree b=7 ∧
        ∀ x, x≠a → x≠b → G.degree x=8 := by
  obtain ok|⟨a,b,ab,da,db,le,others⟩ := cap_eight_one_common G sat order mass cap types
  · exact Or.inl ok
  by_cases edge : G.Adj a b
  · exact Or.inr ⟨a,b,edge,da,db,others⟩
  obtain ⟨c,ac,bc⟩ := witness_of_nonedge G sat ab edge
  have pos : 0<(G.neighborFinset a ∩ G.neighborFinset b).card := card_pos.mpr
    ⟨c,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ac,(G.mem_neighborFinset _ _).mpr bc⟩⟩
  exact Or.inl (one_common_cut G sat.prop order mass a b ab da db others (by omega))

#print axioms one_common_cut
#print axioms cap_eight_adjacent_sevens

#print axioms exclusive_profile
#print axioms five_common_cut
#print axioms four_common_templates
#print axioms cap_eight_four_common
omit [Fintype V] in
/-- Four vertices in a triangle-free graph admit a proper two-coloring,
including when the enumeration repeats a vertex. -/
private theorem four_colors (ht : G.CliqueFree 3) (v : Fin 4 → V) :
    ∃ f : Fin 4 → Bool, ∀ i j, G.Adj (v i) (v j) → f i ≠ f j := by
  classical
  let E (i j : Fin 4) := decide (G.Adj (v i) (v j))
  have tri (i j k : Fin 4) : ¬ (E i j=true ∧ E i k=true ∧ E j k=true) := by
    simpa only [E,decide_eq_true_eq] using
      (fun h => ht _ (SimpleGraph.is3Clique_triple_iff.mpr h) :
        ¬(G.Adj (v i) (v j) ∧ G.Adj (v i) (v k) ∧ G.Adj (v j) (v k)))
  have finite : ∀ A B C D F H : Bool,
      ¬(A=true ∧ B=true ∧ D=true) → ¬(A=true ∧ C=true ∧ F=true) →
      ¬(B=true ∧ C=true ∧ H=true) → ¬(D=true ∧ F=true ∧ H=true) →
      ∃ w x y z : Bool,
        (A=true → w≠x) ∧ (B=true → w≠y) ∧ (C=true → w≠z) ∧
        (D=true → x≠y) ∧ (F=true → x≠z) ∧ (H=true → y≠z) := by
    intro A B C D F H
    cases A <;> cases B <;> cases C <;> cases D <;> cases F <;> cases H <;> simp [Bool.exists_bool]
  obtain ⟨w,x,y,z,h⟩ := finite _ _ _ _ _ _ (tri 0 1 2) (tri 0 1 3) (tri 0 2 3) (tri 1 2 3)
  simp only [E,decide_eq_true_eq] at h
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := h
  refine ⟨![w,x,y,z],fun i j edge => ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (G.loopless.irrefl _ edge)
    | solve_by_elim [Ne.symm, SimpleGraph.Adj.symm]

private theorem four_twin_labels (Z : Finset V) (zs : Z.card=8)
    (fiber : ∀ z ∈ Z, 2 ≤ (Z.filter (fun x => G.neighborFinset x=G.neighborFinset z)).card) :
    ∃ (label : V → Fin 4) (rep : Fin 4 → V),
      (∀ z ∈ Z, G.neighborFinset z=G.neighborFinset (rep (label z))) ∧
      (∀ x ∈ Z, ∀ y ∈ Z, label x=label y ↔ G.neighborFinset x=G.neighborFinset y) := by
  classical
  let N (x : V) := G.neighborFinset x
  let J := Z.image N
  have small : J.card ≤ 4 := by
    have lb (t) (ht : t ∈ J) : 2 ≤ (Z.filter (fun x => N x=t)).card := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht; exact fiber z hz
    have h := sum_le_sum lb
    rw [sum_const,Nat.nsmul_eq_mul,← card_eq_sum_card_image N Z,zs] at h
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin 4)
    (by simpa using small)
  obtain ⟨z₀,h₀⟩ := card_pos.mp (show 0<Z.card by omega)
  let _ : Nonempty J := ⟨⟨N z₀,mem_image_of_mem _ h₀⟩⟩
  have pick (j : J) : ∃ x ∈ Z, N x=j.val := mem_image.mp j.property
  choose repr inside eq using pick
  let label (x : V) := if h : x ∈ Z then e ⟨N x,mem_image_of_mem _ h⟩ else 0
  let rep (i : Fin 4) := repr (Function.invFun e i)
  refine ⟨label,rep,?_,?_⟩
  · intro x hx
    simp only [label,dif_pos hx,rep,Function.leftInverse_invFun e.injective _,eq,N]
  · intro x hx y hy
    simp only [label,dif_pos hx,dif_pos hy,EmbeddingLike.apply_eq_iff_eq,Subtype.mk.injEq,N]

private theorem adjacent_clean_geometry (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (a b : V) (edge : G.Adj a b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (bad : ¬ ∃ f : V → Bool, lossOn G univ f ≤ 34) :
    let Z := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    Z.card=8 ∧
      (∀ z ∈ Z, 2 ≤ (Z.filter (fun x => G.neighborFinset x=G.neighborFinset z)).card) ∧
      (∀ z ∈ Z, G.degree z=8) := by
  classical
  let N (x : V) := G.neighborFinset x
  let Z := (N a ∪ N b)ᶜ
  have ziff (x) : x ∈ Z ↔ x≠a ∧ x≠b ∧ x ∉ N a ∧ x ∉ N b := by
    have ab : a ∈ N b := (G.mem_neighborFinset _ _).mpr edge.symm
    have ba : b ∈ N a := (G.mem_neighborFinset _ _).mpr edge
    simp only [Z,mem_compl,mem_union]
    grind
  have dis : Disjoint (N a) (N b) := disjoint_left.mpr fun x ax bx =>
    independent_neighbors G ht a x b ax ((G.mem_neighborFinset _ _).mpr edge)
      ((G.mem_neighborFinset _ _).mp bx).symm
  have zs : Z.card=8 := by
    simp only [Z,card_compl,card_union_of_disjoint dis,N,G.card_neighborFinset_eq_degree,order,da,db]
  have cap (x) : G.degree x≤8 := by
    by_cases ea : x=a
    · rw [ea,da]; decide
    by_cases eb : x=b
    · rw [eb,db]; decide
    exact (others x ea eb).le
  exact ⟨zs,clean_fiber G ht order a b da db others cap (obstruction_independent_bound G order mass cap bad) Z ziff,
    fun z hz => others z ((ziff z).mp hz).1 ((ziff z).mp hz).2.1⟩

/-- If the eight vertices outside the neighborhoods of the two adjacent
degree-seven vertices span fifteen or more edges, a cut loses at most seventeen. -/
theorem dense_adjacent_clean_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (a b : V) (edge : G.Adj a b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (dense : let Z := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
             30 ≤ ∑ z ∈ Z, (G.neighborFinset z ∩ Z).card) :
    ∃ f : V → Bool, lossOn G univ f ≤ 34 := by
  classical
  by_contra bad
  let N (x : V) := G.neighborFinset x
  let Z := (N a ∪ N b)ᶜ
  obtain ⟨zs,fiber,high⟩ := adjacent_clean_geometry G ht order mass a b edge da db others bad
  obtain ⟨label,rep,same,_⟩ := four_twin_labels G Z zs fiber
  obtain ⟨f,proper⟩ := four_colors G ht rep
  have transport (x y : V) (hx : x∈Z) (hy : y∈Z) (xy : G.Adj x y) :
      G.Adj (rep (label x)) (rep (label y)) := by
    have r : y ∈ N (rep (label x)) := by
      change y ∈ G.neighborFinset _; rw [← same x hx]; exact (G.mem_neighborFinset _ _).mpr xy
    have s : rep (label x) ∈ N y := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp r).symm
    have r₂ : rep (label x) ∈ G.neighborFinset (rep (label y)) := by rw [← same y hy]; exact s
    exact ((G.mem_neighborFinset _ _).mp r₂).symm
  let color (x : V) := if x ∈ Z then f (label x) else decide (x ∈ N a)
  obtain ⟨c,hc⟩ := rotate_cut G Z color (by
    intro x y xy side
    by_cases hx : x ∈ Z
    · simpa only [color,if_pos hx,if_pos (side.mp hx)] using proper _ _ (transport x y hx (side.mp hx) xy)
    · have hy := side.not.mp hx
      simp only [color,if_neg hx,if_neg hy]
      have outside (v) (h : v∉Z) : v∈N a ∨ v∈N b := by
        exact mem_union.mp (by simpa only [Z,notMem_compl] using h)
      by_cases s : x∈N a <;> by_cases t : y∈N a
      · exact False.elim (independent_neighbors G ht a x y s t xy)
      · simp [s,t]
      · simp [s,t]
      · exact False.elim (independent_neighbors G ht b x y ((outside x hx).resolve_left s)
          ((outside y hy).resolve_left t) xy))
  have row (x) (hx : x∈Z) : (N x \ Z).card+(N x ∩ Z).card=8 := by
    rw [card_sdiff_add_card_inter]; exact (G.card_neighborFinset_eq_degree _).trans (high x hx)
  have balance := sum_congr (s₁:=Z) rfl row
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,zs] at balance
  change 30 ≤ ∑ z ∈ Z, (N z ∩ Z).card at dense
  change lossOn G univ c ≤ ∑ z ∈ Z, (N z \ Z).card at hc
  exact bad ⟨c,by omega⟩

#print axioms dense_adjacent_clean_cut
/-- Edge count for the weighted graph on up to four neighborhood classes.
Unused labels have weight zero. -/
private def weightedEdges (a b c d : ℕ) (ab ac ad bc bd cd : Bool) : ℕ :=
  (if ab then a*b else 0) + (if ac then a*c else 0) + (if ad then a*d else 0) +
  (if bc then b*c else 0) + (if bd then b*d else 0) + (if cd then c*d else 0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem small_weights : ∀ a b c d : Fin 9,
    (a:ℕ)+b+c+d=8 → (a:ℕ)≠1 → (b:ℕ)≠1 → (c:ℕ)≠1 → (d:ℕ)≠1 →
    ∀ ab ac ad bc bd cd : Bool, let m := weightedEdges a b c d ab ac ad bc bd cd
    m<15 → m=0 ∨ m=4 ∨ m=6 ∨ m=8 ∨ m=9 ∨ m=12 := by decide

omit [Fintype V] in
private theorem weighted_four_sum (rep : Fin 4 → V) (w : Fin 4 → ℕ) :
    (∑ i, w i * ∑ j, if G.Adj (rep i) (rep j) then w j else 0) =
    2 * weightedEdges (w 0) (w 1) (w 2) (w 3)
       (decide (G.Adj (rep 0) (rep 1))) (decide (G.Adj (rep 0) (rep 2)))
       (decide (G.Adj (rep 0) (rep 3))) (decide (G.Adj (rep 1) (rep 2)))
       (decide (G.Adj (rep 1) (rep 3))) (decide (G.Adj (rep 2) (rep 3))) := by
  classical
  simp only [Fin.sum_univ_four,weightedEdges,decide_eq_true_eq,G.loopless.irrefl,if_false,
    G.adj_comm (rep 1) (rep 0),G.adj_comm (rep 2) (rep 0),G.adj_comm (rep 3) (rep 0),
    G.adj_comm (rep 2) (rep 1),G.adj_comm (rep 3) (rep 1),G.adj_comm (rep 3) (rep 2)]
  split_ifs <;> ring

private theorem eight_twin_masses (Z : Finset V) (zs : Z.card=8)
    (fiber : ∀ z ∈ Z, 2 ≤ (Z.filter (fun x => G.neighborFinset x=G.neighborFinset z)).card)
    (sparse : (∑ z ∈ Z, (G.neighborFinset z ∩ Z).card)<30) :
    let m := ∑ z ∈ Z, (G.neighborFinset z ∩ Z).card
    m=0 ∨ m=8 ∨ m=12 ∨ m=16 ∨ m=18 ∨ m=24 := by
  classical
  obtain ⟨label,rep,same,iff⟩ := four_twin_labels G Z zs fiber
  let N (x : V) := G.neighborFinset x
  let w (i : Fin 4) := (Z.filter (fun x => label x=i)).card
  have group (g : V → ℕ) (respect : ∀ x ∈ Z, g x=g (rep (label x))) :
      (∑ x ∈ Z, g x)=∑ i, w i*g (rep i) := by
    rw [← sum_fiberwise_of_maps_to (s:=Z) (t:=univ) (g:=label) (fun _ _ => mem_univ _) g]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (fun x hx => (respect x (mem_filter.mp hx).1).trans
        (congrArg (fun j => g (rep j)) (mem_filter.mp hx).2)),sum_const,Nat.nsmul_eq_mul]
  have total := group (fun _ => 1) (fun _ _ => rfl)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,zs,Fin.sum_univ_four] at total
  have noone (i) : w i≠1 := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(Z.filter (fun x => label x=i)).card by change 0<w i; omega)
    obtain ⟨xz,xi⟩ := mem_filter.mp hx
    have sub : Z.filter (fun y => N y=N x) ⊆ Z.filter (fun y => label y=i) := by
      intro y hy
      obtain ⟨yz,eq⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨yz,((iff y yz x xz).mpr eq).trans xi⟩
    have le := (fiber x xz).trans (card_le_card sub)
    change 2≤w i at le
    omega
  have row (v : V) : (N v ∩ Z).card=∑ i, if G.Adj v (rep i) then w i else 0 := by
    have eq (x) (hx : x ∈ Z) : G.Adj v x ↔ G.Adj v (rep (label x)) := by
      rw [G.adj_comm v x,G.adj_comm v (rep (label x)),← G.mem_neighborFinset,← G.mem_neighborFinset,same x hx]
    have h := group (fun x => if G.Adj v x then 1 else 0) (fun x hx => by rw [eq x hx])
    have seteq : Z.filter (fun x => G.Adj v x)=N v ∩ Z := by ext x; simp [N,and_comm]
    simpa only [sum_boole,Nat.cast_id,seteq,mul_ite,mul_one,mul_zero] using h
  have raw := group (fun x => (N x ∩ Z).card) (fun x hx => by
    change (G.neighborFinset x ∩ Z).card=_
    rw [same x hx])
  let A (i j : Fin 4) := decide (G.Adj (rep i) (rep j))
  let m := weightedEdges (w 0) (w 1) (w 2) (w 3) (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 3)
  have mass : (∑ x ∈ Z, (N x ∩ Z).card)=2*m := by
    calc
      _ = ∑ i, w i*(N (rep i) ∩ Z).card := raw
      _ = ∑ i, w i*∑ j, if G.Adj (rep i) (rep j) then w j else 0 :=
        sum_congr rfl fun i _ => congrArg (w i * ·) (row (rep i))
      _ = 2*m := weighted_four_sum G rep w
  let u (i) : Fin 9 := ⟨w i,by
    have le : w i≤8 := (card_le_card (filter_subset _ _)).trans zs.le
    omega⟩
  have choices := small_weights (u 0) (u 1) (u 2) (u 3) total.symm
    (noone 0) (noone 1) (noone 2) (noone 3) (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 3)
  change m<15 → _ at choices
  change (∑ x ∈ Z, (N x ∩ Z).card)<30 at sparse
  have h := choices (by omega)
  change m=0 ∨ m=4 ∨ m=6 ∨ m=8 ∨ m=9 ∨ m=12 at h
  change (∑ x ∈ Z, (N x ∩ Z).card)=0 ∨ (∑ x ∈ Z, (N x ∩ Z).card)=8 ∨
    (∑ x ∈ Z, (N x ∩ Z).card)=12 ∨ (∑ x ∈ Z, (N x ∩ Z).card)=16 ∨
    (∑ x ∈ Z, (N x ∩ Z).card)=18 ∨ (∑ x ∈ Z, (N x ∩ Z).card)=24
  omega

/-- With adjacent degree-seven vertices, an obstruction leaves just five
possible edge counts on the eight vertices outside their neighborhoods. The
sum in the statement counts each of those edges in both directions. -/
theorem adjacent_clean_frontier (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (a b : V) (edge : G.Adj a b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (bad : ¬ ∃ f : V → Bool, lossOn G univ f ≤ 34) :
    let Z := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let m := ∑ x ∈ Z, (G.neighborFinset x ∩ Z).card
    m=8 ∨ m=12 ∨ m=16 ∨ m=18 ∨ m=24 := by
  classical
  let N (x : V) := G.neighborFinset x
  let Z := (N a ∪ N b)ᶜ
  let m := ∑ x ∈ Z, (N x ∩ Z).card
  change m=8 ∨ m=12 ∨ m=16 ∨ m=18 ∨ m=24
  obtain ⟨zs,fiber,_⟩ := adjacent_clean_geometry G ht order mass a b edge da db others bad
  have sparse : m<30 := by
    by_contra! large
    exact bad (dense_adjacent_clean_cut G ht order mass a b edge da db others large)
  rcases eight_twin_masses G Z zs fiber sparse with zero|ok
  · have independent (x) (hx : x∈Z) (y) (hy : y∈Z) : ¬G.Adj x y := by
      intro xy
      have lo := card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,hy⟩⟩
      have le := single_le_sum (s:=Z) (f:=fun x => (N x ∩ Z).card) (fun _ _ => Nat.zero_le _) hx
      change 0<(N x ∩ Z).card at lo
      change m=0 at zero
      change (N x ∩ Z).card≤m at le
      omega
    have outside (x) (hx : x∈Z) : ¬G.Adj a x := fun ax =>
      (mem_compl.mp hx) (mem_union_left _ ((G.mem_neighborFinset _ _).mpr ax))
    have large : IndependentIn G (insert a Z) := by
      intro x hx y hy
      rcases mem_insert.mp hx with rfl|xz <;> rcases mem_insert.mp hy with rfl|yz
      · exact G.loopless.irrefl _
      · exact outside _ yz
      · exact fun h => outside _ xz h.symm
      · exact independent _ xz _ yz
    have cap (x) : G.degree x≤8 := by
      by_cases ea : x=a
      · rw [ea,da]; decide
      by_cases eb : x=b
      · rw [eb,db]; decide
      exact (others x ea eb).le
    have bound := obstruction_independent_bound G order mass cap bad (insert a Z) large
    have az : a∉Z := fun h => (mem_compl.mp h) (mem_union_right _ ((G.mem_neighborFinset _ _).mpr edge.symm))
    rw [card_insert_of_notMem az,zs] at bound
    omega
  · exact ok

#print axioms adjacent_clean_frontier

/-- The six exclusive vertices on each side have ten more edges between
them than lie in the outside eight-set. Each exclusive vertex has between
two and six outside neighbors, and disjoint outside rows determine the
edges between the two sides. -/
theorem adjacent_exclusive_profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (a b : V) (edge : G.Adj a b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (bad : ¬ ∃ f : V → Bool, lossOn G univ f ≤ 34) :
    let N (x : V) := G.neighborFinset x
    let P := (N a).erase b
    let Q := (N b).erase a
    let Z := (N a ∪ N b)ᶜ
    let S (x : V) := N x ∩ Z
    P.card=6 ∧ Q.card=6 ∧
      2*(∑ p ∈ P, (N p ∩ Q).card)=20+∑ z ∈ Z, (S z).card ∧
      (∀ p ∈ P, 2≤(S p).card ∧ (S p).card≤6 ∧ (S p).card+(N p ∩ Q).card=7) ∧
      (∀ q ∈ Q, 2≤(S q).card ∧ (S q).card≤6 ∧ (S q).card+(N q ∩ P).card=7) ∧
      (∀ p ∈ P, ∀ q ∈ Q, G.Adj p q ↔ Disjoint (S p) (S q)) := by
  classical
  let N (x : V) := G.neighborFinset x
  let P := (N a).erase b
  let Q := (N b).erase a
  let Z := (N a ∪ N b)ᶜ
  let S (x : V) := N x ∩ Z
  let m := incidences G Z Z
  have ba : b∈N a := (G.mem_neighborFinset _ _).mpr edge
  have ab : a∈N b := (G.mem_neighborFinset _ _).mpr edge.symm
  have dis : Disjoint (N a) (N b) := disjoint_left.mpr (fun x xa xb =>
    independent_neighbors G sat.prop a x b xa ba ((G.mem_neighborFinset _ _).mp xb).symm)
  have ps : P.card=6 := by simp [P,N,card_erase_of_mem ba,da]
  have qs : Q.card=6 := by simp [Q,N,card_erase_of_mem ab,db]
  obtain ⟨zs,fiber,high⟩ := adjacent_clean_geometry G sat.prop order mass a b edge da db others bad
  change Z.card=8 at zs
  have twin_size (v : V) : (S v).card≠1 ∧ (Z \ S v).card≠1 := by
    have alt {x y : V} : x∈N y ↔ y∈N x := by simp [N,G.adj_comm]
    have stable {x y : V} (hx : x∈Z) (hy : y∈Z) (eq : N y=N x) :
        y∈S v ↔ x∈S v := by
      simp only [S,mem_inter,hx,hy,and_true]
      rw [alt (x:=y),alt (x:=x),eq]
    have bound (T : Finset V) (sub : T⊆Z)
        (closed : ∀ x∈T, ∀ y∈Z, N y=N x → y∈T) : T.card≠1 := by
      intro one
      obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.card by omega)
      have inc : Z.filter (fun y => N y=N x) ⊆ T := fun y hy =>
        closed x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
      have le := (fiber x (sub hx)).trans (card_le_card inc)
      omega
    exact ⟨bound _ inter_subset_right (fun x hx y hy eq => (stable (mem_inter.mp hx).2 hy eq).mpr hx),
      bound _ sdiff_subset (fun x hx y hy eq => mem_sdiff.mpr
        ⟨hy,fun ys => (mem_sdiff.mp hx).2 ((stable (mem_sdiff.mp hx).1 hy eq).mp ys)⟩)⟩
  have side (u v : V) (uv : G.Adj u v)
      (W : Finset V) (wdef : W=(N v).erase u) (ws : W.card=6)
      (zdef : Z=(N u ∪ N v)ᶜ) (top : ∀ x ∈ (N u).erase v, G.degree x=8)
      (x : V) (hx : x∈(N u).erase v) :
      2≤(S x).card ∧ (S x).card≤6 ∧ (S x).card+(N x ∩ W).card=7 := by
    have xu := (mem_erase.mp hx).2
    have ux : u∈N x := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xu).symm
    have sameSide : ∀ y∈N x, y∉N u := fun y yx yu => independent_neighbors G sat.prop u x y xu yu
      ((G.mem_neighborFinset _ _).mp yx)
    have out : N x \ Z=insert u (N x ∩ W) := by
      ext y
      by_cases eq : y=u
      · subst y; simp [ux,zdef,show u∈N v from (G.mem_neighborFinset _ _).mpr uv.symm]
      · simp only [zdef,wdef,mem_sdiff,mem_compl,mem_union,not_not,mem_insert,eq,false_or,mem_inter,
          mem_erase,ne_eq,not_false_eq_true,true_and]
        exact and_congr_right fun yx => or_iff_right (sameSide y yx)
    have un : u∉N x ∩ W := fun h => (mem_erase.mp (wdef ▸ (mem_inter.mp h).2)).1 rfl
    have tally := card_sdiff_add_card_inter (N x) Z
    rw [out,card_insert_of_notMem un] at tally
    have dx : (N x).card=8 := (G.card_neighborFinset_eq_degree _).trans (top x hx)
    have le := (card_le_card (s:=N x ∩ W) inter_subset_right).trans ws.le
    have both := twin_size x
    have rem := card_sdiff_of_subset (show S x⊆Z from inter_subset_right)
    have sub := (card_le_card (show S x⊆Z from inter_subset_right)).trans zs.le
    change (N x ∩ W).card+1+(S x).card=(N x).card at tally
    omega
  have left := side a b edge Q rfl qs rfl (fun x hx => others x
    ((G.mem_neighborFinset _ _).mp (mem_erase.mp hx).2).ne.symm (mem_erase.mp hx).1)
  have right := side b a edge.symm P rfl ps (by simp only [Z,union_comm])
    (fun x hx => others x (mem_erase.mp hx).1 ((G.mem_neighborFinset _ _).mp (mem_erase.mp hx).2).ne.symm)
  have count (T U : Finset V) (six : T.card=6) (h : ∀ x∈T, (S x).card+(N x ∩ U).card=7) :
      incidences G T Z+incidences G T U=42 := by
    have g := sum_congr (s₁:=T) rfl h
    simpa only [incidences,S,N,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,six] using g
  have pcount := count P Q ps (fun x hx => (left x hx).2.2)
  have qcount := count Q P qs (fun x hx => (right x hx).2.2)
  have symm (T U : Finset V) : incidences G T U=incidences G U T := incidence_swap G T U
  rw [symm Q P] at qcount
  have partition (z) (hz : z∈Z) : (N z ∩ P).card+(N z ∩ Q).card+(S z).card=8 := by
    have none : z∉N a ∧ z∉N b := by simpa [Z] using hz
    have flip {x y : V} : x∈N y ↔ y∈N x := by simp [N,G.adj_comm]
    have trim (u v : V) (no : z∉N v) : N z ∩ (N u).erase v=N z ∩ N u := by
      ext x
      simp only [mem_inter,mem_erase,ne_eq]; grind [flip (x:=v) (y:=z)]
    have h := card_sdiff_add_card_inter (N z) Z
    have seteq : N z \ Z=N z ∩ (N a ∪ N b) := by ext x; simp only [Z,mem_sdiff,mem_compl,not_not,mem_inter]
    rw [seteq,inter_union_distrib_left,card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)] at h
    change (N z ∩ (N a).erase b).card+(N z ∩ (N b).erase a).card+(N z ∩ Z).card=8
    rw [trim a b none.2,trim b a none.1,h]
    exact (G.card_neighborFinset_eq_degree _).trans (high z hz)
  have all := sum_congr (s₁:=Z) rfl partition
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,zs] at all
  change incidences G Z P+incidences G Z Q+m=8*8 at all
  rw [symm Z P,symm Z Q] at all
  have zdef : (insert a (insert b (N a ∪ N b)))ᶜ=Z := by
    rw [insert_eq_of_mem (mem_union_left _ ba),insert_eq_of_mem (mem_union_right _ ab)]
  refine ⟨ps,qs,show 2*incidences G P Q=20+m by omega,left,right,?_⟩
  intro p hp q hq
  have xp := (mem_erase.mp hp).2
  have xq := (mem_erase.mp hq).2
  have adj := exclusive_iff_disjoint G sat a b p q (mem_sdiff.mpr ⟨xp,disjoint_left.mp dis xp⟩)
      (mem_sdiff.mpr ⟨xq,disjoint_right.mp dis xq⟩)
  change G.Adj p q ↔ Disjoint (N p ∩ (insert a (insert b (N a ∪ N b)))ᶜ)
    (N q ∩ (insert a (insert b (N a ∪ N b)))ᶜ) at adj
  simpa only [zdef] using adj

#print axioms adjacent_exclusive_profile

private theorem twice_induced_edges (Z : Finset V) :
    (∑ x ∈ Z, (G.neighborFinset x ∩ Z).card)=2*(G.induce (Z : Set V)).edgeFinset.card := by
  classical
  have degree (v : Z) : (G.induce (Z:Set V)).degree v=(G.neighborFinset v.val ∩ Z).card := by
    have h := congrArg Finset.card (G.map_neighborFinset_induce (s:=(Z:Set V)) v)
    simp only [card_map,SimpleGraph.card_neighborFinset_eq_degree] at h
    convert! h using 2
    simp
  rw [← (G.induce (Z:Set V)).sum_degrees_eq_twice_card_edges]
  simp_rw [degree]
  convert! (sum_coe_sort Z (fun x => (G.neighborFinset x ∩ Z).card)).symm using 2

/-- In the maximum-degree-eight layer, each surviving obstruction has
two adjacent degree-seven vertices. The outside edge count m and the
exclusive cross-edge count are restricted to five pairs (m,m+10). -/
theorem cap_eight_five_edge_counts (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x ≤ 8)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      ∃ a b : V, G.Adj a b ∧ G.degree a=7 ∧ G.degree b=7 ∧
        (∀ x, x≠a → x≠b → G.degree x=8) ∧
        let N (x : V) := G.neighborFinset x
        let P := (N a).erase b
        let Q := (N b).erase a
        let Z := (N a ∪ N b)ᶜ
        let m := (G.induce (Z : Set V)).edgeFinset.card
        (m=4 ∨ m=6 ∨ m=8 ∨ m=9 ∨ m=12) ∧
        (∑ p ∈ P, (N p ∩ Q).card)=m+10 := by
  classical
  by_cases ok : ∃ f : V → Bool, lossOn G univ f ≤ 34
  · exact Or.inl ok
  obtain ⟨a,b,edge,da,db,other⟩ := (cap_eight_adjacent_sevens G sat order mass cap types).resolve_left ok
  refine Or.inr ⟨a,b,edge,da,db,other,?_⟩
  let N (x : V) := G.neighborFinset x
  let Z := (N a ∪ N b)ᶜ
  let P := (N a).erase b
  let Q := (N b).erase a
  let m := (G.induce (Z : Set V)).edgeFinset.card
  let E := ∑ p ∈ P, (N p ∩ Q).card
  have double := twice_induced_edges G Z
  let t := ∑ z ∈ Z, (N z ∩ Z).card
  change t=2*m at double
  have cases := adjacent_clean_frontier G sat.prop order mass a b edge da db other ok
  change t=8 ∨ t=12 ∨ t=16 ∨ t=18 ∨ t=24 at cases
  have e := (adjacent_exclusive_profile G sat order mass a b edge da db other ok).2.2.1
  change 2*E=20+t at e
  change (m=4 ∨ m=6 ∨ m=8 ∨ m=9 ∨ m=12) ∧ E=m+10
  omega

#print axioms cap_eight_five_edge_counts

/-- The five nonempty subsets of three labels that avoid the edge 0--1. -/
private def threeMask : Fin 5 → Finset (Fin 3) :=
  ![{0},{1},{2},{0,2},{1,2}]

private theorem threeMask_complete : ∀ R : Finset (Fin 3), R≠∅ →
    ¬(0∈R ∧ 1∈R) → ∃ i : Fin 5, threeMask i=R := by decide

private def threeAllowed (w : Fin 3 → ℕ) (extra : Fin 5) : Finset (Fin 5) :=
  univ.filter fun i =>
    (∑ j ∈ threeMask i, w j) +
    (univ.filter (fun k : Fin 5 => Disjoint (threeMask k) (threeMask i))).card +
    (if Disjoint (threeMask extra) (threeMask i) then 1 else 0) = 7

set_option maxRecDepth 8000 in
private theorem threeAllowed_bound : ∀ a b c : Fin 9,
    (a:ℕ)+b+c=8 → 2≤(a:ℕ) → 2≤(b:ℕ) → ∀ k, (threeAllowed ![(a:ℕ),b,c] k).card≤2 := by
  decide

private theorem image_bound_of_fibers {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (T : Finset α) (f : α → β) (g : α → γ)
    (same : ∀ x∈T, ∀ y∈T, f x=f y → g x=g y) : (T.image g).card≤(T.image f).card := by
  classical
  by_cases empty : T=∅
  · simp [empty]
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr empty
  let decode (v : β) := g (if h : ∃ x∈T, f x=v then h.choose else t)
  apply card_le_card_of_surjOn decode
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have hit : ∃ y∈T, f y=f x := ⟨x,hx,rfl⟩
  refine ⟨f x,mem_image_of_mem _ hx,?_⟩
  simpa only [decode,dif_pos hit] using same _ hit.choose_spec.1 x hx hit.choose_spec.2

/-- Six vertices representing all five row types carry one duplicate. -/
private theorem five_and_one {α : Type*} (P : Finset α) (row : α → Fin 5)
    (six : P.card=6) (full : (P.image row).card=5) :
    ∃ k : Fin 5, ∀ (test : Fin 5 → Bool),
      (P.filter (fun x => test (row x)=true)).card =
      (univ.filter (fun i : Fin 5 => test i=true)).card + (if test k then 1 else 0) := by
  classical
  let n (i : Fin 5) := (P.filter (fun x => row x=i)).card
  have surj : P.image row=univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using full.ge)
  have pos (i) : 1≤n i := by
    obtain ⟨x,hx,e⟩ := mem_image.mp (show i∈P.image row from surj ▸ mem_univ i)
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
  have total : (∑ i, n i)=6 := (card_eq_sum_card_fiberwise (s:=P) (t:=univ)
    (f:=row) (fun _ _ => mem_univ _)).symm.trans six
  obtain ⟨k,hk⟩ : ∃ i, 2≤n i := by
    by_contra! no
    have eq (i : Fin 5) : n i=1 := by have := pos i; have := no i; omega
    simp [eq] at total
  have extra (i) : n i=1+(if i=k then 1 else 0) := by
    have rest := sum_erase_add univ n (mem_univ k)
    have four := sum_le_sum (s:=univ.erase k) (fun j _ => pos j)
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ k),card_univ,Fintype.card_fin] at four
    by_cases e : i=k
    · subst i; simp only [if_true]; omega
    have mem : i∈univ.erase k := mem_erase.mpr ⟨e,mem_univ _⟩
    have smaller := sum_erase_add (univ.erase k) n mem
    have three := sum_le_sum (s:=(univ.erase k).erase i) (fun j _ => pos j)
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem mem,card_erase_of_mem (mem_univ k),
      card_univ,Fintype.card_fin] at three
    have := pos i
    simp only [if_neg e]; omega
  refine ⟨k,fun test => ?_⟩
  let F := univ.filter (fun i : Fin 5 => test i=true)
  have count := sum_card_fiberwise_eq_card_filter P F row
  have seteq : P.filter (fun x => row x ∈ F)=P.filter (fun x => test (row x)=true) := by
    ext x; simp [F]
  rw [seteq] at count
  change (∑ i ∈ F, n i)=_ at count
  rw [← count,sum_congr rfl (fun i _ => extra i),sum_add_distrib]
  simp [F]

private theorem three_mask_capacity {α : Type*} (P Q : Finset α) (row : α → Fin 5)
    (w : Fin 3 → ℕ) (total : w 0+w 1+w 2=8) (a : 2≤w 0) (b : 2≤w 1)
    (ps : P.card=6) (qs : Q.card=6)
    (left : ∀ x∈P, (∑ j ∈ threeMask (row x),w j)+
      (Q.filter (fun y => Disjoint (threeMask (row x)) (threeMask (row y)))).card=7)
    (right : ∀ y∈Q, (∑ j ∈ threeMask (row y),w j)+
      (P.filter (fun x => Disjoint (threeMask (row x)) (threeMask (row y)))).card=7) :
    (P.image row).card+(Q.image row).card≤8 := by
  classical
  have bound (T U : Finset α) (ts : T.card=6) (all : (T.image row).card=5)
      (h : ∀ y∈U, (∑ j ∈ threeMask (row y),w j)+
        (T.filter (fun x => Disjoint (threeMask (row x)) (threeMask (row y)))).card=7) :
      (U.image row).card≤2 := by
    obtain ⟨k,hk⟩ := five_and_one T row ts all
    have sub : U.image row ⊆ threeAllowed w k := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      have count := hk (fun i => decide (Disjoint (threeMask i) (threeMask (row y))))
      simp only [decide_eq_true_eq] at count
      have eq := h y hy
      rw [count] at eq
      exact mem_filter.mpr ⟨mem_univ _,by simpa [Nat.add_assoc] using eq⟩
    have e : w=![w 0,w 1,w 2] := by funext i; fin_cases i <;> rfl
    have small := threeAllowed_bound ⟨w 0,by omega⟩ ⟨w 1,by omega⟩ ⟨w 2,by omega⟩ total a b k
    exact (card_le_card sub).trans (by simpa only [← e] using small)
  have p : (P.image row).card≤5 := card_le_univ _
  have q : (Q.image row).card≤5 := card_le_univ _
  by_cases pf : (P.image row).card=5
  · have := bound P Q ps pf right; omega
  by_cases qf : (Q.image row).card=5
  · have := bound Q P qs qf (fun x hx => by simpa only [disjoint_comm] using left x hx)
    omega
  omega

/-- Within either exclusive side the outside row determines the whole
neighborhood, so only one type per row contributes to the global count. -/
private theorem adjacent_type_bound (ht : G.CliqueFree 3) (a b : V)
    (N : V → Finset V) (ndef : ∀ x, N x=G.neighborFinset x)
    (P Q Z : Finset V) (pd : P=(N a).erase b) (qd : Q=(N b).erase a)
    (zd : Z=(N a ∪ N b)ᶜ) (S : V → Finset V) (sd : ∀ x, S x=N x ∩ Z)
    (rule : ∀ p∈P, ∀ q∈Q, G.Adj p q ↔ Disjoint (S p) (S q)) :
    (univ.image N).card ≤ 2+(Z.image N).card+(P.image S).card+(Q.image S).card := by
  classical
  have mem (x y) : y∈N x ↔ G.Adj x y := by rw [ndef,G.mem_neighborFinset]
  have side (u v : V) (T U : Finset V) (td : T=(N u).erase v) (ud : U=(N v).erase u)
      (zd' : Z=(N u ∪ N v)ᶜ) (r : ∀ x∈T, ∀ y∈U, G.Adj x y ↔ Disjoint (S x) (S y)) :
      (T.image N).card≤(T.image S).card := by
    apply image_bound_of_fibers
    intro x hx y hy eq
    have xu := (mem u x).mp (mem_erase.mp (td ▸ hx)).2
    have yu := (mem u y).mp (mem_erase.mp (td ▸ hy)).2
    ext z
    by_cases zu : z=u
    · subst z; exact iff_of_true ((mem x u).mpr xu.symm) ((mem y u).mpr yu.symm)
    by_cases zz : z∈Z
    · have h := congrArg (fun t : Finset V => z∈t) eq
      simpa [sd,zz] using Iff.of_eq h
    by_cases zv : z∈N v
    · have m : z∈U := ud ▸ mem_erase.mpr ⟨zu,zv⟩
      rw [mem,mem,r x hx z m,r y hy z m,eq]
    · have n : z∈N u := by
        have out : z∈N u ∪ N v := by simpa only [zd',notMem_compl] using zz
        exact (mem_union.mp out).resolve_right zv
      have nz := (mem u z).mp n
      rw [mem,mem]
      exact iff_of_false (fun xz => ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨xu,nz,xz⟩))
        (fun yz => ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨yu,nz,yz⟩))
  have l := side a b P Q pd qd zd rule
  have r := side b a Q P qd pd (by rw [zd,union_comm]) (fun x hx y hy =>
    (G.adj_comm _ _).trans ((rule y hy x hx).trans disjoint_comm))
  let K : Finset V := {a,b}
  have all : univ=K ∪ Z ∪ P ∪ Q := by
    ext x; simp only [mem_univ,true_iff,K,mem_union,mem_insert,mem_singleton,pd,qd,zd,mem_compl,mem_erase]
    tauto
  have k : (K.image N).card≤2 := card_image_le.trans (show K.card≤2 from card_le_two)
  have upper : (univ.image N).card≤(K.image N).card+(Z.image N).card+(P.image N).card+(Q.image N).card := by
    rw [all]; simp only [image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)
  omega

/-- Compressing outside rows by equal open neighborhoods preserves
their sizes (with class weights), their equality and their disjointness. -/
private theorem row_compression {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Finset V) (tag : V → ι)
    (twins : ∀ x∈Z, ∀ y∈Z, tag x=tag y → G.neighborFinset x=G.neighborFinset y) :
    let S (x : V) := G.neighborFinset x ∩ Z
    let R (x : V) := (S x).image tag
    let w (i : ι) := (Z.filter (fun z => tag z=i)).card
    (∀ x, (S x).card=∑ i ∈ R x, w i) ∧
    (∀ x y, R x=R y → S x=S y) ∧
    (∀ x y, Disjoint (S x) (S y) ↔ Disjoint (R x) (R y)) := by
  classical
  let S (x : V) := G.neighborFinset x ∩ Z
  let R (x : V) := (S x).image tag
  have rel {x y} : x∈G.neighborFinset y ↔ y∈G.neighborFinset x := by simp [G.adj_comm]
  have lift (x z) (hz : z∈Z) : z∈S x ↔ tag z∈R x := by
    refine ⟨fun h => mem_image_of_mem _ h,fun h => ?_⟩
    obtain ⟨u,hu,eq⟩ := mem_image.mp h
    obtain ⟨ux,uz⟩ := mem_inter.mp hu
    exact mem_inter.mpr ⟨rel.mpr ((twins u uz z hz eq) ▸ rel.mp ux),hz⟩
  refine ⟨?_,?_,?_⟩
  · intro x
    change (S x).card=∑ i ∈ R x, _
    rw [card_eq_sum_card_image tag (S x)]
    apply sum_congr rfl
    intro i hi
    congr 1
    ext z
    simp only [mem_filter]
    exact ⟨fun ⟨s,e⟩ => ⟨(mem_inter.mp s).2,e⟩,fun ⟨zZ,e⟩ => ⟨(lift x z zZ).mpr (e ▸ hi),e⟩⟩
  · intro x y eq
    ext z
    by_cases hz : z∈Z
    · change R x=R y at eq
      change z∈S x ↔ z∈S y; rw [lift _ _ hz,lift _ _ hz,eq]
    · simp [hz]
  · intro x y
    constructor
    · intro dis
      refine disjoint_left.mpr (fun i ix iy => ?_)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ix
      exact disjoint_left.mp dis hz ((lift y z (mem_inter.mp hz).2).mpr iy)
    · intro dis
      exact disjoint_left.mpr fun z zx zy =>
        disjoint_left.mp dis (mem_image_of_mem _ zx) (mem_image_of_mem _ zy)

private theorem three_class_rows (ht : G.CliqueFree 3) (Z : Finset V) (zs : Z.card=8)
    (u v : V) (uz : u∈Z) (vz : v∈Z) (uv : G.Adj u v)
    (few : (Z.image (fun x => G.neighborFinset x)).card≤3)
    (fiber : ∀ z∈Z, 2≤(Z.filter (fun x => G.neighborFinset x=G.neighborFinset z)).card) :
    let S (x : V) := G.neighborFinset x ∩ Z
    ∃ (w : Fin 3 → ℕ) (row : V → Fin 5),
      w 0+w 1+w 2=8 ∧ 2≤w 0 ∧ 2≤w 1 ∧
      (∀ x, (S x).Nonempty → (S x).card=∑ i ∈ threeMask (row x),w i) ∧
      (∀ x y, (S x).Nonempty → (S y).Nonempty → row x=row y → S x=S y) ∧
      (∀ x y, (S x).Nonempty → (S y).Nonempty →
        (Disjoint (S x) (S y) ↔ Disjoint (threeMask (row x)) (threeMask (row y)))) := by
  classical
  let N (x : V) := G.neighborFinset x
  let S (x : V) := N x ∩ Z
  let J := Z.image N
  have ne : N u≠N v := by
    intro e
    have vv : v∈N v := e ▸ (show v∈N u from (G.mem_neighborFinset _ _).mpr uv)
    exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp vv)
  let tag (z : V) : Fin 3 := if N z=N u then 0 else if N z=N v then 1 else 2
  have twin (x) (hx : x∈Z) (y) (hy : y∈Z) (eq : tag x=tag y) : N x=N y := by
    by_contra diff
    by_cases xu : N x=N u <;> by_cases yu : N y=N u <;> by_cases xv : N x=N v <;> by_cases yv : N y=N v <;>
      simp_all [tag]
    have inc : ({N x,N y,N u,N v} : Finset (Finset V)) ⊆ J := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,mem_image_of_mem _ uz,mem_image_of_mem _ vz⟩
    have h := (card_le_card inc).trans few
    simp [diff,xu,yu,xv,yv,ne] at h
  let R (x : V) := (S x).image tag
  let w (i : Fin 3) := (Z.filter (fun x => tag x=i)).card
  obtain ⟨mass,same,apart⟩ := row_compression G Z tag twin
  have zero : tag u=0 := by simp [tag]
  have one : tag v=1 := by simp [tag,ne.symm]
  have weights (x) (hx : x∈Z) : 2≤w (tag x) := by
    apply (fiber x hx).trans (card_le_card ?_)
    intro y hy
    obtain ⟨yz,e⟩ := mem_filter.mp hy
    change N y=N x at e
    exact mem_filter.mpr ⟨yz,by simp only [tag,e]⟩
  have no (x) : ¬(0∈R x ∧ 1∈R x) := by
    rintro ⟨h₀,h₁⟩
    obtain ⟨z,zx,eq⟩ := mem_image.mp h₀
    obtain ⟨t,tx,et⟩ := mem_image.mp h₁
    have zu := twin z (mem_inter.mp zx).2 u uz (eq.trans zero.symm)
    have tv := twin t (mem_inter.mp tx).2 v vz (et.trans one.symm)
    have rel {k l} : k∈N l ↔ l∈N k := by simp [N,G.adj_comm]
    have xu : x∈N u := zu ▸ rel.mp (mem_inter.mp zx).1
    have xv : x∈N v := tv ▸ rel.mp (mem_inter.mp tx).1
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(G.mem_neighborFinset _ _).mp xu,(G.mem_neighborFinset _ _).mp xv⟩)
  have found (x) (h : (S x).Nonempty) : ∃ i, threeMask i=R x :=
    threeMask_complete (R x) (h.image tag).ne_empty (no x)
  let row (x : V) := if h : (S x).Nonempty then (found x h).choose else 0
  have spec (x) (hx : (S x).Nonempty) : threeMask (row x)=R x := by
    simp only [row,dif_pos hx]; exact (found x hx).choose_spec
  have total := card_eq_sum_card_fiberwise (s:=Z) (t:=univ) (f:=tag) (fun _ _ => mem_univ _)
  change Z.card=∑ i, w i at total
  rw [zs,Fin.sum_univ_three] at total
  refine ⟨w,row,total.symm,zero ▸ weights u uz,one ▸ weights v vz,?_,?_,?_⟩
  · intro x hx; rw [spec x hx]; exact mass x
  · intro x y hx hy e
    exact same x y ((spec x hx).symm.trans ((congrArg threeMask e).trans (spec y hy)))
  · intro x y hx hy
    rw [spec x hx,spec y hy]; exact apart x y

/-- In a cut obstruction the eight outside vertices have four different
open neighborhoods. Each such neighborhood is shared by exactly two of them. -/
theorem adjacent_four_twin_pairs (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (a b : V) (edge : G.Adj a b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (types : 14≤(univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬∃ f : V → Bool, lossOn G univ f≤34) :
    let N (x : V) := G.neighborFinset x
    let Z := (N a ∪ N b)ᶜ
    (Z.image N).card=4 ∧ ∀ z∈Z, (Z.filter (fun x => N x=N z)).card=2 := by
  classical
  let N (x : V) := G.neighborFinset x
  let P := (N a).erase b
  let Q := (N b).erase a
  let Z := (N a ∪ N b)ᶜ
  let S (x : V) := N x ∩ Z
  let J := Z.image N
  obtain ⟨zs,fiber,_⟩ := adjacent_clean_geometry G sat.prop order mass a b edge da db others bad
  change Z.card=8 at zs
  obtain ⟨ps,qs,_,left,right,rule⟩ := adjacent_exclusive_profile G sat order mass a b edge da db others bad
  have low := adjacent_type_bound G sat.prop a b N (fun _ => rfl) P Q Z rfl rfl rfl S (fun _ => rfl) rule
  have min (t) (ht : t∈J) : 2≤(Z.filter (fun x => N x=t)).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht; exact fiber x hx
  have total := (card_eq_sum_card_image N Z).symm
  change (∑ t∈J, (Z.filter (fun x => N x=t)).card)=Z.card at total
  rw [zs] at total
  have upper := sum_le_sum min
  rw [sum_const,Nat.nsmul_eq_mul,total] at upper
  have four : J.card=4 := by
    by_contra h
    have few : J.card≤3 := by omega
    obtain ⟨u,uz,v,vz,uv⟩ : ∃ u∈Z, ∃ v∈Z, G.Adj u v := by
      by_contra! none
      have z (x) (hx : x∈Z) : N x ∩ Z=∅ := eq_empty_iff_forall_notMem.mpr
        fun y hy => none x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
      have zero : (∑ x∈Z, (N x ∩ Z).card)=0 := sum_eq_zero fun x hx => by rw [z x hx,card_empty]
      have h := adjacent_clean_frontier G sat.prop order mass a b edge da db others bad
      change (∑ x∈Z, (N x ∩ Z).card)=8 ∨ (∑ x∈Z, (N x ∩ Z).card)=12 ∨
        (∑ x∈Z, (N x ∩ Z).card)=16 ∨ (∑ x∈Z, (N x ∩ Z).card)=18 ∨ (∑ x∈Z, (N x ∩ Z).card)=24 at h
      omega
    obtain ⟨w,row,tw,wu,wv,weight,decode,apart⟩ := three_class_rows G sat.prop Z zs u v uz vz uv few fiber
    have nonL (x) (hx : x∈P) : (S x).Nonempty := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0<2) (left x hx).1)
    have nonR (x) (hx : x∈Q) : (S x).Nonempty := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0<2) (right x hx).1)
    have cross (x) (hx : x∈P) (y) (hy : y∈Q) : G.Adj x y ↔ Disjoint (threeMask (row x)) (threeMask (row y)) :=
      (rule x hx y hy).trans (apart x y (nonL x hx) (nonR y hy))
    have lp (x) (hx : x∈P) : N x ∩ Q=Q.filter (fun y => Disjoint (threeMask (row x)) (threeMask (row y))) := by
      ext y; simp only [mem_inter,mem_filter,N,G.mem_neighborFinset]
      exact ⟨fun ⟨e,hy⟩ => ⟨hy,(cross x hx y hy).mp e⟩,fun ⟨hy,e⟩ => ⟨(cross x hx y hy).mpr e,hy⟩⟩
    have rq (y) (hy : y∈Q) : N y ∩ P=P.filter (fun x => Disjoint (threeMask (row x)) (threeMask (row y))) := by
      ext x; simp only [mem_inter,mem_filter,N,G.mem_neighborFinset,G.adj_comm y x]
      exact ⟨fun ⟨e,hx⟩ => ⟨hx,(cross x hx y hy).mp e⟩,fun ⟨hx,e⟩ => ⟨(cross x hx y hy).mpr e,hx⟩⟩
    have leftEq (x) (hx : x∈P) := (left x hx).2.2
    have rightEq (y) (hy : y∈Q) := (right y hy).2.2
    have cap := three_mask_capacity P Q row w tw wu wv ps qs
      (fun x hx => by have h := leftEq x hx; change (S x).card+(N x ∩ Q).card=7 at h
                      rw [← weight x (nonL x hx),← lp x hx]; exact h)
      (fun y hy => by have h := rightEq y hy; change (S y).card+(N y ∩ P).card=7 at h
                      rw [← weight y (nonR y hy),← rq y hy]; exact h)
    have localL := image_bound_of_fibers P row S (fun x hx y hy => decode x y (nonL x hx) (nonL y hy))
    have localR := image_bound_of_fibers Q row S (fun x hx y hy => decode x y (nonR x hx) (nonR y hy))
    change (univ.image N).card≤2+J.card+(P.image S).card+(Q.image S).card at low
    change 14≤(univ.image N).card at types
    omega
  refine ⟨four,fun x hx => ?_⟩
  have t : N x∈J := mem_image_of_mem _ hx
  have other := sum_le_sum (s:=J.erase (N x)) (fun j hj => min j (mem_of_mem_erase hj))
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem t,four] at other
  have rest := sum_erase_add J (fun j => (Z.filter (fun y => N y=j)).card) t
  have lo := min _ t
  rw [total] at rest
  change (Z.filter (fun y => N y=N x)).card=2
  omega

#print axioms adjacent_four_twin_pairs

/-- Four equal-neighborhood pairs compress the outside graph to a graph
on four labeled vertices. The six exclusive vertices on each side give
independent rows in that graph. Opposite rows are linked precisely when
disjoint, and the two sides together need at least eight row types. -/
theorem adjacent_four_row_model (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (a b : V) (edge : G.Adj a b)
    (da : G.degree a=7) (db : G.degree b=7) (others : ∀ x, x≠a → x≠b → G.degree x=8)
    (types : 14≤(univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬∃ f : V → Bool, lossOn G univ f≤34) :
    let N (x : V) := G.neighborFinset x
    let P := (N a).erase b
    let Q := (N b).erase a
    let Z := (N a ∪ N b)ᶜ
    ∃ (rep : Fin 4 → V) (tag : V → Fin 4),
      let H := G.comap rep
      let R (x : V) := (N x ∩ Z).image tag
      (∀ i, rep i∈Z ∧ tag (rep i)=i ∧ (Z.filter (fun z => tag z=i)).card=2) ∧
      (∀ z∈Z, N z=N (rep (tag z))) ∧
      (G.induce (Z:Set V)).edgeFinset.card=4*H.edgeFinset.card ∧
      (∀ x, ∀ i∈R x, ∀ j∈R x, ¬ H.Adj i j) ∧
      (∀ p∈P, ∀ q∈Q, G.Adj p q ↔ Disjoint (R p) (R q)) ∧
      (∀ p∈P, 1≤(R p).card ∧ (R p).card≤3 ∧ 2*(R p).card+
        (Q.filter (fun q => Disjoint (R p) (R q))).card=7) ∧
      (∀ q∈Q, 1≤(R q).card ∧ (R q).card≤3 ∧ 2*(R q).card+
        (P.filter (fun p => Disjoint (R p) (R q))).card=7) ∧
      8≤(P.image R).card+(Q.image R).card := by
  classical
  let N (x : V) := G.neighborFinset x
  let P := (N a).erase b
  let Q := (N b).erase a
  let Z := (N a ∪ N b)ᶜ
  let S (x : V) := N x ∩ Z
  let J := Z.image N
  obtain ⟨four,pairs⟩ := adjacent_four_twin_pairs G sat order mass a b edge da db others types bad
  let e : Fin 4 ≃ J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans four)).symm
  have witness (i : Fin 4) : ∃ z∈Z, N z=(e i).val := mem_image.mp (e i).property
  choose rep inside spec using witness
  let tag (x : V) := if h : x∈Z then e.symm ⟨N x,mem_image_of_mem _ h⟩ else 0
  have tag_iff (x) (hx : x∈Z) (i) : tag x=i ↔ N x=N (rep i) := by
    simp only [tag,dif_pos hx,spec]
    exact ⟨fun h => congrArg Subtype.val ((e.apply_symm_apply _).symm.trans (congrArg e h)),
      fun h => e.symm_apply_eq.mpr (Subtype.ext h)⟩
  have twin (x) (hx : x∈Z) := (tag_iff x hx (tag x)).mp rfl
  have weights (i) : (Z.filter (fun x => tag x=i)).card=2 := by
    rw [← pairs _ (inside i)]
    congr 1; ext x
    simp only [mem_filter]
    exact and_congr_right fun hx => tag_iff x hx i
  let R (x : V) := (S x).image tag
  let H := G.comap rep
  obtain ⟨sizes,recover,apart⟩ := row_compression G Z tag (fun x hx y hy h =>
    (tag_iff x hx (tag y)).mp h |>.trans (twin y hy).symm)
  have double (x) : (S x).card=2*(R x).card := by
    have h := sizes x
    change (S x).card=∑ i∈R x, (Z.filter (fun z => tag z=i)).card at h
    simpa only [weights,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] using h
  have members (x i) : i∈R x ↔ G.Adj x (rep i) := by
    have flip {s t : V} : s∈N t ↔ t∈N s := by simp [N,G.adj_comm]
    constructor
    · intro h; obtain ⟨z,m,t⟩ := mem_image.mp h
      have eq := (tag_iff z (mem_inter.mp m).2 i).mp t
      exact ((G.mem_neighborFinset _ _).mp (show x∈N (rep i) from eq ▸ flip.mp (mem_inter.mp m).1)).symm
    · intro h
      exact mem_image.mpr ⟨rep i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,inside i⟩,
        (tag_iff _ (inside i) i).mpr rfl⟩
  have deg (i) : (R (rep i)).card=H.degree i := by
    rw [← H.card_neighborFinset_eq_degree]
    congr 1
    ext j
    exact (members (rep i) j).trans (H.mem_neighborFinset _ _).symm
  have twice : (G.induce (Z:Set V)).edgeFinset.card=4*H.edgeFinset.card := by
    have grouped := sum_fiberwise_of_maps_to (s:=Z) (t:=univ) (g:=tag)
      (fun _ _ => mem_univ _) (fun z => (S z).card)
    have row (i) : (∑ z∈Z.filter (fun x => tag x=i), (S z).card)=4*H.degree i := by
      have eq (z) (hz : z∈Z.filter (fun x => tag x=i)) : (S z).card=(S (rep i)).card := by
        have h := (tag_iff z (mem_filter.mp hz).1 i).mp (mem_filter.mp hz).2
        simp only [S,h]
      rw [sum_congr rfl eq,sum_const,Nat.nsmul_eq_mul,weights,double,deg]
      omega
    rw [sum_congr rfl (fun i _ => row i),← mul_sum,H.sum_degrees_eq_twice_card_edges] at grouped
    have d := twice_induced_edges G Z
    change (∑ z∈Z, (S z).card)=_ at d
    omega
  obtain ⟨_,_,_,left,right,rule⟩ := adjacent_exclusive_profile G sat order mass a b edge da db others bad
  have cross (p) (hp : p∈P) (q) (hq : q∈Q) : G.Adj p q ↔ Disjoint (R p) (R q) :=
    (rule p hp q hq).trans (apart p q)
  have l (p) (hp : p∈P) : N p ∩ Q=Q.filter (fun q => Disjoint (R p) (R q)) := by
    ext q; simp only [N,mem_inter,mem_filter,G.mem_neighborFinset]
    exact ⟨fun ⟨h,hq⟩ => ⟨hq,(cross p hp q hq).mp h⟩,fun ⟨hq,h⟩ => ⟨(cross p hp q hq).mpr h,hq⟩⟩
  have r (q) (hq : q∈Q) : N q ∩ P=P.filter (fun p => Disjoint (R p) (R q)) := by
    ext p; simp only [N,mem_inter,mem_filter,G.mem_neighborFinset,G.adj_comm q p]
    exact ⟨fun ⟨h,hp⟩ => ⟨hp,(cross p hp q hq).mp h⟩,fun ⟨hp,h⟩ => ⟨(cross p hp q hq).mpr h,hp⟩⟩
  refine ⟨rep,tag,fun i => ⟨inside i,(tag_iff _ (inside i) i).mpr rfl,weights i⟩,twin,twice,?_,cross,?_,?_,?_⟩
  · intro x i hi j hj ij
    exact sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(members x i).mp hi,(members x j).mp hj,ij⟩)
  · intro p hp
    have h := left p hp
    change 2≤(S p).card ∧ (S p).card≤6 ∧ (S p).card+(N p ∩ Q).card=7 at h
    obtain ⟨lo,hi,eq⟩ := h
    rw [double] at lo hi eq
    rw [l p hp] at eq
    exact ⟨show 1≤(R p).card by omega,show (R p).card≤3 by omega,eq⟩
  · intro q hq
    have h := right q hq
    change 2≤(S q).card ∧ (S q).card≤6 ∧ (S q).card+(N q ∩ P).card=7 at h
    obtain ⟨lo,hi,eq⟩ := h
    rw [double] at lo hi eq
    rw [r q hq] at eq
    exact ⟨show 1≤(R q).card by omega,show (R q).card≤3 by omega,eq⟩
  · have bound := adjacent_type_bound G sat.prop a b N (fun _ => rfl) P Q Z rfl rfl rfl S (fun _ => rfl) rule
    have lcap := image_bound_of_fibers P R S (fun x _ y _ => recover x y)
    have rcap := image_bound_of_fibers Q R S (fun x _ y _ => recover x y)
    change 14≤(univ.image N).card at types
    change (Z.image N).card=4 at four
    change 8≤(P.image R).card+(Q.image R).card
    omega

#print axioms adjacent_four_row_model

/-- At 87 edges and maximum degree eight, only outside edge counts four,
eight and twelve can survive the seventeen-edge cut bound. -/
theorem cap_eight_paired_counts (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤8)
    (types : 14≤(univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f≤34) ∨
      ∃ a b : V, G.Adj a b ∧ G.degree a=7 ∧ G.degree b=7 ∧ (∀ x, x≠a → x≠b → G.degree x=8) ∧
        let N (x : V) := G.neighborFinset x
        let Z := (N a ∪ N b)ᶜ
        let m := (G.induce (Z:Set V)).edgeFinset.card
        (m=4 ∨ m=8 ∨ m=12) ∧ (Z.image N).card=4 ∧
          ∀ z∈Z, (Z.filter (fun x => N x=N z)).card=2 := by
  classical
  by_cases ok : ∃ f : V → Bool, lossOn G univ f≤34
  · exact Or.inl ok
  obtain ⟨a,b,edge,da,db,other,counts,_⟩ := (cap_eight_five_edge_counts G sat order mass cap types).resolve_left ok
  obtain ⟨rep,_,_,_,eq,_⟩ := adjacent_four_row_model G sat order mass a b edge da db other types ok
  obtain ⟨four,pair⟩ := adjacent_four_twin_pairs G sat order mass a b edge da db other types ok
  exact Or.inr ⟨a,b,edge,da,db,other,by dsimp only at counts eq ⊢; omega,four,pair⟩

#print axioms cap_eight_paired_counts

/-!
## Classification of the four-pair model (written proof)

The following argument connects `adjacent_four_row_model` to `PairStar.cut`.
The Lean declarations above and the template cut below are machine-checked.
Formalizing this classification is the remaining step in a kernel proof of
the 87-edge, maximum-degree-eight layer.

Write P and Q for the two exclusive six-sets. Their rows are nonempty
independent subsets of the four labels of size one, two or three. The
number of cross-neighbors of a row of size s is 7−2s, and opposite
rows are linked exactly when disjoint. Thus a singleton sees five
opposite rows, a double sees three, and a triple sees one. In particular,
a triple missing label i forces exactly one opposite singleton {i}.
That singleton in turn forces exactly one row on the original side to
contain i. The two six-sets require at least eight distinct row types
in total, counting a type once on each side on which it occurs.

Let m count edges on the eight outside vertices. The quotient has m/4
edges and is triangle-free. On each side, write n₁,n₂,n₃ for the
multiplicities of the three row sizes. There are six rows and their
cross-degrees sum to 10+m. Consequently
2(n₁−n₃)=m−8, interpreted over the integers.

**Four edges.** Each side has two more triples than singletons. Both
sides have triples, which force singletons opposite, so each has at
least three triples. An independent triple must omit an endpoint of
the quotient edge. There are at most two different triples and some
triple occurs twice on each side. If this side also contained a different
triple missing j, exactly one row on this side could contain j. Both
copies of the repeated triple contain j. Thus all its triples agree.
The size counts on a side are either (2,0,4) or (1,2,3). These permit
at most three and four distinct rows, respectively. Eight types require
(1,2,3) on both sides with two different doubles on each. A double
intersects every opposite triple and has three neighbors. It must
therefore be disjoint from both opposite doubles. Only its complement
can be a disjoint two-set on four labels, giving a contradiction.

**Eight edges.** The two edges of the quotient have at most one common
endpoint, so there is at most one independent triple. Each side has as
many triples as singletons. If one side has no triples it consists of
doubles and cannot supply a singleton opposite a triple. Then both sides
consist of doubles. Each occurring double needs three copies of its
complement opposite, so there are at most two types on each side.

Otherwise both sides use the same triple T. Write c for its missing
label. The singleton {c} occurs exactly once on each side. Its degree
five implies that the other five rows on the opposite side all avoid c.
Any double can therefore see only opposite singletons, because two
two-sets in T intersect. If a side has a double, the opposite side
requires at least three singletons and equally many triples, leaving
no doubles. Take P to be a side without doubles. It has three triples
and three singletons. Any singleton on Q with a label in T would meet
all three P triples and fall short of degree five. Hence Q has one
singleton {c}, one triple, and four doubles. Some P singleton {d}
has d in T. It meets the Q triple and must be disjoint from all four
Q doubles. All four are therefore T minus {d}. P has at most four
types and Q at most three, again insufficient.

**Twelve edges, path.** A triangle-free graph on four vertices with
three edges is a star or a four-vertex path. A path admits no independent
triple. Each side then has two singletons and four doubles. A double
needs three neighbors and therefore its complement occurs as an opposite
double. Both it and its complement are independent, so they give a proper
bipartition of the connected path. Write X,Y for its two color classes.
These are the only possible doubles on either side. To reach eight types,
each side must have both doubles and two distinct singletons.

Each Q singleton label occurs in exactly one P row. If the two Q
singletons lay in different color classes, P could have at most one
copy of X and one of Y, instead of four doubles. Thus the Q singletons
occupy both labels of one color class, say X. P contains exactly one
double X and neither of its singletons can lie in X. Its two singletons
therefore occupy both labels of Y, so Q has exactly one Y double. But
the P double X misses both Q singleton vertices as neighbors (their
labels lie in X) and sees only that one Y double, short of degree three.

**Twelve edges, star.** Write C for the center and T for the three
leaves. Each vertex of the center pair has six neighbors among the
leaf pairs and total degree eight. Hence some exclusive row contains
C. Independence makes that row {C}. Degree five then forces exactly one
opposite row {C}, which forces exactly one on the original side. All
remaining rows are nonempty subsets of T. If a side has t leaf triples,
it has t+1 leaf singletons and 4−2t doubles, by the size counts.
Each side has a leaf singleton. Two opposite triples would both contain
its label, although at most one opposite row can contain that label.
Thus t≤1 on each side. If t=0 on P, it has only one leaf singleton.
A Q double would need two copies of the P leaf singleton complementary
to it within T, in addition to the P center row. This is impossible.
But t≤1 forces at least two Q doubles. Interchanging sides proves that
both have t=1.

Each side now has one center row, two leaf singletons, two doubles and
one triple. Each double needs two identical leaf singletons on the other
side, so all leaf singletons on each side agree and the opposite doubles
are their complements within T. The two singleton labels must differ:
an opposite triple already accounts for the unique opposite row
containing a singleton's label. Relabeling the leaf singletons I on P
and K on Q, with J the remaining leaf, gives exactly the template below.
The two low vertices see each other and their own six-set; neither sees
an outside vertex. Edges within the outside set follow the star. The
rows give all exclusive-to-outside edges, disjointness gives all edges
between P and Q, and each of P and Q is independent. These facts give
the class map, sizes and adjacency bound required by `PairStar.cut`.
Its coloring leaves fourteen undirected edges and excludes the final
configuration from a cut obstruction.
-/

/-! ## The remaining star template

Classes are ordered as the two low vertices, four types on their first
exclusive side, four on the second side, then the four outside pairs.
With center C and leaves I,J,K, the first side has rows C, I, IJ, IJK
and the second side has rows C, K, JK, IJK. -/

namespace PairStar
/-- Number of vertices in each class of the labeled star template. -/
def classSize : Fin 14 → ℕ := ![1,1,1,2,2,1,1,2,2,1,2,2,2,2]

/-- Upper triangular adjacency list, with one entry per class. -/
def laterNeighbors : Fin 14 → List (Fin 14) :=
  ![[1,2,3,4,5],[6,7,8,9],[7,8,9,10],[6,7,8,11],[6,7,11,12],[6,11,12,13],
    [10],[13],[12,13],[11,12,13],[11,12,13],[],[],[]]

def Linked (i j : Fin 14) : Prop := j ∈ laterNeighbors i ∨ i ∈ laterNeighbors j

instance (i j : Fin 14) : Decidable (Linked i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def color (i : Fin 14) : Bool := i ∈ ([1,3,4,5,8,9,10] : List (Fin 14))

/-- Every graph supported by the displayed template with its prescribed
class sizes admits a cut leaving at most fourteen undirected edges. -/
theorem cut (label : V → Fin 14)
    (sizes : ∀ i, (univ.filter (fun x => label x=i)).card=classSize i)
    (edges : ∀ x y, G.Adj x y → Linked (label x) (label y)) :
    ∃ f : V → Bool, lossOn G univ f≤28 := by
  classical
  let cost (i j : Fin 14) : ℕ := if Linked i j ∧ color i=color j then 1 else 0
  have group (g : Fin 14 → ℕ) : (∑ x, g (label x))=∑ i, classSize i*g i := by
    rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=label) (fun _ _ => mem_univ _) (fun x => g (label x))]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (fun x hx => congrArg g (mem_filter.mp hx).2),sum_const,Nat.nsmul_eq_mul,sizes]
  have score : (∑ i, classSize i*∑ j, classSize j*cost i j)=28 := by decide
  refine ⟨fun x => color (label x),?_⟩
  change (∑ x, ∑ y, if G.Adj x y ∧ color (label x)=color (label y) then 1 else 0)≤28
  calc
    _ ≤ ∑ x, ∑ y, cost (label x) (label y) := by
      apply sum_le_sum; intro x _
      apply sum_le_sum; intro y _
      by_cases h : G.Adj x y ∧ color (label x)=color (label y)
      · simp [cost,h,edges x y h.1]
      · simp [h]
    _ = ∑ x, ∑ j, classSize j*cost (label x) j := sum_congr rfl (fun x _ => group (cost (label x)))
    _ = ∑ i, classSize i*∑ j, classSize j*cost i j := group (fun i => ∑ j, classSize j*cost i j)
    _ = 28 := score
end PairStar

#print axioms PairStar.cut

end Erdos23SparseOverlap
